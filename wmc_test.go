package gobdd

import (
	"fmt"
	"math"
	"reflect"
	"testing"
)

func enumerateModelCount[T any](b *BDD, f NodeID, weights LiteralWeights[T], s Semiring[T]) T {
	result := s.Zero()
	for assignment := 0; assignment < 1<<b.VarCount(); assignment++ {
		if !evalAssignment(b, f, assignment) {
			continue
		}
		term := s.One()
		for _, v := range b.level2var {
			if assignmentBit(assignment, v) {
				term = s.Mul(term, weights.Positive(v))
			} else {
				term = s.Mul(term, weights.Negative(v))
			}
		}
		result = s.Add(result, term)
	}
	return result
}

// Languages use union and ordered concatenation. Expected words show which
// variables were visited, including those omitted from a BDD edge.
type language map[string]struct{}
type languageSemiring struct{}

func (languageSemiring) Zero() language { return language{} }
func (languageSemiring) One() language  { return language{"": {}} }

func (languageSemiring) Add(a, b language) language {
	sum := make(language, len(a)+len(b))
	for word := range a {
		sum[word] = struct{}{}
	}
	for word := range b {
		sum[word] = struct{}{}
	}
	return sum
}

func (languageSemiring) Mul(a, b language) language {
	product := make(language)
	for first := range a {
		for second := range b {
			product[first+second] = struct{}{}
		}
	}
	return product
}

type languageWeights struct{}

func (languageWeights) Positive(v int32) language { return language{string(rune('A' + v)): {}} }
func (languageWeights) Negative(v int32) language { return language{string(rune('a' + v)): {}} }

func parityBDD(b *BDD) NodeID {
	f := False
	for level := b.VarCount() - 1; level >= 0; level-- {
		f = b.Xor(b.Var(b.varOf(level)), f)
	}
	return f
}

func checkFloat(t *testing.T, got, want float64) {
	t.Helper()
	if math.IsNaN(got) || math.Abs(got-want) > 1e-12*math.Max(1, math.Abs(want)) {
		t.Fatalf("got %.16g, want %.16g", got, want)
	}
}

func TestModelCountAgainstEnumeration(t *testing.T) {
	for n := 0; n <= 10; n++ {
		t.Run(fmt.Sprintf("%d_variables", n), func(t *testing.T) {
			b := newBDD(t, n)
			probs := make(ProbWeights, max(0, n-1))
			pos, neg := make([]float64, n), make([]float64, max(0, n-1))
			for i := range pos {
				pos[i] = float64(2 + i%3)
			}
			for i := range probs {
				probs[i] = float64(i%7) / 6
				neg[i] = float64(3 - i%2)
			}
			type formula struct {
				name string
				root NodeID
			}
			forms := []formula{{"false", False}, {"true", True}, {"parity", parityBDD(b)}}
			if n > 0 {
				forms = append(forms, formula{"variable", b.Var(int32(n / 2))})
			}
			if n >= 5 {
				// The bottom node has incoming edges that skip different ranges.
				last := b.Var(int32(n - 1))
				branch := b.ITE(b.Var(1), b.Or(b.Var(3), last), last)
				forms = append(forms, formula{"skipped_levels", branch})
			}
			for _, f := range forms {
				t.Run(f.name, func(t *testing.T) {
					prob := enumerateModelCount[float64](b, f.root, probs, ProbSemiring{})
					checkFloat(t, b.WeightedModelCount(f.root, probs), prob)
					checkFloat(t, AlgebraicModelCount(b, f.root, probs, ProbSemiring{}), prob)

					pairs := pairWeights{pos, neg}
					total := enumerateModelCount[float64](b, f.root, pairs, ProbSemiring{})
					checkFloat(t, b.WeightedModelCountPairs(f.root, pos, neg), total)
					checkFloat(t, AlgebraicModelCount[float64](b, f.root, pairs, ProbSemiring{}), total)

					want := enumerateModelCount[language](b, f.root, languageWeights{}, languageSemiring{})
					got := AlgebraicModelCount[language](b, f.root, languageWeights{}, languageSemiring{})
					if !reflect.DeepEqual(got, want) {
						t.Fatalf("language model count differs from enumeration (got %d words, want %d)", len(got), len(want))
					}
				})
			}
		})
	}
}

func TestModelCountAcrossReordering(t *testing.T) {
	b := newBDD(t, 5)
	f := b.ITE(b.Var(0), b.And(b.Var(2), b.Var(4)), b.Var(1))
	probs := ProbWeights{0.2, 0.7, 0.4, 0.9, 0.6}
	pairs := pairWeights{[]float64{2, 3, 7, 11, 13}, []float64{17, 19, 23, 29, 31}}
	wantProb := enumerateModelCount[float64](b, f, probs, ProbSemiring{})
	wantAMC := enumerateModelCount[float64](b, f, pairs, ProbSemiring{})
	check := func(f NodeID) {
		t.Helper()
		checkFloat(t, b.WeightedModelCount(f, probs), wantProb)
		checkFloat(t, AlgebraicModelCount[float64](b, f, pairs, ProbSemiring{}), wantAMC)
	}
	check(f)
	f = b.SwapVar(1, 2)(f)
	check(f)

	// Sift remaps nodes in live pairs. Use the pair to carry f across swaps.
	p := b.NewPair()
	p.Set(0, f)
	b.Sift()
	check(b.Replace(b.Var(0), p))
}

func TestWeightedModelCountBoundaryWeights(t *testing.T) {
	b := newBDD(t, 4)
	checkFloat(t, b.WeightedModelCount(b.Var(3), []float64{1}), 0.5)
	checkFloat(t, b.WeightedModelCountPairs(True, nil, nil), 16)
	checkFloat(t, b.WeightedModelCountPairs(b.Var(3), nil, nil), 8)
	checkFloat(t, b.WeightedModelCountPairs(b.Var(3), []float64{0}, []float64{0}), 0)
}

func TestConditionalProb(t *testing.T) {
	b := newBDD(t, 3)
	a, cause, noise := b.Var(0), b.Var(1), b.Var(2)
	alarm := b.Or(a, b.And(cause, noise))
	for _, tc := range []struct {
		name            string
		query, evidence NodeID
		probs           []float64
		want            float64
		ok              bool
	}{
		{"noisy_or", a, alarm, []float64{0.2, 0.3, 0.5}, 0.625, true},
		{"contradiction", a, b.And(cause, b.Not(cause)), nil, 0, false},
		{"zero_weight", cause, a, []float64{0}, 0, false},
		{"zero_joint", b.Not(alarm), alarm, nil, 0, true},
		{"unconditional", a, True, nil, 0.5, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := b.ConditionalProb(tc.query, tc.evidence, tc.probs)
			if ok != tc.ok {
				t.Fatalf("ok = %t, want %t", ok, tc.ok)
			}
			if !ok && got != 0 {
				t.Fatalf("zero-mass evidence returned %v, want 0", got)
			}
			checkFloat(t, got, tc.want)
		})
	}
}

type countedProbSemiring struct {
	ProbSemiring
	adds int
	muls int
}

func (s *countedProbSemiring) Add(a, b float64) float64 {
	s.adds++
	return s.ProbSemiring.Add(a, b)
}

func (s *countedProbSemiring) Mul(a, b float64) float64 {
	s.muls++
	return s.ProbSemiring.Mul(a, b)
}

func TestModelCountSharedParityDAG(t *testing.T) {
	const n = 28
	b := newBDD(t, n)
	root := parityBDD(b)
	semiring := &countedProbSemiring{}
	checkFloat(t, AlgebraicModelCount[float64](b, root, pairWeights{}, semiring), 1<<(n-1))
	checkFloat(t, b.WeightedModelCount(root, nil), 0.5)
	reachable := b.AnodeCount([]NodeID{root})
	if semiring.adds != n+reachable || semiring.muls != 2*reachable {
		t.Fatalf("%d reachable nodes used %d additions and %d products", reachable, semiring.adds, semiring.muls)
	}
}
