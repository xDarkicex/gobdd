package gobdd

// Semiring supplies the operations for algebraic model counting. Operations
// must obey the semiring laws and leave their operands unchanged. Products
// follow BDD level order and are invariant under reordering when Mul commutes.
type Semiring[T any] interface {
	Zero() T
	One() T
	Add(a, b T) T
	Mul(a, b T) T
}

// LiteralWeights supplies the weights of the two literals for each variable ID.
type LiteralWeights[T any] interface {
	Positive(varID int32) T
	Negative(varID int32) T
}

// ProbSemiring adds and multiplies float64 weights.
type ProbSemiring struct{}

func (ProbSemiring) Zero() float64            { return 0 }
func (ProbSemiring) One() float64             { return 1 }
func (ProbSemiring) Add(a, b float64) float64 { return a + b }
func (ProbSemiring) Mul(a, b float64) float64 { return a * b }

// ProbWeights indexes independent probabilities by variable ID. Entries must
// be in [0, 1]. A variable without an entry has probability 0.5.
type ProbWeights []float64

func (p ProbWeights) Positive(varID int32) float64 {
	if varID < 0 || int(varID) >= len(p) {
		return 0.5
	}
	return p[varID]
}

func (p ProbWeights) Negative(varID int32) float64 { return 1 - p.Positive(varID) }

// AlgebraicModelCount sums the products of literal weights over all satisfying
// assignments, including both choices for variables skipped by the BDD.
// It uses O(V+N) space and O(V+N+G*log(V+1)) semiring operations for V variables,
// N reachable nonterminal nodes, and G edges with skipped levels.
func AlgebraicModelCount[T any](b *BDD, root NodeID, weights LiteralWeights[T], s Semiring[T]) T {
	return modelCount(b, root, weights, s, false)
}

// WeightedModelCount returns the probability of root under independent probs.
// Missing probabilities default to 0.5. It visits each reachable node once.
func (b *BDD) WeightedModelCount(root NodeID, probs []float64) float64 {
	return modelCount[float64](b, root, ProbWeights(probs), ProbSemiring{}, true)
}

// WeightedModelCountPairs counts with independent, unnormalized literal
// weights indexed by variable ID. Missing entries on either side default to 1.
func (b *BDD) WeightedModelCountPairs(root NodeID, pos, neg []float64) float64 {
	return AlgebraicModelCount[float64](b, root, pairWeights{pos, neg}, ProbSemiring{})
}

// ConditionalProb returns the probability of query given evidence. The second
// result is false when the computed probability of evidence is zero.
func (b *BDD) ConditionalProb(query, evidence NodeID, probs []float64) (float64, bool) {
	evidenceMass := b.WeightedModelCount(evidence, probs)
	if evidenceMass == 0 {
		return 0, false
	}
	jointMass := b.WeightedModelCount(b.And(query, evidence), probs)
	return jointMass / evidenceMass, true
}

type pairWeights struct{ pos, neg []float64 }

func (w pairWeights) Positive(v int32) float64 { return literalWeight(w.pos, v) }
func (w pairWeights) Negative(v int32) float64 { return literalWeight(w.neg, v) }

func literalWeight(weights []float64, v int32) float64 {
	if int(v) >= len(weights) {
		return 1
	}
	return weights[v]
}

type literalPair[T any] struct{ pos, neg T }

type segmentProduct[T any] struct {
	value T
	ready bool
}

type modelCounter[T any] struct {
	b        *BDD
	s        Semiring[T]
	literals []literalPair[T]    // indexed by level
	products []segmentProduct[T] // segment tree over sums of literal weights
	memo     map[NodeID]T
}

func modelCount[T any](b *BDD, root NodeID, weights LiteralWeights[T], s Semiring[T], normalized bool) T {
	if root == False {
		return s.Zero()
	}
	c := modelCounter[T]{
		b:        b,
		s:        s,
		literals: make([]literalPair[T], b.varCnt),
		memo:     make(map[NodeID]T),
	}
	for level, v := range b.level2var {
		c.literals[level] = literalPair[T]{weights.Positive(v), weights.Negative(v)}
	}
	if !normalized {
		c.initProducts()
	}
	return wmcEdge(&c, root, 0)
}

func (c *modelCounter[T]) initProducts() {
	n := len(c.literals)
	c.products = make([]segmentProduct[T], 2*n)
	for level, w := range c.literals {
		c.products[n+level] = segmentProduct[T]{value: c.s.Add(w.pos, w.neg), ready: true}
	}
}

func (c *modelCounter[T]) productAt(i int) T {
	segment := &c.products[i]
	if !segment.ready {
		segment.value = c.s.Mul(c.productAt(2*i), c.productAt(2*i+1))
		segment.ready = true
	}
	return segment.value
}

func (c *modelCounter[T]) skippedProduct(from, end int) T {
	left := c.s.One()
	if len(c.products) == 0 || from == end {
		return left
	}
	right := c.s.One()
	n := len(c.literals)
	// Accumulate from both ends to preserve level order in the product.
	for lo, hi := from+n, end+n; lo < hi; lo, hi = lo/2, hi/2 {
		if lo%2 != 0 {
			left = c.s.Mul(left, c.productAt(lo))
			lo++
		}
		if hi%2 != 0 {
			hi--
			right = c.s.Mul(c.productAt(hi), right)
		}
	}
	return c.s.Mul(left, right)
}

func wmcEdge[T any](c *modelCounter[T], child NodeID, from int) T {
	if child == False {
		return c.s.Zero()
	}
	if child == True {
		return c.skippedProduct(from, len(c.literals))
	}
	level := int(c.b.nodes[child].level)
	if from < level {
		return c.s.Mul(c.skippedProduct(from, level), c.countNode(child))
	}
	return c.countNode(child)
}

func (c *modelCounter[T]) countNode(f NodeID) T {
	if count, ok := c.memo[f]; ok {
		return count
	}
	n := c.b.nodes[f]
	level := int(n.level)
	w := c.literals[level]
	lo := c.s.Mul(w.neg, wmcEdge(c, NodeID(n.lo), level+1))
	hi := c.s.Mul(w.pos, wmcEdge(c, NodeID(n.hi), level+1))
	count := c.s.Add(lo, hi)
	c.memo[f] = count
	return count
}
