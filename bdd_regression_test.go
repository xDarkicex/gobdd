package gobdd

import "testing"

func evalAssignment(b *BDD, f NodeID, assignment int) bool {
	for !f.isTerm() {
		if assignmentBit(assignment, b.VarOf(f)) {
			f = b.High(f)
		} else {
			f = b.Low(f)
		}
	}
	return f == True
}

func assignmentBit(assignment int, v int32) bool {
	return assignment&(1<<v) != 0
}

func TestUniqueTableGrowthPreservesCanonicity(t *testing.T) {
	b := newBDD(t, 21)
	gate := b.Var(3)
	var cubeVars [17]int32
	for i := range cubeVars {
		cubeVars[i] = int32(i + 4)
	}
	const count = 35_000
	roots := make([]NodeID, count)
	for i := range roots {
		roots[i] = b.And(gate, b.IBuildCube(i, len(cubeVars), cubeVars[:]))
	}
	if b.NodeCount() <= 65_536 {
		t.Fatalf("created %d nodes, want more than 65,536", b.NodeCount())
	}
	before := b.NodeCount()
	// Check all roots by reconstructing the nodes without the ITE cache.
	for i, root := range roots {
		if got := b.unique(b.levelOf(3), int32(False), int32(b.High(root))); got != root {
			t.Fatalf("root %d changed from %d to %d", i, root, got)
		}
	}
	if b.NodeCount() != before {
		t.Fatalf("rebuilding roots grew the node table from %d to %d", before, b.NodeCount())
	}

	a, x, y := b.Var(0), b.Var(1), b.Var(2)
	left, right := roots[30_000], roots[34_999]
	hi := b.Or(b.And(x, left), b.And(y, right))
	lo := b.Xor(left, right)
	f1 := b.ITE(a, hi, lo)
	f2 := b.Or(b.And(a, hi), b.And(b.Not(a), lo))
	if f1 != f2 || b.Xor(f1, f2) != False {
		t.Fatalf("equivalent formulas have different handles %d and %d", f1, f2)
	}
	remap := b.SwapVar(0, 1)
	if got, want := b.ITE(remap(a), remap(hi), remap(lo)), remap(f1); got != want {
		t.Fatalf("rebuilt formula after swapping levels = %d, want %d", got, want)
	}
}

func TestOpCacheKeepsAcceptingITE(t *testing.T) {
	b := newBDD(t, 19)
	selector, fallback := b.Var(0), b.Var(18)
	var cubeVars [17]int32
	for i := range cubeVars {
		cubeVars[i] = int32(len(cubeVars) - i)
	}
	for i := 0; i < 40_100; i++ {
		cube := b.IBuildCube(i, len(cubeVars), cubeVars[:])
		f := b.ITE(selector, cube, fallback)
		if cached, ok := b.cache.get(int32(selector), int32(cube), int32(fallback)); !ok || NodeID(cached) != f {
			t.Fatalf("ITE call %d returned %d and cached (%d, %t)", i, f, cached, ok)
		}
		for _, test := range []struct {
			assignment int
			want       bool
		}{
			{i<<1 | 1, true},
			{(i<<1 | 1) ^ 2, false},
			{i << 1, false},
			{i<<1 | 1<<18, true},
		} {
			if got := evalAssignment(b, f, test.assignment); got != test.want {
				t.Fatalf("ITE call %d, assignment %#x = %t, want %t", i, test.assignment, got, test.want)
			}
		}
	}
}

func TestSetCacheRatioRoundsUpAndOverwritesCollisions(t *testing.T) {
	b := newBDD(t, 2)
	x := b.Var(0)
	b.SetCacheRatio(513) // Three nodes request 1,539 buckets.
	if got := len(b.cache.buckets); got != 2048 {
		t.Fatalf("cache size = %d, want 2048", got)
	}

	cache := b.cache
	const f, g, h = 2, 3, 4
	slot := cacheHash(f, g, h) & cache.mask
	for other := int32(5); ; other++ {
		if cacheHash(f, g, other)&cache.mask != slot {
			continue
		}
		cache.put(f, g, h, 10)
		cache.put(f, g, other, 11)
		if _, ok := cache.get(f, g, h); ok {
			t.Fatal("a conflicting entry should be overwritten")
		}
		if r, ok := cache.get(f, g, other); !ok || r != 11 {
			t.Fatalf("replacement entry = (%d, %t), want (11, true)", r, ok)
		}
		break
	}
	y := b.Var(1)
	if b.ITE(x, True, y) != b.Or(y, x) {
		t.Fatal("ITE lost canonicity after resizing")
	}
	b.SetCacheRatio(int(^uint(0) >> 1))
	if got := len(b.cache.buckets); got != 262144 {
		t.Fatalf("cache size at maximum ratio = %d, want 262144", got)
	}
}

func TestITEAndOtherOperationsUseDistinctCacheKeys(t *testing.T) {
	b := newBDD(t, 13)
	x, y := b.Var(0), b.Var(1)
	cubeVars := []int32{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}
	for i := 0; b.NodeCount() <= 1101; i++ {
		b.IBuildCube(i, len(cubeVars), cubeVars)
	}
	for _, test := range []struct {
		oldKey NodeID
		op     func(NodeID, NodeID) NodeID
	}{
		{1100, b.Constrain},
		{1101, b.Simplify},
	} {
		if got := test.op(x, y); got != x {
			t.Fatalf("generalized cofactor = %d, want %d", got, x)
		}
		f := b.ITE(test.oldKey, x, y)
		for assignment := 0; assignment < 1<<13; assignment++ {
			want := assignmentBit(assignment, 1)
			if evalAssignment(b, test.oldKey, assignment) {
				want = assignmentBit(assignment, 0)
			}
			if got := evalAssignment(b, f, assignment); got != want {
				t.Fatalf("ITE(%d, x, y) at %#x = %t, want %t", test.oldKey, assignment, got, want)
			}
		}
	}
}

func TestMultiVariableQuantificationAndRestriction(t *testing.T) {
	b := newBDD(t, 6)
	b.SwapVar(0, 1)
	var x [6]NodeID
	for i := range x {
		x[i] = b.Var(int32(i))
	}
	f := b.ITE(x[1],
		b.Or(x[4], b.And(x[0], b.And(x[3], x[5]))),
		b.ITE(x[2], b.And(x[3], b.Or(x[0], x[5])), b.And(x[4], b.And(b.Not(x[0]), b.And(x[3], x[5])))))
	vars := []int32{5, 0, 3}
	set := b.MakeSet(vars)
	cube := b.BuildCube(vars, []bool{false, false, true})
	exist, forall, unique := b.ExistSet(f, set), b.ForAllSet(f, set), b.Unique(f, set)
	restricted := b.RestrictBDD(f, cube)
	withDuplicates := []int32{5, 0, -1, 3, 5, 6}
	if b.ExistsAll(f, withDuplicates) != exist || b.ForAllVars(f, withDuplicates) != forall {
		t.Fatal("slice and BDD quantification disagree")
	}

	const mask = 1<<5 | 1<<0 | 1<<3
	for assignment := 0; assignment < 1<<len(x); assignment++ {
		base := assignment &^ mask
		count := 0
		for chosen := 0; chosen < 1<<len(x); chosen++ {
			if chosen&^mask == 0 && evalAssignment(b, f, base|chosen) {
				count++
			}
		}
		for _, test := range []struct {
			name string
			node NodeID
			want bool
		}{
			{"ExistSet", exist, count > 0},
			{"ForAllSet", forall, count == 1<<len(vars)},
			{"Unique", unique, count%2 == 1},
			{"RestrictBDD", restricted, evalAssignment(b, f, base|1<<3)},
		} {
			if got := evalAssignment(b, test.node, assignment); got != test.want {
				t.Errorf("%s at %#06b = %t, want %t (%d satisfying assignments)", test.name, assignment, got, test.want, count)
			}
		}
	}
}

func TestSharedDAGOperations(t *testing.T) {
	const vars = 28
	b := newBDD(t, vars)
	prefix := False
	for v := int32(vars - 2); v > 0; v-- {
		prefix = b.Xor(b.Var(v), prefix)
	}
	withoutLast := b.Xor(b.Var(0), prefix)
	f := b.Xor(withoutLast, b.Var(vars-1))
	set := b.MakeSet([]int32{vars - 1})
	p := b.NewPair()
	p.SetVar(vars-1, 0)

	for _, test := range []struct {
		name string
		got  NodeID
		want NodeID
	}{
		{"Restrict", b.Restrict(f, vars-1, false), withoutLast},
		{"RestrictBDD", b.RestrictBDD(f, set), b.Not(withoutLast)},
		{"Compose", b.Compose(f, vars-1, b.Var(0)), prefix},
		{"ExistSet", b.ExistSet(f, set), True},
		{"ForAllSet", b.ForAllSet(f, set), False},
		{"Unique", b.Unique(f, set), True},
		{"Replace", b.Replace(f, p), prefix},
	} {
		if test.got != test.want {
			t.Errorf("%s = %d, want %d", test.name, test.got, test.want)
		}
	}
}

func TestSimultaneousReplacement(t *testing.T) {
	b := newBDD(t, 3)
	x, y, z := b.Var(0), b.Var(1), b.Var(2)
	f := b.And(x, b.Not(y))
	p := b.NewPair()
	p.SetVars([]int32{0, 1}, []int32{1, 0}, 2)
	want := b.And(y, b.Not(x))
	if b.Replace(f, p) != want {
		t.Fatal("simultaneous variable swap should give y AND NOT x")
	}

	p.Set(0, b.Xor(y, z))
	want = b.And(b.Xor(y, z), b.Not(x))
	if b.Replace(f, p) != want {
		t.Fatal("a replacement expression should use the original variable values")
	}
}

func TestReplaceAndCacheAfterSwapVar(t *testing.T) {
	b := newBDD(t, 3)
	x, y, z := b.Var(0), b.Var(1), b.Var(2)
	f := b.And(x, b.Not(y))
	p := b.NewPair()
	p.Set(0, b.Xor(y, z))
	p.SetVar(1, 0)
	b.cache.put(opSimplify.cacheKey(), int32(f), int32(y), int32(x))

	remap := b.SwapVar(0, 1)
	if _, ok := b.cache.get(opSimplify.cacheKey(), int32(f), int32(y)); ok {
		t.Fatal("variable swap retained a cache entry from the old node table")
	}
	f, x, y, z = remap(f), remap(x), remap(y), remap(z)
	if b.And(x, b.Not(y)) != f {
		t.Fatal("swap must preserve the remapped function and its canonical handle")
	}
	want := b.And(b.Xor(y, z), b.Not(x))
	if got := b.Replace(f, p); got != want {
		t.Fatalf("Replace using pre-swap pair = %d, want %d", got, want)
	}
	p.Reset()
	if b.Replace(f, p) != f {
		t.Fatal("reset pair must perform an identity substitution")
	}
	p.SetVar(0, 2)
	want = b.And(z, b.Not(y))
	if b.Replace(f, p) != want || b.VecCompose(f, p) != want {
		t.Fatal("post-swap mappings should be indexed by variable")
	}
}

func TestSymbolicCounterReachability(t *testing.T) {
	const bits = 4
	b := newBDD(t, 2*bits)
	var current, next [bits]int32
	for i := range current {
		current[i], next[i] = int32(2*i), int32(2*i+1)
	}
	relation := b.Equiv(b.Var(current[0]), b.Var(next[0]))
	carry := True
	for i := 1; i < bits; i++ {
		value := b.Var(current[i])
		relation = b.And(relation, b.Equiv(b.Var(next[i]), b.Xor(value, carry)))
		carry = b.And(value, carry)
	}
	rename := b.NewPair()
	rename.SetVars(next[:], current[:], bits)
	currentSet := b.MakeSet(current[:])
	reached := b.IBuildCube(0, bits, current[:])
	for step := 1; ; step++ {
		image := b.RelProdBDD(reached, relation, currentSet)
		if b.ExistSet(b.And(reached, relation), currentSet) != image {
			t.Fatal("RelProdBDD disagrees with existential quantification")
		}
		union := b.Or(reached, b.Replace(image, rename))
		if union == reached {
			if step != 8 {
				t.Fatalf("fixed point after %d steps, want 8", step)
			}
			break
		}
		if step >= 8 {
			t.Fatal("counter did not reach its fixed point")
		}
		reached = union
	}
	for assignment := 0; assignment < 1<<(2*bits); assignment++ {
		want := !assignmentBit(assignment, current[0])
		if got := evalAssignment(b, reached, assignment); got != want {
			t.Errorf("reachable at %#08b = %t, want %t", assignment, got, want)
		}
	}
}
