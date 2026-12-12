package gobdd

import (
	"slices"
	"weak"
)

type Pair struct {
	result []NodeID // indexed by variable, independent of its current level
	bdd    *BDD
}

func (b *BDD) NewPair() *Pair {
	p := &Pair{result: make([]NodeID, b.varCnt), bdd: b}
	p.Reset()
	// Reordering updates live pairs. Dropped pairs can still be collected.
	if len(b.pairs) == cap(b.pairs) {
		b.pairs = slices.Grow(b.pairs, 1)
		b.pairs = slices.DeleteFunc(b.pairs, func(p weak.Pointer[Pair]) bool { return p.Value() == nil })
	}
	b.pairs = append(b.pairs, weak.Make(p))
	return p
}

func (p *Pair) Set(oldVar int32, newVal NodeID) {
	if oldVar >= 0 && int(oldVar) < len(p.result) {
		p.result[oldVar] = newVal
	}
}

func (p *Pair) SetVar(oldVar, newVar int32) { p.Set(oldVar, p.bdd.Var(newVar)) }

// SetVars sets multiple variable-to-variable mappings.
// oldVars and newVars are variable indices.
// Matches buddy bdd_setpairs (pairs.c:252).
func (p *Pair) SetVars(oldVars, newVars []int32, n int) {
	for i := 0; i < n; i++ {
		p.SetVar(oldVars[i], newVars[i])
	}
}

func (p *Pair) Reset() {
	for i := range p.result {
		p.result[i] = p.bdd.Var(int32(i))
	}
}

func (p *Pair) SetAll(oldVars []int32, newVals []NodeID, n int) {
	for i := 0; i < n; i++ {
		p.Set(oldVars[i], newVals[i])
	}
}

// Replace simultaneously substitutes the BDDs in p for their corresponding variables.
func (b *BDD) Replace(f NodeID, p *Pair) NodeID {
	return b.replaceMemo(f, p, make(map[NodeID]NodeID))
}

func (b *BDD) replaceMemo(f NodeID, p *Pair, memo map[NodeID]NodeID) NodeID {
	if f.isTerm() {
		return f
	}
	if r, ok := memo[f]; ok {
		return r
	}
	n := b.nodes[f]
	lo := b.replaceMemo(NodeID(n.lo), p, memo)
	hi := b.replaceMemo(NodeID(n.hi), p, memo)
	varIdx := b.level2var[n.level]
	var condition NodeID
	if int(varIdx) < len(p.result) {
		condition = p.result[varIdx]
	} else {
		condition = b.Var(varIdx)
	}
	r := b.ITE(condition, hi, lo)
	memo[f] = r
	return r
}

// VecCompose applies the pair's substitutions in variable index order.
func (b *BDD) VecCompose(f NodeID, p *Pair) NodeID {
	for v, condition := range p.result[:min(len(p.result), int(b.varCnt))] {
		if condition != b.Var(int32(v)) {
			f = b.Compose(f, int32(v), condition)
		}
	}
	return f
}
