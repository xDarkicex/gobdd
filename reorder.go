package gobdd

// SwapVar exchanges adjacent variables in the current ordering. The returned
// function translates node handles from before the swap to their new handles.
func (bd *BDD) SwapVar(v1, v2 int32) func(oldIdx NodeID) NodeID {
	remap := bd.swapLevels(bd.levelOf(v1), bd.levelOf(v2))
	return func(oldIdx NodeID) NodeID { return NodeID(remap(int32(oldIdx))) }
}

func (bd *BDD) Sift() {
	for v := int32(0); v < bd.varCnt; v++ {
		origLevel := bd.var2level[v]
		for pos := origLevel; pos > 0; pos-- {
			bd.swapLevels(pos-1, pos)
		}
		bestPos := int32(0)
		bestSize := len(bd.nodes)
		for pos := int32(0); pos < bd.varCnt-1; pos++ {
			bd.swapLevels(pos, pos+1)
			if len(bd.nodes) < bestSize {
				bestSize = len(bd.nodes)
				bestPos = pos + 1
			}
		}
		for pos := bd.varCnt - 1; pos > bestPos; pos-- {
			bd.swapLevels(pos-1, pos)
		}
	}
}

func (bd *BDD) swapLevels(l1, l2 int32) func(oldIdx int32) int32 {
	if l1 > l2 {
		l1, l2 = l2, l1
	}
	if l1+1 != l2 || l1 < 0 || l2 >= bd.varCnt {
		return func(oldIdx int32) int32 { return oldIdx }
	}
	v1 := bd.level2var[l1]
	v2 := bd.level2var[l2]
	bd.level2var[l1] = v2
	bd.level2var[l2] = v1
	bd.var2level[v1] = l2
	bd.var2level[v2] = l1

	clear(bd.uniq.buckets)
	bd.uniq.size = 0
	clear(bd.cache.buckets)
	remap := bd.rebuildAfterSwap(l1, l2)
	bd.applyRemap(remap)
	bd.remapPairs(remap)
	return remap
}

func (bd *BDD) rebuildAfterSwap(l1, l2 int32) func(int32) int32 {
	oldNodes := bd.nodes
	bd.nodes = make([]bddNode, 2, len(oldNodes))
	copy(bd.nodes, oldNodes[:2])
	remap := make([]int32, len(oldNodes))
	remap[True] = int32(True)
	// Old children have smaller IDs than their parents.
	for i, n := range oldNodes[2:] {
		lo, hi := remap[n.lo], remap[n.hi]
		switch n.level {
		case l1:
			// The moved-down variable can now follow a child.
			condition := bd.Var(bd.level2var[l2])
			remap[i+2] = int32(bd.ITE(condition, NodeID(hi), NodeID(lo)))
		case l2:
			remap[i+2] = int32(bd.unique(l1, lo, hi))
		default:
			remap[i+2] = int32(bd.unique(n.level, lo, hi))
		}
	}
	return func(oldIdx int32) int32 {
		if oldIdx >= 0 && int(oldIdx) < len(remap) {
			return remap[oldIdx]
		}
		return oldIdx
	}
}

func (bd *BDD) remapPairs(remap func(int32) int32) {
	live := bd.pairs[:0]
	for _, pointer := range bd.pairs {
		if p := pointer.Value(); p != nil {
			for i, result := range p.result {
				p.result[i] = NodeID(remap(int32(result)))
			}
			live = append(live, pointer)
		}
	}
	clear(bd.pairs[len(live):])
	bd.pairs = live
}

func (b *BDD) Stats() Stats {
	s := Stats{NodeCount: len(b.nodes), VarCount: int(b.varCnt)}
	for i := int32(2); i < int32(len(b.nodes)); i++ {
		vari := b.level2var[b.nodes[i].level]
		if int(vari) < len(s.PerVar) {
			s.PerVar[vari]++
		}
		if b.nodes[i].lo == int32(falseIdx) {
			s.EdgesToFalse++
		}
		if b.nodes[i].hi == int32(trueIdx) {
			s.EdgesToTrue++
		}
	}
	return s
}

type Stats struct {
	NodeCount    int
	VarCount     int
	PerVar       [256]int
	EdgesToFalse int
	EdgesToTrue  int
}
