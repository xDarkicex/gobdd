package gobdd

type varsetIndex struct {
	polarity []int8
	last     int32
}

func (b *BDD) newVarsetIndex(cube NodeID, signed bool) varsetIndex {
	vs := varsetIndex{polarity: make([]int8, b.varCnt), last: -1}
	for !cube.isTerm() {
		n := b.nodes[cube]
		vs.last = n.level
		if signed && n.lo != int32(False) {
			vs.polarity[n.level] = -1
			cube = NodeID(n.lo)
		} else {
			vs.polarity[n.level] = 1
			cube = NodeID(n.hi)
		}
	}
	return vs
}

func (vs varsetIndex) nextLevels() []int32 {
	// A skipped quantified variable has equal cofactors, whose XOR is False.
	next := make([]int32, vs.last+1)
	level := vs.last
	for i := vs.last; i >= 0; i-- {
		if vs.polarity[i] != 0 {
			level = i
		}
		next[i] = level
	}
	return next
}

func (b *BDD) SatOne(f NodeID) NodeID {
	if f.isTerm() {
		return f
	}
	return b.satOneRec(f)
}

func (b *BDD) satOneRec(f NodeID) NodeID {
	if f.isTerm() {
		return f
	}
	n := b.nodes[f]
	if n.lo == int32(falseIdx) {
		res := b.satOneRec(NodeID(n.hi))
		return b.unique(n.level, int32(falseIdx), int32(res))
	}
	res := b.satOneRec(NodeID(n.lo))
	return b.unique(n.level, int32(res), int32(falseIdx))
}

func (b *BDD) RestrictBDD(f, c NodeID) NodeID {
	if c.isTerm() {
		return f
	}
	return b.restrictRec(f, b.newVarsetIndex(c, true), make(map[NodeID]NodeID))
}

func (b *BDD) restrictRec(f NodeID, vs varsetIndex, memo map[NodeID]NodeID) NodeID {
	if f.isTerm() || b.nodes[f].level > vs.last {
		return f
	}
	if r, ok := memo[f]; ok {
		return r
	}
	n := b.nodes[f]
	var r NodeID
	switch vs.polarity[n.level] {
	case 1:
		r = b.restrictRec(NodeID(n.hi), vs, memo)
	case -1:
		r = b.restrictRec(NodeID(n.lo), vs, memo)
	default:
		lo := b.restrictRec(NodeID(n.lo), vs, memo)
		hi := b.restrictRec(NodeID(n.hi), vs, memo)
		r = b.unique(n.level, int32(lo), int32(hi))
	}
	memo[f] = r
	return r
}

func (b *BDD) ExistSet(f, varset NodeID) NodeID {
	if varset.isTerm() {
		return f
	}
	return b.quantRec(f, 0, b.newVarsetIndex(varset, false), b.Or, nil, make(map[NodeID]NodeID))
}

func (b *BDD) ForAllSet(f, varset NodeID) NodeID {
	if varset.isTerm() {
		return f
	}
	return b.quantRec(f, 0, b.newVarsetIndex(varset, false), b.And, nil, make(map[NodeID]NodeID))
}

func (b *BDD) quantifyVars(f NodeID, vars []int32, combine func(NodeID, NodeID) NodeID) NodeID {
	if len(vars) == 0 || f.isTerm() {
		return f
	}
	vs := varsetIndex{polarity: make([]int8, b.varCnt), last: -1}
	for _, v := range vars {
		if level := b.levelOf(v); level >= 0 {
			vs.polarity[level] = 1
			vs.last = max(vs.last, level)
		}
	}
	return b.quantRec(f, 0, vs, combine, nil, make(map[NodeID]NodeID))
}

func (b *BDD) quantRec(f NodeID, from int32, vs varsetIndex, combine func(NodeID, NodeID) NodeID, next []int32, memo map[NodeID]NodeID) NodeID {
	if int(from) < len(next) && b.nodeLevel(f) > next[from] {
		return False
	}
	if f.isTerm() || b.nodes[f].level > vs.last {
		return f
	}
	if r, ok := memo[f]; ok {
		return r
	}
	n := b.nodes[f]
	lo := b.quantRec(NodeID(n.lo), n.level+1, vs, combine, next, memo)
	hi := b.quantRec(NodeID(n.hi), n.level+1, vs, combine, next, memo)
	var r NodeID
	if vs.polarity[n.level] != 0 {
		r = combine(lo, hi)
	} else {
		r = b.unique(n.level, int32(lo), int32(hi))
	}
	memo[f] = r
	return r
}

// Unique XORs f over all assignments to the variables in varset.
func (b *BDD) Unique(f, varset NodeID) NodeID {
	if varset.isTerm() {
		return f
	}
	vs := b.newVarsetIndex(varset, false)
	return b.quantRec(f, 0, vs, b.Xor, vs.nextLevels(), make(map[NodeID]NodeID))
}

func (b *BDD) AppUni(l, r NodeID, varset NodeID, op OpCode) NodeID {
	return b.Unique(b.Apply(l, r, op), varset)
}
