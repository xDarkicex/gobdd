package gobdd

import (
	"math/bits"

	"github.com/xDarkicex/memory"
)

// Done releases all resources held by the BDD.
// After Done, the BDD must not be used.
// Matches buddy bdd_done (bdd.h:231).
func (b *BDD) Done() {
	b.pool.Reset()
	b.nodes = nil
	b.var2level = nil
	b.level2var = nil
	b.uniq = nil
	b.cache = nil
	b.pairs = nil
	b.refCount = nil
}

// IsRunning reports whether the BDD is initialized and ready for use.
// Matches buddy bdd_isrunning (bdd.h:234).
func (b *BDD) IsRunning() bool {
	return b.nodes != nil
}

// SetVarNum changes the number of variables.
// If num > current, new variables are added with identity level mapping.
// If num < current, variables beyond num are removed.
// Matches buddy bdd_setvarnum (bdd.h:232). CC=7.
func (b *BDD) SetVarNum(num int32) {
	if num == b.varCnt {
		return
	}
	old := b.var2level
	b.var2level = memory.MustPoolSlice[int32](b.pool, int(num))
	b.var2level = b.var2level[:num]
	b.level2var = memory.MustPoolSlice[int32](b.pool, int(num))
	b.level2var = b.level2var[:num]

	n := int32(len(old))
	if num < n {
		n = num
	}
	for i := int32(0); i < n; i++ {
		b.var2level[i] = old[i]
		b.level2var[old[i]] = i
	}
	for i := n; i < num; i++ {
		b.var2level[i] = i
		b.level2var[i] = i
	}
	b.varCnt = num
}

// ExtVarNum adds n new variables and returns the index of the first new variable.
// Matches buddy bdd_extvarnum (bdd.h:233). CC=2.
func (b *BDD) ExtVarNum(n int32) int32 {
	old := b.varCnt
	b.SetVarNum(old + n)
	return old
}

// SetCacheRatio sets the operator cache size relative to the node table.
// The size is len(nodes) * ratio, clamped to [1024, 262144] and rounded up
// to a power of two.
func (b *BDD) SetCacheRatio(ratio int) {
	if b.cache == nil {
		return
	}
	const minSize, maxSize = 1024, 262144
	size := minSize
	if ratio > maxSize/len(b.nodes) {
		size = maxSize
	} else if ratio > 0 {
		size = max(minSize, len(b.nodes)*ratio)
	}
	pow2 := 1 << bits.Len(uint(size-1))
	b.cache.buckets = make([]cacheEntry, pow2)
	b.cache.mask = uint32(pow2 - 1)
}
