"""Exact prototype of the Pooled Product-Measure Index (PPMI).

The frozen backend explicitly computes a triangular table. It is a correctness
substitute for AF-F14, NOT an implementation of its asymptotic algorithm.
All positions are 0-based; selection ranks are 1-based; intervals half-open.
"""
from dataclasses import dataclass
from typing import Optional


@dataclass(frozen=True, slots=True)
class Cell:
    left: Optional['Cell'] = None
    right: Optional['Cell'] = None
    value: int = 0


def get(t, n, i):
    if t is None:
        return 0
    if n == 1:
        return t.value
    half = n // 2
    return get(t.left, half, i) if i < half else get(t.right, half, i-half)


def put(t, n, i, v):
    if n == 1:
        return Cell(value=v) if v else None
    a, b = (t.left, t.right) if t else (None, None)
    half = n // 2
    if i < half:
        a = put(a, half, i, v)
    else:
        b = put(b, half, i-half, v)
    return Cell(a, b) if a or b else None


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


@dataclass(frozen=True, slots=True)
class Version:
    parent: int
    pos: int
    delta: int
    root: Optional[Cell]
    norm: int


class Arena:
    """Scalar landmark compiler. Every local version has a stable ordinal."""
    def __init__(self, d, h, freeze_every, capacity):
        assert d >= h >= 1 and freeze_every >= 1 and capacity >= 1
        self.d, self.h, self.k, self.capacity = d, h, freeze_every, capacity
        self.v = [Version(-1, 0, 0, None, 0)]
        self.mark = {0: 0}
        self.dense = [[0]*d]
        self.pending = {0: [0]}
        self.sealed = []
        self.scratch = [0]*d
        self.since = 0
        self.promotions = self.freezes = self.pair_calls = 0
        self.residual_steps = 0

    def walk(self, u):
        path = []
        while u not in self.mark:
            path.append(u)
            u = self.v[u].parent
        return u, path

    def pair(self, i, j):
        self.pair_calls += 1
        if i < j:
            i, j = j, i
        return self.sealed[i][j] if i < len(self.sealed) else self.pending[i][j]

    def freeze(self):
        # Substitute only: a real implementation invokes the thin oracle.
        self.sealed = [[dot(z, w) for w in self.dense[:i+1]]
                       for i, z in enumerate(self.dense)]
        self.pending.clear()
        self.since = 0
        self.freezes += 1

    def set(self, parent, i, x, bulk=False):
        if len(self.v) >= self.capacity:
            raise OverflowError('local capacity')
        old = self.v[parent]
        y = get(old.root, self.d, i)
        w = len(self.v)
        self.v.append(Version(parent, i, x-y, put(old.root, self.d, i, x),
                              old.norm+x*x-y*y))
        a, path = self.walk(w)
        if len(path) == 2*self.h:
            p = path[self.h]
            edges = [self.v[e] for e in path[self.h:]]
            aid = self.mark[a]
            z = self.dense[aid].copy()
            for e in edges:
                z[e.pos] += e.delta
            ordinal = len(self.dense)
            if not bulk:
                row = [self.pair(aid, j) +
                       sum(e.delta*oldz[e.pos] for e in edges)
                       for j, oldz in enumerate(self.dense)]
                self.pending[ordinal] = row + [self.v[p].norm]
            self.dense.append(z)
            self.mark[p] = ordinal
            self.promotions += 1
            self.since += 1
            if not bulk and self.since >= self.k:
                self.freeze()
        assert len(self.walk(w)[1]) < 2*self.h
        return w

    def inner(self, u, v):
        a, ep = self.walk(u)
        b, fp = self.walk(v)
        za, zb = self.dense[self.mark[a]], self.dense[self.mark[b]]
        ans = self.pair(self.mark[a], self.mark[b])
        self.residual_steps += len(ep) + 2*len(fp)
        for f in fp:
            e = self.v[f]
            self.scratch[e.pos] += e.delta
            ans += e.delta*za[e.pos]
        for f in ep:
            e = self.v[f]
            ans += e.delta*(zb[e.pos]+self.scratch[e.pos])
        for f in fp:
            self.scratch[self.v[f].pos] = 0
        return ans

    def check(self):
        assert len(self.dense) == len(self.mark)
        assert self.promotions <= (len(self.v)-1)//self.h
        assert not any(self.scratch)
        for u in range(len(self.v)):
            assert len(self.walk(u)[1]) < 2*self.h
        for u, a in self.mark.items():
            assert self.dense[a] == [get(self.v[u].root, self.d, i) for i in range(self.d)]
        for i, z in enumerate(self.dense):
            for j, y in enumerate(self.dense[:i+1]):
                assert self.pair(i, j) == dot(z, y)


@dataclass(frozen=True, slots=True)
class Block:
    local: int
    left: Optional['Block'] = None
    right: Optional['Block'] = None
    value: int = 0


class PPMI:
    """One arena per level; arbitrary historical branching, exact measures.

    The binary mode permits all sixteen Boolean truth tables on membership.
    A mask is encoded by bit (2*a+b) for the membership pair (a,b).
    """
    def __init__(self, d, capacity, h=2, freeze_every=3, binary=False):
        if d < 2 or d & (d-1):
            raise ValueError('d must be a power of two >= 2')
        if not 1 <= h <= d or capacity < 1:
            raise ValueError('invalid spacing or capacity')
        self.d, self.h, self.capacity, self.binary = d, h, capacity, binary
        self.depth = d.bit_length()-1
        self.arenas = [Arena(d, h, freeze_every, capacity) for _ in range(self.depth+1)]
        zero = Block(0)
        for _ in range(self.depth):
            zero = Block(0, zero, zero)
        self.roots = [zero]
        self.bulk = False
        self.overlay_copies = 0
        self.node_queries = 0
        self.scan_fallbacks = 0

    def set(self, version, i, x):
        if not 0 <= version < len(self.roots) or not 0 <= i < self.d:
            raise IndexError('version or coordinate')
        if not isinstance(x, int) or x < 0 or (self.binary and x not in (0,1)):
            raise ValueError('invalid coordinate')
        if len(self.roots) >= self.capacity:
            raise OverflowError('global capacity')
        def update(b, depth, width, pos):
            ident = self.arenas[depth].set(b.local, pos, x, self.bulk)
            self.overlay_copies += 1
            if width == 1:
                return Block(ident, value=x)
            half = width//2
            if pos < half:
                return Block(ident, update(b.left, depth+1, half, pos), b.right)
            return Block(ident, b.left, update(b.right, depth+1, half, pos-half))
        root = update(self.roots[version], 0, self.d, i)
        self.roots.append(root)
        return len(self.roots)-1

    @classmethod
    def bulk_load(cls, d, capacity, records, **kwargs):
        out = cls(d, capacity, **kwargs)
        out.bulk = True
        for parent, pos, value in records:
            out.set(parent, pos, value)
        for arena in out.arenas:
            arena.freeze()
        out.bulk = False
        return out

    def get(self, version, i):
        if not 0 <= i < self.d or not 0 <= version < len(self.roots):
            raise IndexError('version or coordinate')
        b, width = self.roots[version], self.d
        while width > 1:
            width //= 2
            if i < width:
                b = b.left
            else:
                b = b.right
                i -= width
        return b.value

    def locate(self, version, start, size):
        if not 0 <= version < len(self.roots):
            raise IndexError('version')
        if size < 1 or size & (size-1) or start < 0 or start % size or start+size > self.d:
            raise ValueError('not a dyadic block')
        b, width, depth = self.roots[version], self.d, 0
        while width > size:
            width //= 2
            depth += 1
            if start < width:
                b = b.left
            else:
                b = b.right
                start -= width
        return b, depth

    def _args(self, u, v, start_u, start_v, size, mask):
        if self.bulk:
            raise RuntimeError('queries during bulk build')
        if mask is not None and (not self.binary or not isinstance(mask, int) or not 0 <= mask < 16):
            raise ValueError('mask requires binary mode and 0 <= mask < 16')
        size = self.d if size is None else size
        a, depth = self.locate(u, start_u, size)
        b, dep2 = self.locate(v, start_v, size)
        assert depth == dep2
        return a, b, depth, size

    def _mass(self, a, b, depth, width, mask):
        self.node_queries += 1
        ar = self.arenas[depth]
        both = ar.inner(a.local, b.local)
        if mask is None:
            return both
        x, y = ar.v[a.local].norm, ar.v[b.local].norm
        cells = (width-x-y+both, y-both, x-both, both)
        assert min(cells) >= 0
        return sum(c for k,c in enumerate(cells) if mask & (1 << k))

    def total(self, u, v, *, start_u=0, start_v=0, size=None, mask=None):
        a,b,dep,w = self._args(u,v,start_u,start_v,size,mask)
        return self._mass(a,b,dep,w,mask)

    def prefix(self, u, v, t, *, start_u=0, start_v=0, size=None, mask=None):
        a,b,dep,w = self._args(u,v,start_u,start_v,size,mask)
        if not 0 <= t <= w:
            raise ValueError('invalid prefix')
        ans = 0
        while t:
            if t == w:
                return ans + self._mass(a,b,dep,w,mask)
            half = w//2
            if t <= half:
                a,b = a.left,b.left
            else:
                ans += self._mass(a.left,b.left,dep+1,half,mask)
                a,b = a.right,b.right
                t -= half
            w,dep = half,dep+1
        return ans

    def range_mass(self, u, v, lo, hi, **kwargs):
        if lo > hi:
            raise ValueError('reversed interval')
        return self.prefix(u,v,hi,**kwargs)-self.prefix(u,v,lo,**kwargs)

    def select(self, u, v, rank, *, start_u=0, start_v=0, size=None, mask=None):
        a,b,dep,w = self._args(u,v,start_u,start_v,size,mask)
        total = self._mass(a,b,dep,w,mask)
        if not 1 <= rank <= total:
            raise ValueError('rank outside measure')
        offset = 0
        while w > 1:
            half = w//2
            left = self._mass(a.left,b.left,dep+1,half,mask)
            if rank <= left:
                a,b = a.left,b.left
            else:
                rank -= left
                offset += half
                a,b = a.right,b.right
            w,dep = half,dep+1
        return offset

    def next_nonzero(self, u, v, lo, **kwargs):
        p = self.prefix(u,v,lo,**kwargs)
        if p == self.total(u,v,**kwargs):
            return None
        return self.select(u,v,p+1,**kwargs)

    def report(self, u, v, *, start_u=0, start_v=0, size=None, mask=None):
        a,b,dep,w = self._args(u,v,start_u,start_v,size,mask)
        # A budget in node calls, not elapsed Python time. At the theoretical
        # oracle's O(h) query bound this switches to linear scanning in O(w).
        budget = (w+self.h-1)//self.h if w >= self.h else 0
        stack = [(a,b,dep,w,0)]
        result, calls = [], 0
        while stack and calls < budget:
            x,y,l,n,off = stack.pop()
            calls += 1
            if self._mass(x,y,l,n,mask) == 0:
                continue
            if n == 1:
                result.append(off)
            else:
                half = n//2
                stack.append((x.right,y.right,l+1,half,off+half))
                stack.append((x.left,y.left,l+1,half,off))
        if not stack:
            return result
        self.scan_fallbacks += 1
        result = []
        stack = [(a,b,w,0)]
        while stack:
            x,y,n,off = stack.pop()
            if n == 1:
                good = x.value*y.value if mask is None else (mask >> (2*x.value+y.value)) & 1
                if good:
                    result.append(off)
            else:
                half = n//2
                stack.append((x.right,y.right,half,off+half))
                stack.append((x.left,y.left,half,off))
        return result

    def check(self):
        for ar in self.arenas:
            assert len(ar.v) == len(self.roots)
            ar.check()
        assert self.overlay_copies == (len(self.roots)-1)*(self.depth+1)
