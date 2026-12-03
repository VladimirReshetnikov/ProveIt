"""BranchOrderJoin: exact immutable range comparisons and inversions.

Schoolbook multiplication in the bucket engine; no fast-MM exponent claim for
this executable. Fixed integer key domain for the persistent value-count trie.
All intervals are zero-based, half-open. No mutation of published nodes.
"""
from dataclasses import dataclass
from math import isqrt
from typing import Optional


@dataclass(frozen=True, slots=True)
class Count:
    s: int
    left: Optional['Count'] = None
    right: Optional['Count'] = None


def total(t):
    return 0 if t is None else t.s


def add(t, lo, hi, x, d):
    if not d:
        return t
    if not lo <= x < hi:
        raise ValueError('key out of bounds')
    s = total(t) + d
    if hi - lo == 1:
        return Count(s) if s else None
    l = t.left if t else None
    r = t.right if t else None
    mid = (lo + hi) // 2
    if x < mid:
        l = add(l, lo, mid, x, d)
    else:
        r = add(r, mid, hi, x, d)
    # Signed column-tree aggregates may vanish by cancellation; never drop
    # children merely because the root sum is zero.
    return Count(s, l, r) if l is not None or r is not None else None


def sum_range(t, lo, hi, a, b):
    if t is None or b <= lo or hi <= a:
        return 0
    if a <= lo and hi <= b:
        return t.s
    mid = (lo + hi) // 2
    return sum_range(t.left, lo, mid, a, b) + sum_range(t.right, mid, hi, a, b)


@dataclass(frozen=True, slots=True)
class Pos:
    counts: Optional[Count]
    left: Optional['Pos'] = None
    right: Optional['Pos'] = None
    value: Optional[int] = None


def pos_set(t, lo, hi, i, old, new, u0, u1):
    c = t.counts if t else None
    if old is not None:
        c = add(c, u0, u1, old, -1)
    c = add(c, u0, u1, new, 1)
    if hi - lo == 1:
        return Pos(c, value=new)
    l = t.left if t else None
    r = t.right if t else None
    mid = (lo + hi) // 2
    if i < mid:
        l = pos_set(l, lo, mid, i, old, new, u0, u1)
    else:
        r = pos_set(r, mid, hi, i, old, new, u0, u1)
    return Pos(c, l, r)


def pos_get(t, lo, hi, i):
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if i < mid:
            t, hi = t.left, mid
        else:
            t, lo = t.right, mid
    return t.value


def pos_range(t, lo, hi, a, b, x, y, u0, u1):
    if t is None or b <= lo or hi <= a or x >= y:
        return 0
    if a <= lo and hi <= b:
        return sum_range(t.counts, u0, u1, x, y)
    mid = (lo + hi) // 2
    return (pos_range(t.left, lo, mid, a, b, x, y, u0, u1)
            + pos_range(t.right, mid, hi, a, b, x, y, u0, u1))


def materialize(t):
    if t is None:
        return []
    if t.value is not None:
        return [t.value]
    out = []
    stack = [t]
    while stack:
        z = stack.pop()
        if z.value is not None:
            out.append(z.value)
        else:
            if z.right:
                stack.append(z.right)
            if z.left:
                stack.append(z.left)
    return out


@dataclass(frozen=True, slots=True)
class Row:
    cols: Optional[Count]
    left: Optional['Row'] = None
    right: Optional['Row'] = None


def grid_add(t, lo, hi, i, j, d, m):
    if not d:
        return t
    c = add(t.cols if t else None, 0, m, j, d)
    if hi - lo == 1:
        return Row(c) if c else None
    l = t.left if t else None
    r = t.right if t else None
    mid = (lo + hi) // 2
    if i < mid:
        l = grid_add(l, lo, mid, i, j, d, m)
    else:
        r = grid_add(r, mid, hi, i, j, d, m)
    return Row(c, l, r) if l is not None or r is not None else None


def rect(t, lo, hi, a, b, c, d, m):
    if t is None or b <= lo or hi <= a or a >= b or c >= d:
        return 0
    if a <= lo and hi <= b:
        return sum_range(t.cols, 0, m, c, d)
    mid = (lo + hi) // 2
    return rect(t.left, lo, mid, a, b, c, d, m) + rect(t.right, mid, hi, a, b, c, d, m)


def schoolbook(A, B):
    """Exact product A (r x s), B (s x c)."""
    r, s, c = len(A), len(B), len(B[0])
    out = [[0] * c for _ in range(r)]
    for i in range(r):
        for h in range(s):
            a = A[i][h]
            if a:
                for j in range(c):
                    out[i][j] += a * B[h][j]
    return out


def signed_dominance(X, Y, nr, nc, t, delta_side, mm=schoolbook, stats=None):
    """Return sum_{x>y} wx*wy per block pair.

    Each atom is (value, block, signed weight). One designated side has few
    atoms. Sort X before Y at ties, so Y preceding X is equivalent to x>y.
    Each bucket contains <=t designated atoms, independent of total bucket size.
    """
    if t < 1 or delta_side not in (0, 1):
        raise ValueError('bad bucket parameters')
    events = sorted([(x, 0, i, w) for x, i, w in X]
                    + [(y, 1, j, w) for y, j, w in Y])
    buckets = [[]]
    used = 0
    for e in events:
        if e[1] == delta_side and used == t:
            buckets.append([])
            used = 0
        buckets[-1].append(e)
        used += (e[1] == delta_side)
    s = len(buckets)
    A = [[0] * s for _ in range(nr)]
    B = [[0] * nc for _ in range(s)]
    prefix = [0] * nc
    local = [[0] * nc for _ in range(nr)]
    comparisons = 0
    for h, bucket in enumerate(buckets):
        B[h] = prefix[:]
        xs, ys = [], []
        for p, (val, side, block, w) in enumerate(bucket):
            if side == 0:
                A[block][h] += w
                xs.append((p, block, w))
            else:
                prefix[block] += w
                ys.append((p, block, w))
        for xp, i, wx in xs:
            for yp, j, wy in ys:
                comparisons += 1
                if yp < xp:
                    local[i][j] += wx * wy
    prod = mm(A, B)
    if stats is not None:
        stats.append({'rows': nr, 'inner': s, 'cols': nc,
                      'local_candidate_pairs': comparisons,
                      'designated_atoms': len(X if delta_side == 0 else Y),
                      'other_atoms': len(Y if delta_side == 0 else X),
                      'bucket_cap': t})
    return [[prod[i][j] + local[i][j] for j in range(nc)] for i in range(nr)]


def naive_inv(xs):
    # Merge-sort inversion count, strict comparisons, O(len(xs) log len(xs)).
    if len(xs) < 2:
        return 0
    def rec(a):
        if len(a) < 2:
            return a, 0
        mid = len(a) // 2
        x, u = rec(a[:mid]); y, v = rec(a[mid:])
        i = j = 0; z = []; count = u + v
        while i < len(x) and j < len(y):
            if x[i] <= y[j]:
                z.append(x[i]); i += 1
            else:
                z.append(y[j]); j += 1; count += len(x)-i
        z.extend(x[i:]); z.extend(y[j:])
        return z, count
    return rec(list(xs))[1]


@dataclass(frozen=True, slots=True)
class BranchOrderJoin:
    n: int
    b: int
    m: int
    u0: int
    u1: int
    pos: Pos
    q: Optional[Row]
    h: Optional[Row]

    @classmethod
    def build(cls, values, b=None, domain=(-2**31, 2**31), t=None, mm=schoolbook):
        a = tuple(values); n = len(a)
        if n == 0:
            raise ValueError('nonempty array required')
        if b is None:
            b = isqrt(n-1)+1
        u0, u1 = domain
        if b < 1 or not u0 < u1 or any(not u0 <= x < u1 for x in a):
            raise ValueError('invalid block size/domain')
        m = (n+b-1)//b
        p = None
        for i,x in enumerate(a):
            p = pos_set(p,0,n,i,None,x,u0,u1)
        atoms = [(x,i//b,1) for i,x in enumerate(a)]
        if t is None:
            t = max(1,isqrt(n))
        C = signed_dominance(atoms,atoms,m,m,t,0,mm)
        q = h = None
        for i in range(m):
            for j in range(m):
                q = grid_add(q,0,m,i,j,C[i][j],m)
                if i < j:
                    h = grid_add(h,0,m,i,j,C[i][j],m)
            h = grid_add(h,0,m,i,i,naive_inv(a[i*b:min(n,(i+1)*b)]),m)
        return cls(n,b,m,u0,u1,p,q,h)

    def _range(self,l,r):
        if not 0 <= l <= r <= self.n:
            raise IndexError((l,r))

    def get(self,i):
        if not 0 <= i < self.n:
            raise IndexError(i)
        return pos_get(self.pos,0,self.n,i)

    def _less(self,p,l,r,x):
        return pos_range(p,0,self.n,l,r,self.u0,x,self.u0,self.u1)

    def _greater(self,p,l,r,x):
        return r-l-self._less(p,l,r,x+1)

    def _bounds(self,j):
        return j*self.b,min(self.n,(j+1)*self.b)

    def _split(self,l,r):
        # Full final (possibly short) block counts as interior if included.
        a = (l+self.b-1)//self.b
        c = self.m if r == self.n else r//self.b
        if a >= c:
            return 0,0,l,l,list(range(l,r))
        L,R = a*self.b,min(self.n,c*self.b)
        return a,c,L,R,list(range(l,L))+list(range(R,r))

    def gt(self,l,r,s,t):
        self._range(l,r); self._range(s,t)
        a,c,L,R,F = self._split(l,r)
        d,e,S,T,G = self._split(s,t)
        z = rect(self.q,0,self.m,a,c,d,e,self.m)
        for i in F:
            z += self._less(self.pos,s,t,self.get(i))
        for j in G:
            z += self._greater(self.pos,L,R,self.get(j))
        return z

    def compare(self,l,r,s,t):
        gt = self.gt(l,r,s,t); lt = self.gt(s,t,l,r)
        return gt,(r-l)*(t-s)-gt-lt,lt

    def inversions(self,l,r):
        self._range(l,r)
        a,c,L,R,F = self._split(l,r)
        z = rect(self.h,0,self.m,a,c,a,c,self.m)
        for i in F:
            z += self._less(self.pos,i+1,r,self.get(i))
        for j in F:
            if L < min(R,j):
                z += self._greater(self.pos,L,min(R,j),self.get(j))
        return z

    def set(self,i,x):
        old = self.get(i)
        if not self.u0 <= x < self.u1:
            raise ValueError('key out of bounds')
        if x == old:
            return self
        p = pos_set(self.pos,0,self.n,i,old,x,self.u0,self.u1)
        j = i//self.b; q,h = self.q,self.h
        for c in range(self.m):
            l,r = self._bounds(c)
            # D(Delta,new)+D(old,Delta), valid also at diagonal.
            a = self._less(p,l,r,x)-self._less(p,l,r,old)
            d = self._greater(self.pos,l,r,x)-self._greater(self.pos,l,r,old)
            q = grid_add(q,0,self.m,j,c,a,self.m)
            q = grid_add(q,0,self.m,c,j,d,self.m)
            if j < c:
                h = grid_add(h,0,self.m,j,c,a,self.m)
            if c < j:
                h = grid_add(h,0,self.m,c,j,d,self.m)
        l,r = self._bounds(j)
        d = (self._greater(p,l,i,x)+self._less(p,i+1,r,x)
             -self._greater(self.pos,l,i,old)-self._less(self.pos,i+1,r,old))
        h = grid_add(h,0,self.m,j,j,d,self.m)
        return BranchOrderJoin(self.n,self.b,self.m,self.u0,self.u1,p,q,h)

    def batch_set(self, edits, *, method='bucket', t=None, mm=schoolbook, stats=None):
        """Atomic last-write-wins transaction. Only final effective edits count.

        'point' uses sequential path copying, 'bucket' uses the signed matrix
        compiler. Both return the original root on a net no-op.
        """
        latest = {}
        for i,x in edits:
            if not 0 <= i < self.n or not self.u0 <= x < self.u1:
                raise ValueError('invalid edit')
            latest[i] = x
        changes = [(i,self.get(i),x) for i,x in latest.items() if self.get(i) != x]
        if not changes:
            return self
        if method == 'point':
            v = self
            for i,_,x in changes:
                v = v.set(i,x)
            return v
        if method != 'bucket':
            raise ValueError('unknown method')
        blocks = sorted({i//self.b for i,_,_ in changes})
        ids = {j:i for i,j in enumerate(blocks)}
        a = materialize(self.pos); z = a[:]
        p = self.pos
        D = []
        for i,old,new in changes:
            p = pos_set(p,0,self.n,i,old,new,self.u0,self.u1)
            z[i] = new
            D.extend([(old,ids[i//self.b],-1),(new,ids[i//self.b],1)])
        old_atoms = [(x,i//self.b,1) for i,x in enumerate(a)]
        new_atoms = [(x,i//self.b,1) for i,x in enumerate(z)]
        if t is None:
            t = max(1,isqrt(len(D)))
        R = signed_dominance(D,new_atoms,len(blocks),self.m,t,0,mm,stats)
        S = signed_dominance(old_atoms,D,self.m,len(blocks),t,1,mm,stats)
        q,h = self.q,self.h
        for pidx,j in enumerate(blocks):
            for c in range(self.m):
                u,v = R[pidx][c],S[c][pidx]
                q = grid_add(q,0,self.m,j,c,u,self.m)
                q = grid_add(q,0,self.m,c,j,v,self.m)
                if j < c:
                    h = grid_add(h,0,self.m,j,c,u,self.m)
                if c < j:
                    h = grid_add(h,0,self.m,c,j,v,self.m)
            l,r = self._bounds(j)
            h = grid_add(h,0,self.m,j,j,naive_inv(z[l:r])-naive_inv(a[l:r]),self.m)
        # p remains the new positional root (pidx is a separate variable).
        return BranchOrderJoin(self.n,self.b,self.m,self.u0,self.u1,p,q,h)


def strassen_panel(A, B, cutoff=16):
    """Optional exact square-panel engine using Strassen recursion.

    Pads the outer dimensions to the next power of two, and splits the inner
    dimension into panels of that size. It is a reference, not a tuned engine.
    The caller currently materializes the complete factors, rather than the
    streamed panels in the theoretical space bound.
    """
    if cutoff < 1:
        raise ValueError('cutoff must be positive')
    r,s,c = len(A),len(B),len(B[0])
    d=1 << (max(r,c)-1).bit_length()
    def plus(X,Y,sign=1):
        return [[x+sign*y for x,y in zip(a,b)] for a,b in zip(X,Y)]
    def blocks(X):
        k=len(X)//2
        return ([row[:k] for row in X[:k]], [row[k:] for row in X[:k]],
                [row[:k] for row in X[k:]], [row[k:] for row in X[k:]])
    def rec(X,Y):
        if len(X)<=cutoff:
            return schoolbook(X,Y)
        a,b,c,d=blocks(X); e,f,g,h=blocks(Y)
        p1=rec(plus(a,d),plus(e,h))
        p2=rec(plus(c,d),e)
        p3=rec(a,plus(f,h,-1))
        p4=rec(d,plus(g,e,-1))
        p5=rec(plus(a,b),h)
        p6=rec(plus(c,a,-1),plus(e,f))
        p7=rec(plus(b,d,-1),plus(g,h))
        z11=plus(plus(plus(p1,p4),p5,-1),p7)
        z12=plus(p3,p5)
        z21=plus(p2,p4)
        z22=plus(plus(plus(p1,p2,-1),p3),p6)
        return [a+b for a,b in zip(z11,z12)]+[a+b for a,b in zip(z21,z22)]
    out=[[0]*c for _ in range(r)]
    for start in range(0,s,d):
        end=min(s,start+d); k=end-start
        X=[row[start:end]+[0]*(d-k) for row in A]+[[0]*d for _ in range(d-r)]
        Y=[row+[0]*(d-c) for row in B[start:end]]+[[0]*d for _ in range(d-k)]
        Z=rec(X,Y)
        for i in range(r):
            for j in range(c):
                out[i][j]+=Z[i][j]
    return out
