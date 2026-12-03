"""Exact executable reference for LagRange.

No dependency beyond the standard library. ScanOracle and DenseOracle are
substitutes for AF-F14, not implementations of its compressed oracle.
"""
from collections import Counter


def prefixes(a):
    p = [0]
    for x in a:
        p.append(p[-1] + x)
    return p


def pref(p, t):
    """Sum of coordinates <= t, clipping to the coordinate domain."""
    return p[max(0, min(len(p)-1, t+1))]


def cdf_scan(a, b, t):
    p = prefixes(b)
    return sum(x * pref(p, i+t) for i, x in enumerate(a))


def cdf_packed(a, b):
    """All CDF entries, from lag -(D-1) to D-1, by carry-free packing."""
    d = len(a)
    assert d == len(b) and d > 0 and min(a) >= 0 and min(b) >= 0
    if not any(a) or not any(b):
        return [0] * (2*d-1)
    bits = max(1, (d * max(a) * max(b)).bit_length())
    x = y = 0
    for v in a:  # reversed polynomial: a[0] at degree D-1
        x = (x << bits) | v
    for v in reversed(b):
        y = (y << bits) | v
    z = x*y
    mask = (1 << bits)-1
    out = []
    s = 0
    for _ in range(2*d-1):
        s += z & mask
        out.append(s)
        z >>= bits
    assert z == 0
    return out


class Fenwick:
    def __init__(self, a):
        self.n = len(a)
        self.v = [0]*(self.n+1)
        for i, x in enumerate(a):
            self.add(i, x)

    def add(self, i, delta):
        i += 1
        while i <= self.n:
            self.v[i] += delta
            i += i & -i

    def prefix(self, t):
        i = max(0, min(self.n, t+1))
        s = 0
        while i:
            s += self.v[i]
            i -= i & -i
        return s


class ScanOracle:
    def __init__(self, rows):
        self.rows = [tuple(a) for a in rows]
        self.p = [prefixes(a) for a in rows]

    def cdf(self, i, j, t):
        return sum(x * pref(self.p[j], k+t) for k, x in enumerate(self.rows[i]))


class DenseOracle:
    def __init__(self, rows):
        self.d = len(rows[0])
        self.table = [[cdf_packed(a, b) for b in rows] for a in rows]

    def cdf(self, i, j, t):
        if t < 1-self.d:
            return 0
        return self.table[i][j][min(2*self.d-2, t+self.d-1)]


class GapIndex:
    def __init__(self, rows, h, k, oracle=ScanOracle):
        assert rows and rows[0] and h >= 1 and k >= 1
        self.n, self.d = len(rows), len(rows[0])
        assert all(len(a) == self.d and min(a) >= 0 for a in rows)
        self.h, self.k, self.oracle_factory = h, k, oracle
        self.cur = [list(a) for a in rows]
        self.base = [list(a) for a in rows]
        self.bp = [prefixes(a) for a in rows]
        self.fen = [Fenwick(a) for a in rows]
        self.logs = [[] for _ in rows]
        self.stamp = [0]*self.n
        self.bridges = {}
        self.epoch = 0
        self.stats = Counter()
        self.oracle = oracle(self.base)

    def assign(self, i, a, value):
        assert 0 <= i < self.n and 0 <= a < self.d and value >= 0
        delta = value-self.cur[i][a]
        if not delta:
            return
        self.cur[i][a] = value
        self.fen[i].add(a, delta)
        self.logs[i].append((a, delta))
        self.stats['edits'] += 1
        if len(self.logs[i]) == self.h:
            self._rebase(i)

    def _rebase(self, i):
        self.base[i] = self.cur[i].copy()
        self.bp[i] = prefixes(self.base[i])
        self.logs[i].clear()
        self.bridges[i] = [cdf_packed(self.base[i], b) for b in self.base]
        self.epoch += 1
        self.stamp[i] = self.epoch
        self.stats['rebases'] += 1
        self.stats['max_dirty'] = max(self.stats['max_dirty'], len(self.bridges))
        if self.epoch == self.k:
            self.oracle = self.oracle_factory(self.base)
            self.bridges.clear()
            self.stamp = [0]*self.n
            self.epoch = 0
            self.stats['freezes'] += 1

    def _base_total(self, i, j):
        return self.bp[i][-1]*self.bp[j][-1]

    def _row(self, i, j, t):
        if t < 1-self.d:
            return 0
        if t >= self.d-1:
            return self._base_total(i,j)
        return self.bridges[i][j][t+self.d-1]

    def base_cdf(self, i, j, t):
        if t < 1-self.d:
            return 0
        if t >= self.d-1:
            return self._base_total(i,j)
        if self.stamp[i] == self.stamp[j] == 0:
            return self.oracle.cdf(i,j,t)
        if self.stamp[i] >= self.stamp[j]:
            return self._row(i,j,t)
        return self._base_total(i,j) - self._row(j,i,-t-1)

    def cdf(self, i, j, t):
        if t < 1-self.d:
            return 0
        if t >= self.d-1:
            return self.fen[i].prefix(self.d)*self.fen[j].prefix(self.d)
        s = self.base_cdf(i,j,t)
        # C(base_i + delta_i, current_j) = C(base_i, base_j)
        # + C(base_i, delta_j) + C(delta_i, current_j).
        for b, delta in self.logs[j]:
            s += delta * (self.bp[i][-1] - pref(self.bp[i], b-t-1))
        for a, delta in self.logs[i]:
            s += delta * self.fen[j].prefix(a+t)
        return s

    def count(self, i, j, lo, hi):
        return 0 if lo > hi else self.cdf(i,j,hi)-self.cdf(i,j,lo-1)

    def select(self, i, j, rank):
        return select_lag(lambda t: self.cdf(i,j,t), self.d, rank)

    def histogram(self, i, j, lo, hi):
        return report_lags(lambda l,r:self.count(i,j,l,r), self.d,lo,hi)

    def audit(self):
        assert len(self.bridges) <= self.epoch < self.k
        for i in range(self.n):
            assert len(self.logs[i]) < self.h
            row = self.base[i].copy()
            for a, delta in self.logs[i]:
                row[a] += delta
            assert row == self.cur[i]
            assert self.bp[i] == prefixes(self.base[i])
            assert [self.fen[i].prefix(x) for x in range(self.d)] == prefixes(row)[1:]
            assert (i in self.bridges) == (self.stamp[i] > 0)
        for i in range(self.n):
            for j in range(self.n):
                for t in range(1-self.d,self.d):
                    assert self.base_cdf(i,j,t) == cdf_scan(self.base[i],self.base[j],t)


def select_lag(cdf, d, rank):
    if rank < 1 or rank > cdf(d-1):
        raise IndexError('rank outside nonempty lag multiset')
    lo, hi = 1-d, d-1
    while lo < hi:
        mid = (lo+hi)//2
        if cdf(mid) >= rank:
            hi = mid
        else:
            lo = mid+1
    return lo


def report_lags(count, d, lo, hi):
    lo, hi = max(lo,1-d), min(hi,d-1)
    out = []
    def visit(l,r,n):
        if n == 0:
            return
        if l == r:
            out.append((l,n))
            return
        m = (l+r)//2
        left = count(l,m)
        visit(l,m,left)
        visit(m+1,r,n-left)
    if lo <= hi:
        visit(lo,hi,count(lo,hi))
    return out


class RangeGapIndex:
    """Aggregate both row intervals by a canonical segment cover."""
    def __init__(self, rows, h, k, oracle=ScanOracle):
        self.n, self.d = len(rows), len(rows[0])
        self.size = 1 << (self.n-1).bit_length()
        tree = [[0]*self.d for _ in range(2*self.size)]
        for i, a in enumerate(rows):
            tree[self.size+i] = list(a)
        for v in range(self.size-1,0,-1):
            tree[v] = [x+y for x,y in zip(tree[2*v],tree[2*v+1])]
        self.index = GapIndex(tree[1:],h,k,oracle)

    def assign(self, i, a, value):
        assert 0 <= i < self.n and 0 <= a < self.d and value >= 0
        v = self.size+i
        delta = value-self.index.cur[v-1][a]
        while v:
            self.index.assign(v-1,a,self.index.cur[v-1][a]+delta)
            v //= 2

    def cover(self,l,r):
        assert 0 <= l <= r <= self.n
        l,r = l+self.size,r+self.size
        ans = []
        while l < r:
            if l & 1:
                ans.append(l-1); l += 1
            if r & 1:
                r -= 1; ans.append(r-1)
            l//=2; r//=2
        return ans

    def cdf(self,l,r,s,e,t):
        return sum(self.index.cdf(i,j,t) for i in self.cover(l,r) for j in self.cover(s,e))

    def count(self,l,r,s,e,lo,hi):
        return 0 if lo>hi else self.cdf(l,r,s,e,hi)-self.cdf(l,r,s,e,lo-1)

    def select(self,l,r,s,e,rank):
        return select_lag(lambda t:self.cdf(l,r,s,e,t),self.d,rank)

    def histogram(self,l,r,s,e,lo,hi):
        return report_lags(lambda a,b:self.count(l,r,s,e,a,b),self.d,lo,hi)


def masked(a, interval):
    l,r=interval
    return [v if l<=i<r else 0 for i,v in enumerate(a)]


class MaskedOracle:
    """Test-only frozen oracle for source-coordinate masks."""
    def __init__(self, rows, intervals, dense=False):
        self.n,self.d=len(rows),len(rows[0])
        self.rows=[tuple(a) for a in rows]
        self.p=[prefixes(a) for a in rows]
        self.table = None
        if dense:
            self.table={I:[[cdf_packed(masked(a,I),b) for b in rows] for a in rows] for I in intervals}

    def cdf(self, I, i, j, t):
        if self.table is not None:
            return self.table[I][i][j][t+self.d-1]
        l,r=I
        return sum(self.rows[i][a]*pref(self.p[j],a+t) for a in range(l,r))


class MaskedGapIndex(GapIndex):
    """LagRange with a stopped binary source-coordinate tree.

    Bridge rows include both orientations (a source mask breaks symmetry).
    """
    def __init__(self, rows, h, k, block, dense=False):
        assert block>=1
        self.root=(0,len(rows[0])); self.children={}; self.intervals=[]
        def build(I):
            self.intervals.append(I)
            l,r=I
            if r-l>block:
                m=(l+r)//2
                self.children[I]=((l,m),(m,r))
                for J in self.children[I]:build(J)
        build(self.root)
        super().__init__(rows,h,k,lambda z:MaskedOracle(z,self.intervals,dense))

    def _rebase(self,i):
        self.base[i]=self.cur[i].copy()
        self.bp[i]=prefixes(self.base[i]);self.logs[i].clear()
        # Both orientations for the most recently rebased endpoint.
        self.bridges[i]={I:([cdf_packed(masked(self.base[i],I),b) for b in self.base],
                            [cdf_packed(masked(b,I),self.base[i]) for b in self.base])
                         for I in self.intervals}
        self.epoch+=1;self.stamp[i]=self.epoch
        self.stats['rebases']+=1
        self.stats['max_dirty']=max(self.stats['max_dirty'],len(self.bridges))
        if self.epoch==self.k:
            self.oracle=self.oracle_factory(self.base)
            self.bridges.clear();self.stamp=[0]*self.n;self.epoch=0
            self.stats['freezes']+=1

    def base_cdf(self,i,j,t,I=None):
        I=self.root if I is None else I
        l,r=I
        if t<1-self.d:return 0
        if t>=self.d-1:return (self.bp[i][r]-self.bp[i][l])*self.bp[j][-1]
        if self.stamp[i]==self.stamp[j]==0:return self.oracle.cdf(I,i,j,t)
        offset=t+self.d-1
        if self.stamp[i]>=self.stamp[j]:return self.bridges[i][I][0][j][offset]
        return self.bridges[j][I][1][i][offset]

    def cdf_mask(self,I,i,j,t):
        l,r=I
        if t<1-self.d:return 0
        if t>=self.d-1:
            return (self.fen[i].prefix(r-1)-self.fen[i].prefix(l-1))*self.fen[j].prefix(self.d)
        s=self.base_cdf(i,j,t,I)
        for b,delta in self.logs[j]:
            a=max(l,min(r,b-t))
            s+=delta*(self.bp[i][r]-self.bp[i][a])
        for a,delta in self.logs[i]:
            if l<=a<r:s+=delta*self.fen[j].prefix(a+t)
        return s

    def cdf(self,i,j,t):return self.cdf_mask(self.root,i,j,t)

    def count_mask(self,I,i,j,lo,hi):
        return 0 if lo>hi else self.cdf_mask(I,i,j,hi)-self.cdf_mask(I,i,j,lo-1)

    def _select_y(self,j,target):
        # Least coordinate with prefix >= target. Binary search on Fenwick;
        # O(log^2 D), which suffices for the soft-O bounds.
        lo,hi=0,self.d-1
        assert 1<=target<=self.fen[j].prefix(hi)
        while lo<hi:
            mid=(lo+hi)//2
            if self.fen[j].prefix(mid)>=target:hi=mid
            else:lo=mid+1
        return lo

    def _bounds(self,a,lo,hi):
        return max(0,a+lo),min(self.d-1,a+hi)

    def select_pair(self,i,j,lo,hi,rank):
        if not 1<=rank<=self.count(i,j,lo,hi):raise IndexError('invalid pair rank')
        I=self.root
        while I in self.children:
            left,right=self.children[I]
            n=self.count_mask(left,i,j,lo,hi)
            if rank<=n:I=left
            else:rank-=n;I=right
        for a in range(*I):
            x=self.cur[i][a]
            l,r=self._bounds(a,lo,hi)
            if not x or l>r:continue
            before=self.fen[j].prefix(l-1)
            n=x*(self.fen[j].prefix(r)-before)
            if rank>n:rank-=n;continue
            b=self._select_y(j,before+(rank+x-1)//x)
            assert l<=b<=r
            return a,b
        raise AssertionError('inconsistent counts')

    def report_pairs(self,i,j,lo,hi):
        out=[]
        def visit(I,n):
            if n==0:return
            if I in self.children:
                left,right=self.children[I]
                c=self.count_mask(left,i,j,lo,hi)
                visit(left,c);visit(right,n-c);return
            for a in range(*I):
                x=self.cur[i][a]; l,r=self._bounds(a,lo,hi)
                if not x or l>r:continue
                target=self.fen[j].prefix(l-1)+1
                end=self.fen[j].prefix(r)
                while target<=end:
                    b=self._select_y(j,target)
                    out.append((a,b,x*self.cur[j][b]))
                    target=self.fen[j].prefix(b)+1
        visit(self.root,self.count(i,j,lo,hi))
        return out
