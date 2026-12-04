"""BranchPath: exact persistent incremental distance oracle (cubic tile kernel).

None is +infinity. Arbitrary Python integers work. The kernel is deliberately
naive: substitute a deterministic fast finite min-plus kernel for the paper's
conditional speedup. Auxiliary jobs mutate; version semantics never do.
"""
from dataclasses import dataclass
from math import isqrt
from typing import Optional

Dist = Optional[int]


def plus(a: Dist, b: Dist) -> Dist:
    return None if a is None or b is None else a + b


def minimum(a: Dist, b: Dist) -> Dist:
    return b if a is None else a if b is None else min(a, b)


def floyd(n, edges):
    d = [[None] * n for _ in range(n)]
    for i in range(n): d[i][i] = 0
    for u, v, w in edges: d[u][v] = minimum(d[u][v], w)
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j] = minimum(d[i][j], plus(d[i][k], d[k][j]))
    if any(d[i][i] < 0 for i in range(n)):
        raise ValueError('negative cycle')
    return d


def cubic_minplus(a, b):
    n = len(a)
    return [[min(a[i][k] + b[k][j] for k in range(n))
             for j in range(n)] for i in range(n)]


@dataclass(frozen=True)
class Version:
    parent: Optional[int]
    depth: int
    left: tuple
    right: tuple
    grid: int
    weight_bound: int
    jumps: tuple
    arc: Optional[tuple]


@dataclass
class Job:
    ancestor: int
    records: tuple
    tiles: list
    done: int = 0
    calls: int = 0


class BranchPath:
    def __init__(self, n, edges=(), b=None, kernel=cubic_minplus):
        if n < 1: raise ValueError('n must be positive')
        edges = tuple(edges)
        self.n = n
        # floor(n^(2/3)), without floating-point rounding
        lo, hi = 1, n+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**3 <= n*n: lo=mid
            else: hi=mid
        self.b = b if b is not None else lo
        if not 1 <= self.b <= n: raise ValueError('invalid b')
        self.q = min(self.b, isqrt(n*n//self.b))
        self.g = (n + self.q - 1)//self.q
        self.num_tiles = self.g**2
        self.quota = (self.num_tiles + self.b - 1)//self.b
        self.kernel = kernel
        w = max([1]+[abs(w) for _,_,w in edges])
        self.versions = [Version(None, 0, (), (), 0, w, (), None)]
        self.root = floyd(n, edges)
        self.jobs = {}
        self.tiles_built = self.kernel_calls = self.correction_terms = 0
        self.max_scan = self.max_tiles_per_update = 0

    def ready(self, v):
        return v == 0 or (v in self.jobs and self.jobs[v].done == self.num_tiles)

    def _dense(self, v, s, t):
        if v == 0: return self.root[s][t]
        assert self.ready(v)
        q = self.q
        k=(s//q)*self.g+t//q
        return self.jobs[v].tiles[k//self.quota][k%self.quota][s%q][t%q]

    def _check(self, v, s, t):
        if not 0 <= v < len(self.versions): raise IndexError('version')
        if not (0 <= s < self.n and 0 <= t < self.n): raise IndexError('vertex')

    def distance(self, v, s, t):
        self._check(v, s, t)
        answer, scan = None, 0
        while not self.ready(v):
            r = self.versions[v]
            answer = minimum(answer, plus(r.left[s], r.right[t]))
            v = r.parent
            scan += 1
        self.max_scan = max(self.max_scan, scan)
        self.correction_terms += scan
        assert scan < 2*self.b
        return minimum(answer, self._dense(v,s,t))

    def add_arc(self, v, u, w, cost):
        self._check(v,u,w)
        back = self.distance(v,w,u)
        if back is not None and back + cost < 0:
            raise ValueError('negative cycle')
        p = self.versions[v]
        left = tuple(plus(self.distance(v,s,u),cost) for s in range(self.n))
        right = tuple(self.distance(v,w,t) for t in range(self.n))
        vid = len(self.versions)
        depth = p.depth+1
        grid = vid if depth % self.b == 0 else p.grid
        jumps = [v]
        while len(self.versions[jumps[-1]].jumps) >= len(jumps):
            jumps.append(self.versions[jumps[-1]].jumps[len(jumps)-1])
        self.versions.append(Version(v,depth,left,right,grid,max(p.weight_bound,abs(cost)),tuple(jumps),(u,w,cost)))
        if grid == vid:
            ids=[]; a=vid
            for _ in range(self.b):
                ids.append(a); a=self.versions[a].parent
            assert self.ready(a)
            self.jobs[vid] = Job(a, tuple(reversed(ids)), [None]*((self.num_tiles+self.quota-1)//self.quota))
        before=self.tiles_built
        if grid: self._advance(grid)
        self.max_tiles_per_update=max(self.max_tiles_per_update,self.tiles_built-before)
        assert self.tiles_built-before <= self.quota
        return vid

    def _advance(self,z):
        j=self.jobs[z]
        if self.ready(z): return
        j.calls += 1
        chunk=[]
        slot=j.done//self.quota
        for _ in range(min(self.quota,self.num_tiles-j.done)):
            chunk.append(self._tile(z,j.done))
            j.done+=1; self.tiles_built+=1
        j.tiles[slot]=tuple(chunk)
        assert j.calls <= self.b
        if j.calls == self.b: assert self.ready(z)

    def _tile(self,z,k):
        j=self.jobs[z]; q=self.q; n=self.n
        row=(k//self.g)*q; col=(k%self.g)*q
        # All true finite rank-one sums have magnitude <= 3*n*W;
        # a padded sum is strictly above this threshold.
        scale=n*self.versions[z].weight_bound
        sentinel=10*scale
        out=[[self._dense(j.ancestor,row+i,col+t) if row+i<n and col+t<n else None
              for t in range(q)] for i in range(q)]
        for start in range(0,self.b,q):
            ids=j.records[start:start+q]
            a=[[sentinel]*q for _ in range(q)]
            b=[[sentinel]*q for _ in range(q)]
            for k2,rid in enumerate(ids):
                r=self.versions[rid]
                for i in range(q):
                    if row+i<n and r.left[row+i] is not None: a[i][k2]=r.left[row+i]
                    if col+i<n and r.right[col+i] is not None: b[k2][i]=r.right[col+i]
            prod=self.kernel(a,b); self.kernel_calls+=1
            for i in range(q):
                for t in range(q):
                    if prod[i][t] <= 3*scale:
                        out[i][t]=minimum(out[i][t],prod[i][t])
        return tuple(map(tuple,out))

    def first_at_most(self,v,s,t,threshold):
        """Earliest ancestor with finite distance <= threshold, else None."""
        ans=self.distance(v,s,t)
        if ans is None or ans>threshold: return None
        for k in range(len(self.versions[v].jumps)-1,-1,-1):
            j=self.versions[v].jumps
            if k < len(j):
                a=j[k]; d=self.distance(a,s,t)
                if d is not None and d<=threshold: v=a
        return v

    def matrix(self,v):
        return [[self.distance(v,s,t) for t in range(self.n)] for s in range(self.n)]
