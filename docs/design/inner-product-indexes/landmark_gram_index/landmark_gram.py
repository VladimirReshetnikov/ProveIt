"""Reference compiler for the persistent Landmark Gram Index.

No external dependencies. DenseOracle and ScanOracle are exact stand-ins;
NEITHER implements the assumed AF-F14 thin-product theorem. The rest of the
algorithm implements the online landmark, bridge, and freeze constructions.
The fixed capacity counts the root, as in the paper.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Callable, Protocol, Sequence


@dataclass(frozen=True, slots=True)
class Node:
    left: Node | None = None
    right: Node | None = None
    value: int = 0


def build(a: Sequence[int], l: int, r: int) -> Node:
    if r-l == 1:
        return Node(value=a[l])
    m = (l+r)//2
    return Node(build(a,l,m), build(a,m,r))


def at(t: Node, l: int, r: int, i: int) -> int:
    while r-l > 1:
        m = (l+r)//2
        if i < m:
            assert t.left is not None
            t,r = t.left,m
        else:
            assert t.right is not None
            t,l = t.right,m
    return t.value


def change(t: Node, l: int, r: int, i: int, x: int) -> Node:
    if r-l == 1:
        return Node(value=x)
    m = (l+r)//2
    assert t.left is not None and t.right is not None
    if i < m:
        return Node(change(t.left,l,m,i,x),t.right)
    return Node(t.left,change(t.right,m,r,i,x))


def dot(a: Sequence[int], b: Sequence[int]) -> int:
    return sum(x*y for x,y in zip(a,b,strict=True))


class Oracle(Protocol):
    def query(self, i: int, j: int) -> int: ...


class DenseOracle:
    """Exact materialized triangular table; not the theoretical oracle."""
    def __init__(self, rows: Sequence[tuple[int,...]]):
        self.table = tuple(tuple(dot(a,b) for b in rows[:i+1])
                           for i,a in enumerate(rows))

    def query(self, i: int, j: int) -> int:
        return self.table[max(i,j)][min(i,j)]


class ScanOracle:
    """Exact scan of the frozen vectors, not the theoretical oracle."""
    def __init__(self, rows: Sequence[tuple[int,...]]):
        self.rows = tuple(rows)

    def query(self, i: int, j: int) -> int:
        return dot(self.rows[i], self.rows[j])


@dataclass(frozen=True, slots=True)
class Version:
    parent: int
    coordinate: int
    delta: int
    root: Node
    norm2: int
    depth: int


@dataclass(slots=True)
class Counts:
    updates: int = 0
    promotions: int = 0
    rebuilds: int = 0
    bridge_entries: int = 0
    bridge_terms: int = 0
    frozen_queries: int = 0
    public_queries: int = 0
    query_terms: int = 0
    max_residual: int = 0
    max_pending_cells: int = 0
    marking_steps: int = 0


class LandmarkGram:
    """Sequential shared arena. Integer version handles are arena-local.

    Parameters h and freeze_every are explicit so small tests can exercise
    rebuilds without the theorem's enormous L >= D**18 regime. The paper's
    theoretical choice is h=ceil(D**.437), L=1+floor((capacity-1)/h),
    K=ceil(L/D**.063). A production backend would pad to L rows internally.
    """
    def __init__(self, initial: Sequence[int], capacity: int, h: int,
                 freeze_every: int, oracle: Callable[[Sequence[tuple[int,...]]],Oracle]=DenseOracle):
        if not initial or capacity < 1 or h < 1 or freeze_every < 1:
            raise ValueError("nonempty initial vector and positive parameters required")
        self.d = len(initial)
        self.capacity = capacity
        self.h = h
        self.k = freeze_every
        self.oracle_factory = oracle
        r = tuple(initial)
        self.versions = [Version(-1,-1,0,build(r,0,self.d),dot(r,r),0)]
        self.landmark = [0]  # -1 means unmarked; indexed by version ID
        self.landmark_versions = [0]
        self.rows = [r]
        self.sealed = 0
        self.index: Oracle | None = None
        self.pending: list[tuple[int,...]] = [(dot(r,r),)]
        self.pending_cells = 1
        self.since_freeze = 0
        self.scratch = [0]*self.d
        self.counts = Counts(max_pending_cells=1)
        # Debug-only witness for the disjoint-charge proof. Total O(number of versions).
        self.charged: set[int] = set()

    def _check_v(self,v: int) -> None:
        if not 0 <= v < len(self.versions):
            raise IndexError("invalid version")

    def _check_i(self,i: int) -> None:
        if not 0 <= i < self.d:
            raise IndexError("invalid coordinate")

    def get(self,v: int,i: int) -> int:
        self._check_v(v); self._check_i(i)
        return at(self.versions[v].root,0,self.d,i)

    def norm2(self,v: int) -> int:
        self._check_v(v)
        return self.versions[v].norm2

    def _path(self,v: int) -> tuple[int,list[int]]:
        """Nearest landmark version and descending IDs of residual edge children."""
        edges = []
        while self.landmark[v] < 0:
            edges.append(v)
            v = self.versions[v].parent
        return v,edges

    def _pair(self,i: int,j: int) -> int:
        i,j = max(i,j),min(i,j)
        if i < self.sealed:
            assert self.index is not None
            self.counts.frozen_queries += 1
            return self.index.query(i,j)
        return self.pending[i-self.sealed][j]

    def _freeze(self) -> None:
        # A real AF-F14 backend takes the dense rows, pads to L, and compresses.
        self.index = self.oracle_factory(tuple(self.rows))
        self.sealed = len(self.rows)
        self.pending = []
        self.pending_cells = 0
        self.since_freeze = 0
        self.counts.rebuilds += 1

    def _promote(self,a: int,p: int,edges: list[int],*,bridges: bool) -> None:
        # Edges are exactly the h edges from old landmark a to new landmark p,
        # listed in reverse order. Additive deltas commute, even for overwrites.
        assert len(edges) == self.h and self.landmark[p] < 0
        ai = self.landmark[a]
        r = list(self.rows[ai])
        edits = [(self.versions[e].coordinate,self.versions[e].delta) for e in edges]
        for k,d in edits:
            r[k] += d
        i = len(self.rows)
        if bridges:
            row = []
            for j,b in enumerate(self.rows):
                row.append(self._pair(ai,j)+sum(d*b[k] for k,d in edits))
            row.append(self.versions[p].norm2)
            self.pending.append(tuple(row))
            self.pending_cells += len(row)
            self.counts.bridge_entries += i
            self.counts.bridge_terms += i*len(edits)
            self.counts.max_pending_cells = max(self.counts.max_pending_cells,self.pending_cells)
        self.landmark[p] = i
        self.landmark_versions.append(p)
        self.rows.append(tuple(r))
        self.counts.promotions += 1
        self.since_freeze += 1
        if bridges and self.since_freeze >= self.k:
            self._freeze()

    def _set(self,v: int,i: int,x: int,*,bridges: bool) -> int:
        self._check_v(v); self._check_i(i)
        if len(self.versions) >= self.capacity:
            raise OverflowError("arena capacity exceeded")
        old = self.versions[v]
        y = at(old.root,0,self.d,i)
        w = len(self.versions)
        self.versions.append(Version(v,i,x-y,change(old.root,0,self.d,i,x),
                                     old.norm2+x*x-y*y,old.depth+1))
        self.landmark.append(-1)
        self.counts.updates += 1
        a,path = self._path(w)
        self.counts.marking_steps += len(path)
        assert len(path) <= 2*self.h
        if len(path) == 2*self.h:
            # path[0:h] are h descendants strictly below p, including w.
            p = path[self.h]
            credit = set(path[:self.h])
            assert len(credit)==self.h and not credit & self.charged
            self.charged.update(credit)
            self._promote(a,p,path[self.h:],bridges=bridges)
        return w

    def set(self,v: int,i: int,x: int) -> int:
        return self._set(v,i,x,bridges=True)

    def append_batch(self, updates: Sequence[tuple[int,int,int]]) -> list[int]:
        """Parents can reference earlier IDs in this batch; no interleaved queries.
        Validate the whole batch before mutating. Then perform one freeze, with
        no bridge-row construction for new landmarks. The mock backends are exact.
        """
        if len(self.versions)+len(updates)>self.capacity:
            raise OverflowError("arena capacity exceeded")
        for t,(v,i,_) in enumerate(updates):
            if not 0<=v<len(self.versions)+t:
                raise IndexError("invalid parent in batch")
            self._check_i(i)
        out = [self._set(v,i,x,bridges=False) for v,i,x in updates]
        if updates:
            self._freeze()
        return out

    def inner(self,u: int,v: int) -> int:
        self._check_v(u); self._check_v(v)
        self.counts.public_queries += 1
        if u == v:
            return self.versions[u].norm2
        a,x = self._path(u); b,y = self._path(v)
        ai,bi = self.landmark[a],self.landmark[b]
        assert len(x)<2*self.h and len(y)<2*self.h
        self.counts.max_residual=max(self.counts.max_residual,len(x),len(y))
        ra,rb = self.rows[ai],self.rows[bi]
        result = self._pair(ai,bi)
        # Form dy, add <a,dy>.
        for e in y:
            k,d = self.versions[e].coordinate,self.versions[e].delta
            self.scratch[k] += d
            result += ra[k]*d
        # Add <dx,b> + <dx,dy>.
        for e in x:
            k,d = self.versions[e].coordinate,self.versions[e].delta
            result += d*(rb[k]+self.scratch[k])
        # Restore all scratch cells, including repeated coordinates.
        for e in y:
            self.scratch[self.versions[e].coordinate]=0
        self.counts.query_terms += len(x)+len(y)
        return result

    def distance2(self,u: int,v: int) -> int:
        return self.norm2(u)+self.norm2(v)-2*self.inner(u,v)

    def audit(self) -> None:
        """Slow independent structural invariants; excluded from timed operations."""
        assert len(self.rows)==sum(i>=0 for i in self.landmark)==len(self.landmark_versions)
        assert len(self.landmark)==len(self.versions)
        assert len(self.charged)==self.h*(len(self.rows)-1)
        assert len(self.rows)<=1+(len(self.versions)-1)//self.h
        assert len(self.pending)==len(self.rows)-self.sealed
        assert all(len(r)==self.sealed+j+1 for j,r in enumerate(self.pending))
        assert self.pending_cells==sum(map(len,self.pending))
        assert not any(self.scratch)
        for v in range(len(self.versions)):
            a,e=self._path(v)
            assert len(e)<2*self.h
            assert self.versions[v].depth-self.versions[a].depth==len(e)
        for j,v in enumerate(self.landmark_versions):
            assert tuple(self.get(v,i) for i in range(self.d))==self.rows[j]
