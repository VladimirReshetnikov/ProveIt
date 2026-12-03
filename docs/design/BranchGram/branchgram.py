"""BranchGram executable semantic reference (Python 3.10+).

Theoretical implementation: replace DenseSlab by AF-F14. The deterministic
AVL Euler index, persistent point tree, midpoint promotion, pending rows,
batching and correction equations are implemented here. No experimental speed claims.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Optional, Iterable
from euler import EulerMarks


@dataclass(frozen=True, slots=True)
class Node:
    left: Optional[Node] = None
    right: Optional[Node] = None
    value: int = 0


def get(t: Node | None, lo: int, hi: int, i: int) -> int:
    while t is not None and hi-lo > 1:
        m = (lo+hi)//2
        if i < m:
            t, hi = t.left, m
        else:
            t, lo = t.right, m
    return 0 if t is None else t.value


def put(t: Node | None, lo: int, hi: int, i: int, val: int) -> Node | None:
    if hi-lo == 1:
        return None if val == 0 else Node(value=val)
    m = (lo+hi)//2
    left, right = (None, None) if t is None else (t.left, t.right)
    if i < m:
        left = put(left, lo, m, i, val)
    else:
        right = put(right, m, hi, i, val)
    return None if left is None and right is None else Node(left, right)


def materialize(t: Node | None, d: int) -> list[int]:
    out = [0]*d
    def visit(n: Node | None, lo: int, hi: int) -> None:
        if n is None:
            return
        if hi-lo == 1:
            out[lo] = n.value
            return
        m = (lo+hi)//2
        visit(n.left, lo, m)
        visit(n.right, m, hi)
    visit(t, 0, d)
    return out


def dot(x: list[int], y: list[int]) -> int:
    return sum(a*b for a,b in zip(x,y))


@dataclass(frozen=True, slots=True)
class Version:
    root: Node | None
    parent: int
    depth: int
    coord: int
    delta: int
    norm: int


@dataclass(frozen=True, slots=True)
class Anchor:
    version: int
    parent_anchor: int
    delta_path: tuple[tuple[int,int], ...]


class DenseSlab:
    """Exact mock of the static thin-product interface, NOT its fast oracle."""
    def __init__(self, left: list[list[int]], right: list[list[int]]):
        self.values = tuple(tuple(dot(x,y) for y in right) for x in left)
    def query(self, i: int, j: int) -> int:
        return self.values[i][j]


class BranchGram:
    def __init__(self, d: int, k: int, block: int = 8, slab_factory=DenseSlab):
        if d < 1 or k < 1 or block < 1:
            raise ValueError('positive d, k and block required')
        self.d, self.k, self.block = d,k,block
        self.versions = [Version(None,-1,0,-1,0,0)]
        self.anchors = [Anchor(0,-1,())]  # 0 is the implicit zero anchor
        self.marked = {0:0}
        self.euler = EulerMarks()
        self.pending_rows: dict[int,tuple[int,...]] = {}
        self.slabs = {}
        self.sealed = 0  # number of nonzero anchor IDs sealed
        self.slab_factory = slab_factory
        self.charged: set[int] = set()  # debug-only, not needed by algorithm
        self.stats = dict(promotions=0, pending_entries=0, slabs=0, seals=0,
                          correction_edges=0, anchor_queries=0, batch_calls=0)

    def nearest(self, v: int) -> int:
        return self.marked[self.euler.nearest(v)]

    def _path(self, v: int, ancestor: int) -> tuple[tuple[int,int],...]:
        out = []
        while v != ancestor:
            node = self.versions[v]
            assert node.parent >= 0
            out.append((node.coord,node.delta))
            v = node.parent
        return tuple(out)

    def coordinate(self, v: int, i: int) -> int:
        if not 0 <= v < len(self.versions) or not 0 <= i < self.d:
            raise IndexError((v,i))
        return get(self.versions[v].root,0,self.d,i)

    def vector(self, v: int) -> list[int]:
        return materialize(self.versions[v].root,self.d)

    def _append(self, parent: int, i: int, value: int) -> int:
        old = self.coordinate(parent,i)
        p = self.versions[parent]
        v = len(self.versions)
        t = p.root if value == old else put(p.root,0,self.d,i,value)
        self.versions.append(Version(t,parent,p.depth+1,i,value-old,
                                     p.norm+value*value-old*old))
        euler_id = self.euler.add_leaf(parent)
        assert euler_id == v
        a = self.nearest(v)
        av = self.anchors[a].version
        gap = self.versions[v].depth-self.versions[av].depth
        assert gap <= 2*self.k+1
        if gap == 2*self.k+1:
            witness = v
            m = v
            charge = {v}
            for _ in range(self.k):
                m = self.versions[m].parent
                charge.add(m)
            assert len(charge) == self.k+1 and not charge & self.charged
            self.charged.update(charge)
            assert m not in self.marked
            aid = len(self.anchors)
            path = self._path(m,av)
            assert len(path) == self.k+1
            self.anchors.append(Anchor(m,a,path))
            self.marked[m] = aid
            self.euler.mark(m)
            self.stats['promotions'] += 1
            # This may run during a batch; no queries are exposed then.
            if aid-self.sealed == self.block:
                self._seal()
            assert self.nearest(witness) == aid
        return v

    def _seal(self) -> None:
        b = self.block
        new = self.sealed//b
        assert len(self.anchors)-1 == self.sealed+b
        def vectors(slab: int):
            first = slab*b+1
            return [self.vector(self.anchors[i].version) for i in range(first,first+b)]
        right = vectors(new)
        for old in range(new+1):
            left = right if old == new else vectors(old)
            self.slabs[old,new] = self.slab_factory(left,right)
            self.stats['slabs'] += 1
        self.sealed += b
        self.pending_rows.clear()
        self.stats['seals'] += 1

    def _gram(self, a: int, b: int) -> int:
        self.stats['anchor_queries'] += 1
        if a == 0 or b == 0:
            return 0
        if a > b:
            a,b = b,a
        if b > self.sealed:
            return self.pending_rows[b][a-1]
        sa, ia = divmod(a-1,self.block)
        sb, ib = divmod(b-1,self.block)
        return self.slabs[sa,sb].query(ia,ib)

    def _finish_pending(self) -> None:
        for aid in range(self.sealed+1,len(self.anchors)):
            if aid in self.pending_rows:
                continue
            anchor = self.anchors[aid]
            row=[]
            for j in range(1,aid):
                vj = self.anchors[j].version
                g = self._gram(anchor.parent_anchor,j)
                g += sum(delta*self.coordinate(vj,i) for i,delta in anchor.delta_path)
                row.append(g)
            row.append(self.versions[anchor.version].norm)
            self.pending_rows[aid] = tuple(row)
            self.stats['pending_entries'] += len(row)

    def fork(self,parent: int,i: int,value: int) -> int:
        return self.batch([(parent,i,value)])[0]

    def batch(self, updates: Iterable[tuple[int,int,int]]) -> list[int]:
        # Validate identifiers/coordinates before mutation. No rollback on resource failure.
        updates = list(updates)
        for offset,(parent,i,value) in enumerate(updates):
            if not 0 <= parent < len(self.versions)+offset or not 0 <= i < self.d:
                raise IndexError((parent,i))
            if not isinstance(value,int):
                raise TypeError(value)
        self.stats['batch_calls'] += 1
        out = [self._append(parent,i,value) for parent,i,value in updates]
        self._finish_pending()
        return out

    def inner(self,u: int,v: int) -> int:
        if not 0 <= u < len(self.versions) or not 0 <= v < len(self.versions):
            raise IndexError((u,v))
        a,b = self.nearest(u), self.nearest(v)
        av,bv = self.anchors[a].version,self.anchors[b].version
        du,dv = self._path(u,av),self._path(v,bv)
        assert len(du) <= 2*self.k and len(dv) <= 2*self.k
        self.stats['correction_edges'] += len(du)+len(dv)
        return (self._gram(a,b)
                +sum(delta*self.coordinate(v,i) for i,delta in du)
                +sum(delta*self.coordinate(av,i) for i,delta in dv))

    def squared_distance(self,u: int,v: int) -> int:
        g = self.inner(u,v)
        return self.versions[u].norm+self.versions[v].norm-2*g

    def validate(self, exhaustive=False) -> None:
        assert len(self.charged) == (len(self.anchors)-1)*(self.k+1)
        assert self.sealed % self.block == 0
        assert self.sealed <= len(self.anchors)-1 < self.sealed+self.block
        assert set(self.pending_rows) == set(range(self.sealed+1,len(self.anchors)))
        self.euler.validate()
        for v,ver in enumerate(self.versions):
            # Independent slow nearest-mark oracle.
            p = v
            while p not in self.marked:
                p = self.versions[p].parent
            assert self.nearest(v)==self.marked[p]
            av = self.anchors[self.nearest(v)].version
            assert ver.depth-self.versions[av].depth <= 2*self.k
        for a,anchor in enumerate(self.anchors):
            if exhaustive:
                for b in range(a+1):
                    assert self._gram(a,b) == dot(self.vector(anchor.version),self.vector(self.anchors[b].version))


if __name__=='__main__':
    g=BranchGram(8,2,3)
    a=g.fork(0,1,3)
    b=g.fork(a,2,-2)
    c=g.fork(a,3,7)
    print(g.inner(b,c),g.squared_distance(b,c))  # 9, 53
