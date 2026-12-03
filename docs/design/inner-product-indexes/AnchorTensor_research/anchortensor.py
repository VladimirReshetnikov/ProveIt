"""Semantic reference for AnchorTensor (standard library only).

The scan and dense oracle substitutes are exact, but neither realizes AF-F14.
The theoretical padding floor is configurable here to permit small tests.
"""
from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import prod, comb


@dataclass(frozen=True, slots=True)
class Node:
    left: 'Node | None' = None
    right: 'Node | None' = None
    value: int = 0


def build(xs, lo, hi):
    if hi - lo == 1:
        return Node(value=xs[lo])
    mid = (lo + hi) // 2
    return Node(build(xs, lo, mid), build(xs, mid, hi))


def get(node, lo, hi, i):
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if i < mid:
            node, hi = node.left, mid
        else:
            node, lo = node.right, mid
    return node.value


def assign(node, lo, hi, i, x):
    if hi - lo == 1:
        return node if node.value == x else Node(value=x)
    mid = (lo + hi) // 2
    if i < mid:
        return Node(assign(node.left, lo, mid, i, x), node.right)
    return Node(node.left, assign(node.right, mid, hi, i, x))


def materialize(node):
    out = []
    def visit(x):
        if x.left is None:
            out.append(x.value)
        else:
            visit(x.left)
            visit(x.right)
    visit(node)
    return out


class ScanOracle:
    """Store weighted rows and unweighted columns as row vectors; scan on query."""
    def __init__(self, left, right):
        self.left = tuple(tuple(x) for x in left)
        self.right = tuple(tuple(x) for x in right)
        self.explicit_cells = 0

    def entry(self, i, j):
        return sum(x*y for x, y in zip(self.left[i], self.right[j]))


class DenseOracle:
    """Materialized reference, independent of query-time dot product."""
    def __init__(self, left, right):
        self.table = tuple(tuple(sum(a*b for a,b in zip(x,y)) for y in right)
                           for x in left)
        self.explicit_cells = len(left)*len(right)

    def entry(self, i, j):
        return self.table[i][j]


@dataclass(slots=True)
class Version:
    root: Node
    parent: int
    changed: int
    mark: int = -1


def anchor_rank(anchor):
    """Colexicographic rank of a nondecreasing fixed-length multiset."""
    return sum(comb(a+j-1,j) for j,a in enumerate(anchor,1))


class AnchorTensor:
    def __init__(self, initial, h=2, arity=3, padding_floor=1, oracle=ScanOracle):
        if not initial or h < 1 or arity < 3 or padding_floor < 1:
            raise ValueError('nonempty vector, positive spacing/floor, arity >= 3 required')
        self.D, self.h, self.r = len(initial), h, arity
        self.floor, self.oracle = padding_floor, oracle
        root = build(initial, 0, self.D)
        self.versions = [Version(root, -1, -1, 1)]
        # Checkpoint 0 is a virtual all-ones vector; checkpoint 1 is real root.
        self.checkpoints = [build([1]*self.D, 0, self.D), root]
        self.base = tuple(sum(x**s for x in initial) for s in range(arity+1))
        # All anchor ranks with maximum <= 1 are handled by power sums.
        self.directory = [None]*(arity-1)
        self.charges = set()  # debug audit only
        self.promotion_count = self.oracle_builds = self.explicit_cells = 0
        self.query_count = self.correction_coordinates = 0

    def point(self, v, i):
        if not (0 <= v < len(self.versions) and 0 <= i < self.D):
            raise IndexError((v,i))
        return get(self.versions[v].root, 0, self.D, i)

    def _nearest(self, v):
        path = []
        while self.versions[v].mark < 0:
            path.append(v)
            v = self.versions[v].parent
        return self.versions[v].mark, path

    def _promote(self, node):
        m = len(self.checkpoints)
        self.checkpoints.append(self.versions[node].root)
        rows = [materialize(root) for root in self.checkpoints]
        n = max(self.floor, len(rows))
        right = rows + [[0]*self.D for _ in range(n-len(rows))]
        assert len(self.directory) == comb(m+self.r-3,self.r-2)
        self.directory.extend([None]*comb(m+self.r-3,self.r-3))
        for older in combinations_with_replacement(range(m+1), self.r-3):
            anchor = older + (m,)
            weight = [prod(rows[a][p] for a in anchor) for p in range(self.D)]
            left = [[x*w for x,w in zip(row, weight)] for row in right]
            idx = self.oracle(left, right)
            key = anchor_rank(anchor)
            assert self.directory[key] is None
            self.directory[key] = idx
            self.oracle_builds += 1
            self.explicit_cells += idx.explicit_cells
        self.versions[node].mark = m
        self.promotion_count += 1

    def set(self, parent, i, value):
        if not (0 <= parent < len(self.versions) and 0 <= i < self.D):
            raise IndexError((parent,i))
        root = assign(self.versions[parent].root, 0, self.D, i, value)
        v = len(self.versions)
        self.versions.append(Version(root, parent, i))
        _, path = self._nearest(v)
        if len(path) > 2*self.h:
            assert len(path) == 2*self.h+1
            charged = path[:self.h+1]
            assert not self.charges.intersection(charged)
            self.charges.update(charged)
            self._promote(charged[-1])
        return v

    def _checkpoint_query(self, marks):
        ids = sorted(marks)
        if ids[-1] <= 1:
            return self.base[sum(x == 1 for x in ids)]
        return self.directory[anchor_rank(ids[2:])].entry(ids[0], ids[1])

    def moment(self, *versions):
        """Sum of products at common coordinates, 0 <= number of args <= r."""
        if len(versions) > self.r or any(not 0 <= v < len(self.versions) for v in versions):
            raise ValueError('invalid query')
        paths = [self._nearest(v) for v in versions]
        marks = [m for m,_ in paths]
        coords = sorted({self.versions[w].changed for _,path in paths for w in path})
        ans = self._checkpoint_query(marks + [0]*(self.r-len(marks)))
        for p in coords:
            ans += prod(self.point(v,p) for v in versions) - prod(
                get(self.checkpoints[m],0,self.D,p) for m in marks)
        self.query_count += 1
        self.correction_coordinates += len(coords)
        return ans

    def contingency(self, versions, pattern):
        """For Boolean vectors only: count coordinates with given 0/1 pattern."""
        if len(versions) != len(pattern) or len(versions)>self.r or any(b not in (0,1) for b in pattern):
            raise ValueError('invalid pattern')
        yes = [v for v,b in zip(versions,pattern) if b]
        no = [v for v,b in zip(versions,pattern) if not b]
        total = 0
        for mask in range(1<<len(no)):
            subset = [v for i,v in enumerate(no) if mask>>i&1]
            total += (-1)**len(subset)*self.moment(*(yes+subset))
        return total
