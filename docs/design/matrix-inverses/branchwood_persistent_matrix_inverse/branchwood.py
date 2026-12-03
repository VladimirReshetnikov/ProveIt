"""BranchWood: exact reference for a two-scale fully persistent matrix index.

Prime-field arithmetic. Uses classical matrix multiplication and Gaussian
elimination, not the catalogued fast rectangular kernels. Public versions are
integer handles; internal append-only caches are not exposed as mutable state.
"""
from __future__ import annotations
from dataclasses import dataclass, field
from typing import Optional

Matrix = list[list[int]]


def matmul(a: Matrix, b: Matrix, p: int) -> Matrix:
    # Nonempty matrices; dimensions checked by callers.
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) % p for col in bt] for row in a]


def invdet(a: Matrix, p: int) -> tuple[Matrix, int]:
    """Independent elementary Gauss-Jordan kernel with row pivoting."""
    n = len(a)
    x = [[v % p for v in row] + [int(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    det = 1
    for j in range(n):
        k = next((k for k in range(j, n) if x[k][j]), None)
        if k is None:
            raise ValueError('singular')
        if k != j:
            x[k], x[j] = x[j], x[k]
            det = -det
        q = x[j][j]
        det = det * q % p
        iq = pow(q, -1, p)
        x[j] = [v * iq % p for v in x[j]]
        for i in range(n):
            if i != j and x[i][j]:
                c = x[i][j]
                x[i] = [(u - c*v) % p for u, v in zip(x[i], x[j])]
    return [r[n:] for r in x], det % p


@dataclass(frozen=True)
class Extension:
    prev: Optional[Extension]
    i: int
    j: int
    delta: int
    lower: tuple[int, ...]  # last row of unit lower L, excluding diagonal
    upper: tuple[int, ...]  # last column of unit upper U, excluding diagonal
    pivot: int
    det: int                # determinant of the entire small H
    length: int


@dataclass(frozen=True)
class Micro:
    parent: Optional[int]  # preceding marked micro ancestor, exactly b edges
    base: int              # fixed macro version at construction time
    left: Matrix           # rank-b correction to inverse(parent)
    right: Matrix
    det: int               # determinant of the actual n x n matrix


@dataclass
class Version:
    parent: Optional[int]
    depth: int
    i: int = 0
    j: int = 0
    delta: int = 0
    micro: Optional[Micro] = None
    dense: Optional[Matrix] = None
    primary: Optional[int] = None
    cache: dict[int, Optional[Extension]] = field(default_factory=dict)


class BranchWood:
    def __init__(self, matrix: Matrix, p: int, b: int, B: int):
        self.n, self.p, self.b, self.B = len(matrix), p, b, B
        if not self.n or any(len(row) != self.n for row in matrix):
            raise ValueError('nonempty square matrix required')
        if not (1 <= b <= B <= self.n and B % b == 0):
            raise ValueError('require 1 <= b | B <= n')
        c, d = invdet(matrix, p)
        root = Version(None, 0, micro=Micro(None, 0, [], [], d), dense=c, primary=0)
        self.versions = [root]
        self.micro_marks = self.macro_marks = self.extensions = self.coefficients = 0
        self.max_descriptor_length = 0

    def _nearest(self, v: int, kind: str) -> int:
        while getattr(self.versions[v], kind) is None:
            parent = self.versions[v].parent
            assert parent is not None
            v = parent
        return v

    def _ancestor(self, v: int, distance: int) -> int:
        for _ in range(distance):
            parent = self.versions[v].parent
            assert parent is not None
            v = parent
        return v

    def _records(self, a: int, v: int) -> list[Version]:
        out = []
        while v != a:
            node = self.versions[v]
            out.append(node)
            assert node.parent is not None
            v = node.parent
        return out[::-1]

    def _micro(self, m: int) -> Micro:
        x = self.versions[m].micro
        assert x is not None
        return x

    def _dense(self, a: int) -> Matrix:
        x = self.versions[a].dense
        assert x is not None
        return x

    def _blocks(self, m: int, stop: int) -> list[Micro]:
        out = []
        while m != stop:
            node = self._micro(m)
            out.append(node)
            assert node.parent is not None
            m = node.parent
        return out[::-1]

    def _factors(self, m: int, stop: int) -> tuple[Matrix, Matrix]:
        blocks = self._blocks(m, stop)
        left = [[x for block in blocks for x in block.left[i]] for i in range(self.n)]
        right = [row for block in blocks for row in block.right]
        return left, right

    def _base_entry(self, m: int, i: int, j: int) -> int:
        micro = self._micro(m)
        total = self._dense(micro.base)[i][j]
        for block in self._blocks(m, micro.base):
            total += sum(x * row[j] for x, row in zip(block.left[i], block.right))
        return total % self.p

    def _selected(self, m: int, rows: list[int], cols: list[int]) -> tuple[Matrix, Matrix]:
        """C[:,cols], C[rows,:], using thin products, including repeated indices."""
        a = self._micro(m).base
        c = self._dense(a)
        ccols = [[row[j] for j in cols] for row in c]
        crows = [c[i][:] for i in rows]
        l, r = self._factors(m, a)
        if r:
            zcols = matmul(l, [[row[j] for j in cols] for row in r], self.p)
            zrows = matmul([l[i] for i in rows], r, self.p)
            ccols = [[(x+y) % self.p for x,y in zip(s,t)] for s,t in zip(ccols,zcols)]
            crows = [[(x+y) % self.p for x,y in zip(s,t)] for s,t in zip(crows,zrows)]
        return ccols, crows

    def _mark_micro(self, u: int, prev: int) -> None:
        assert self.versions[u].micro is None
        records = self._records(prev, u)
        assert len(records) == self.b
        cols, rows, ds = [r.i for r in records], [r.j for r in records], [r.delta for r in records]
        cu, vc = self._selected(prev, rows, cols)
        cu = [[x*d % self.p for x,d in zip(row,ds)] for row in cu]
        h = [[(int(s == t) + cu[j][t]) % self.p for t in range(self.b)]
             for s,j in enumerate(rows)]
        hi, dh = invdet(h, self.p)
        left = [[-x % self.p for x in row] for row in matmul(cu, hi, self.p)]
        base = self._nearest(u, 'dense')
        self.versions[u].micro = Micro(prev, base, left, vc, self._micro(prev).det*dh % self.p)
        self.micro_marks += 1

    def _mark_macro(self, u: int, prev: int) -> None:
        assert self.versions[u].dense is None
        assert self.versions[u].micro is not None
        l, r = self._factors(u, prev)
        assert len(r) == self.B
        prod = matmul(l, r, self.p)
        self.versions[u].dense = [[(x+y) % self.p for x,y in zip(s,t)]
                                  for s,t in zip(self._dense(prev), prod)]
        self.macro_marks += 1

    @staticmethod
    def _chain(d: Optional[Extension]) -> list[Extension]:
        a = []
        while d is not None:
            a.append(d)
            d = d.prev
        return a[::-1]

    def _append(self, m: int, prev: Optional[Extension], node: Version) -> Extension:
        chain = self._chain(prev)
        p, i, j, delta = self.p, node.i, node.j, node.delta
        col = [delta * self._base_entry(m, e.j, i) % p for e in chain]
        row = [e.delta * self._base_entry(m, j, e.i) % p for e in chain]
        # x = L^{-1} col; y = row U^{-1}
        x, y = [], []
        for a,e in enumerate(chain):
            x.append((col[a]-sum(t*v for t,v in zip(e.lower,x))) % p)
            y.append((row[a]-sum(t*v for t,v in zip(e.upper,y))) % p)
        diag = [pow(e.pivot, -1, p) for e in chain]
        upper = tuple(t*v % p for t,v in zip(x,diag))
        lower = tuple(t*v % p for t,v in zip(y,diag))
        pivot = (1 + delta*self._base_entry(m,j,i)-sum(t*v for t,v in zip(lower,x))) % p
        if not pivot:
            raise AssertionError('accepted update must have nonzero pivot')
        length = len(chain)+1
        self.extensions += 1
        self.coefficients += 2*(length-1)+2
        self.max_descriptor_length = max(self.max_descriptor_length,length)
        return Extension(prev,i,j,delta,lower,upper,pivot,(prev.det if prev else 1)*pivot % p,length)

    def _ensure(self, v: int, m: int) -> Optional[Extension]:
        pending = []
        while v != m and m not in self.versions[v].cache:
            pending.append(v)
            parent = self.versions[v].parent
            assert parent is not None
            v = parent
        d = None if v == m else self.versions[v].cache[m]
        for w in reversed(pending):
            d = self._append(m,d,self.versions[w])
            self.versions[w].cache[m] = d
            assert len(self.versions[w].cache) <= 2
        return d

    def _solve(self, chain: list[Extension], rhs: list[int]) -> list[int]:
        p = self.p
        z = []
        for i,e in enumerate(chain):
            z.append((rhs[i]-sum(t*v for t,v in zip(e.lower,z))) % p)
        z = [x*pow(e.pivot,-1,p) % p for x,e in zip(z,chain)]
        # Backward solve using stored columns (no dense factor copies).
        for j in range(len(chain)-1,-1,-1):
            for i,u in enumerate(chain[j].upper):
                z[i] = (z[i]-u*z[j]) % p
        return z

    def _check_indices(self, i: int, j: int) -> None:
        if not (0 <= i < self.n and 0 <= j < self.n):
            raise IndexError('matrix coordinate')

    def _check_version(self, v: int) -> None:
        if not 0 <= v < len(self.versions):
            raise IndexError('version handle')

    def query(self, v: int, i: int, j: int) -> int:
        self._check_version(v)
        self._check_indices(i,j)
        node = self.versions[v]
        m = node.primary
        assert m is not None
        chain = self._chain(None if v == m else node.cache[m])
        rhs = [self._base_entry(m,e.j,j) for e in chain]
        sol = self._solve(chain,rhs)
        left = [e.delta*self._base_entry(m,i,e.i) % self.p for e in chain]
        return (self._base_entry(m,i,j)-sum(x*y for x,y in zip(left,sol))) % self.p

    def determinant(self, v: int) -> int:
        self._check_version(v)
        node = self.versions[v]
        m = node.primary
        assert m is not None
        d = None if v == m else node.cache[m]
        return self._micro(m).det*(d.det if d else 1) % self.p

    def update(self, parent: int, i: int, j: int, delta: int) -> int:
        """Return a new version, or raise ValueError without changing the arena."""
        self._check_version(parent)
        self._check_indices(i,j)
        delta %= self.p
        if not (1 + delta*self.query(parent,j,i)) % self.p:
            raise ValueError('singular update')
        v = len(self.versions)
        depth = self.versions[parent].depth + 1
        self.versions.append(Version(parent,depth,i,j,delta))
        m = self._nearest(v,'micro')
        if depth-self.versions[m].depth == 2*self.b:
            self._mark_micro(self._ancestor(v,self.b),m)
        a = self._nearest(v,'dense')
        if depth-self.versions[a].depth == 2*self.B:
            self._mark_macro(self._ancestor(v,self.B),a)
        m = self._nearest(v,'micro')
        self._ensure(v,m)
        self.versions[v].primary = m
        return v

    def check_accounting(self, full: bool = False) -> None:
        u = len(self.versions)-1
        assert self.micro_marks*self.b <= u
        assert self.macro_marks*self.B <= u
        assert self.extensions <= 2*u
        assert self.max_descriptor_length < 2*self.b
        assert self.coefficients <= 8*self.b*u
        if full:
            for i,v in enumerate(self.versions):
                assert v.depth-self.versions[self._nearest(i,'micro')].depth < 2*self.b
                assert v.depth-self.versions[self._nearest(i,'dense')].depth < 2*self.B
                if v.micro is not None:
                    assert v.depth % self.b == 0
                    assert v.depth-self.versions[v.micro.base].depth < 2*self.B
                if v.dense is not None:
                    assert v.micro is not None and v.depth % self.B == 0
                assert len(v.cache) <= 2
