"""Midpoint inverse index: exact reference over a prime field, not fast MM.
Only anchor metadata is mutable; version records are immutable. IDs are integers.
"""
from dataclasses import dataclass
from typing import Optional

Matrix = tuple[tuple[int, ...], ...]
Edit = tuple[int, int, int]


def gauss(a: Matrix, p: int) -> tuple[Matrix, int]:
    """Independent pivoted inversion and determinant; empty matrix allowed."""
    n = len(a)
    z = [[x % p for x in row] + [int(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    det = 1
    for j in range(n):
        k = next((i for i in range(j, n) if z[i][j]), None)
        if k is None:
            raise ValueError('singular')
        if k != j:
            z[j], z[k] = z[k], z[j]
            det = -det
        d = z[j][j]
        det = det * d % p
        z[j] = [x * pow(d, -1, p) % p for x in z[j]]
        for i in range(n):
            if i != j:
                t = z[i][j]
                z[i] = [(x - t*y) % p for x, y in zip(z[i], z[j])]
    return tuple(tuple(row[n:]) for row in z), det % p


def mv(a, x, p):
    return tuple(sum(y*z for y, z in zip(row, x)) % p for row in a)


def vm(x, a, p):
    return tuple(sum(x[i]*a[i][j] for i in range(len(x))) % p
                 for j in range(len(a)))


@dataclass(frozen=True)
class Version:
    parent: Optional[int]
    depth: int
    edit: Optional[Edit]
    base: int
    tail: tuple[Edit, ...]
    k: Matrix
    det: int


@dataclass(frozen=True)
class Fine:
    coarse: int
    edits: tuple[Edit, ...]
    r: Matrix  # H^-1 V^T C, rectangular


class MidpointInverse:
    def __init__(self, a: Matrix, p: int, coarse_radius: int, fine_radius: int):
        assert a and all(len(row) == len(a) for row in a)
        assert 1 <= fine_radius <= coarse_radius
        self.p, self.n = p, len(a)
        self.B, self.b = coarse_radius, fine_radius
        c, det = gauss(a, p)
        self.versions = [Version(None, 0, None, 0, (), (), det)]
        self.coarse = {0: c}
        self.fine = {0: Fine(0, (), ())}
        self.charges = {'coarse': set(), 'fine': set()}
        self.rebases = 0
        self.rejected = 0
        self.noops = 0
        self.max_tail = 0

    def _nearest(self, v: int, marks: dict):
        """Return nearest mark and forward path of version IDs (exclusive)."""
        path = []
        while v not in marks:
            path.append(v)
            v = self.versions[v].parent
        return v, tuple(reversed(path))

    def _edits(self, path):
        return tuple(self.versions[v].edit for v in path)

    def _factor(self, v: int) -> Fine:
        a, path = self._nearest(v, self.coarse)
        edits = self._edits(path)
        c, p, n = self.coarse[a], self.p, self.n
        if not edits:
            return Fine(a, (), ())
        h = tuple(tuple((int(s == t) + ds*c[js][it]) % p
                        for t, (it, jt, dt) in enumerate(edits))
                  for s, (i_s, js, ds) in enumerate(edits))
        hi, _ = gauss(h, p)
        r = tuple(tuple(sum(hi[s][t]*dt*c[jt][q]
                            for t, (it, jt, dt) in enumerate(edits)) % p
                        for q in range(n)) for s in range(len(edits)))
        return Fine(a, edits, r)

    def _factor_entry(self, f: Fine, i: int, j: int) -> int:
        c = self.coarse[f.coarse]
        return (c[i][j] - sum(c[i][e[0]]*r[j]
                               for e, r in zip(f.edits, f.r))) % self.p

    def _base_entry(self, base: int, i: int, j: int) -> int:
        return self._factor_entry(self.fine[base], i, j)

    def inverse_entry(self, v: int, i: int, j: int) -> int:
        z = self.versions[v]
        g = self._base_entry
        l = tuple(g(z.base, i, e[0]) for e in z.tail)
        r = tuple(e[2]*g(z.base, e[1], j) % self.p for e in z.tail)
        return (g(z.base, i, j) - sum(x*y for x, y in zip(l, mv(z.k, r, self.p)))) % self.p

    def determinant(self, v: int) -> int:
        return self.versions[v].det

    def _mark(self, v: int, level: str):
        marks, radius = (self.coarse, self.B) if level == 'coarse' else (self.fine, self.b)
        a, path = self._nearest(v, marks)
        assert len(path) <= 2*radius
        if len(path) < 2*radius:
            return
        mid = path[radius-1]
        witness = set(path[radius:])
        assert not (witness & self.charges[level]), 'overlapping charge'
        self.charges[level].update(witness)
        factor = self._factor(mid)
        if level == 'coarse':
            marks[mid] = tuple(tuple(self._factor_entry(factor, i, j)
                                     for j in range(self.n)) for i in range(self.n))
        else:
            marks[mid] = factor

    def add(self, v: int, i: int, j: int, delta: int) -> Optional[int]:
        """Return new version, parent on zero edit, or None if singular."""
        assert 0 <= i < self.n and 0 <= j < self.n
        p = self.p
        delta %= p
        if not delta:
            self.noops += 1
            return v
        z = self.versions[v]
        a, path = self._nearest(v, self.fine)
        cut = self.versions[a].depth - self.versions[z.base].depth
        assert 0 <= cut <= len(z.tail)
        tail = z.tail[cut:]
        assert tail == self._edits(path)
        k = tuple(row[cut:] for row in z.k[cut:])
        g = self._base_entry
        col = tuple(dt*g(a, jt, i) % p for it, jt, dt in tail)
        row = tuple(delta*g(a, j, it) % p for it, jt, dt in tail)
        x, y = mv(k, col, p), vm(row, k, p)
        s = (1 + delta*g(a, j, i) - sum(u*w for u,w in zip(row, x))) % p
        if not s:
            self.rejected += 1
            return None
        si = pow(s, -1, p)
        kk = tuple(tuple((k[r][c] + x[r]*y[c]*si) % p for c in range(len(k)))
                   + ((-x[r]*si) % p,) for r in range(len(k)))
        kk += (tuple(-t*si % p for t in y) + (si,),)
        tail += ((i, j, delta),)
        self.rebases += int(cut > 0)
        self.max_tail = max(self.max_tail, len(tail))
        assert len(tail) <= 2*self.b
        w = len(self.versions)
        self.versions.append(Version(v, z.depth+1, (i,j,delta), a, tail, kk, z.det*s % p))
        self._mark(w, 'coarse')
        self._mark(w, 'fine')
        return w
