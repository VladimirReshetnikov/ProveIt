"""Exact reference for the compact, fully persistent inverse index.

Arithmetic is modulo a prime. Checkpoint jobs use resumable *classical*
Woodbury multiplication, not the catalogued fast rectangular kernel.
The public version handles are immutable IDs. The arena's checkpoint cache
is monotone and is deliberately shared across all branches.
"""
from dataclasses import dataclass
from typing import Optional


def dense_inverse(a, p):
    """Independent pivoting Gauss--Jordan oracle, returns (inverse, determinant)."""
    n = len(a)
    m = [[x % p for x in row] + [int(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    det = 1
    for i in range(n):
        j = next((j for j in range(i, n) if m[j][i]), None)
        if j is None:
            raise ValueError('singular')
        if j != i:
            m[i], m[j] = m[j], m[i]
            det = -det
        d = m[i][i]
        det = det * d % p
        d = pow(d, -1, p)
        m[i] = [x * d % p for x in m[i]]
        for j in range(n):
            if j != i:
                f = m[j][i]
                m[j] = [(x - f*y) % p for x, y in zip(m[j], m[i])]
    return tuple(tuple(row[n:]) for row in m), det % p


@dataclass(frozen=True)
class Version:
    parent: int
    depth: int
    base: int
    i: int
    j: int
    delta: int
    lower: tuple
    upper: tuple
    pivot: int
    det: int


@dataclass
class Job:
    generator: object
    ticks: int = 0
    result: Optional[tuple] = None
    steps: int = 0


class BranchInverse:
    def __init__(self, a, p=101, block=2):
        self.n = len(a)
        assert self.n >= 1 and all(len(row) == self.n for row in a)
        assert 1 <= block <= self.n
        self.p, self.B = p, block
        inverse, det = dense_inverse(a, p)
        self.versions = [Version(-1, 0, 0, -1, -1, 0, (), (), 1, det)]
        self.ready = {0: inverse}
        self.pending = {}
        self.charged = set()  # debug-only; not needed in the data structure
        self.created = 0
        self.max_ticks_per_update = 0
        self.max_steps_per_update = 0
        self.max_residual = 0
        self.rebases = 0
        self.rejects = 0
        # One yield per row/column/entry of materialization; each yield does
        # O(B) or O(B^2) classical work. This is a conservative yield budget.
        self.quantum = (self.n*self.n + self.n + 3*self.B + 2 + self.B-1)//self.B + 1

    def path(self, base, v):
        out = []
        while v != base:
            assert v >= 0
            out.append(v)
            v = self.versions[v].parent
        return out[::-1]

    def marks(self, v):
        """Deepest mark and deepest ready ancestor, by bounded parent walk."""
        d = None
        while True:
            if v in self.ready:
                return (v if d is None else d), v
            if d is None and v in self.pending:
                d = v
            v = self.versions[v].parent

    def factors(self, a, path):
        """Read trailing rows/columns of immutable per-version factor records."""
        t = len(path)
        l, u = [[0]*t for _ in path], [[0]*t for _ in path]
        d = []
        for k, v in enumerate(path):
            r = self.versions[v]
            offset = self.versions[a].depth - self.versions[r.base].depth
            assert offset >= 0 and offset+k == len(r.lower) == len(r.upper)
            l[k][k] = u[k][k] = 1
            for h in range(k):
                l[k][h] = r.lower[offset+h]
                u[h][k] = r.upper[offset+h]
            d.append(r.pivot)
        return l, d, u

    def solve(self, factors, b):
        """Solve L D U x = b."""
        l, d, u = factors
        p, t = self.p, len(d)
        y = []
        for i in range(t):
            y.append((b[i]-sum(l[i][j]*y[j] for j in range(i))) % p)
        z = [y[i]*pow(d[i], -1, p) % p for i in range(t)]
        x = [0]*t
        for i in range(t-1, -1, -1):
            x[i] = (z[i]-sum(u[i][j]*x[j] for j in range(i+1,t))) % p
        return x

    def entry(self, v, i, j):
        if v in self.ready:
            return self.ready[v][i][j]
        a = self.versions[v].base
        path = self.path(a, v)
        c = self.ready[a]
        b = [c[self.versions[h].j][j] for h in path]
        x = self.solve(self.factors(a,path), b)
        return (c[i][j]-sum(c[i][self.versions[h].i]*self.versions[h].delta*x[k]
                              for k,h in enumerate(path))) % self.p

    def determinant(self, v):
        return self.versions[v].det

    def _materialize(self, w):
        """Generator snapshot: all algebraic input is immutable, even if new
        marks appear while the job is suspended. One yield per output cell
        (and each triangular solve); no full inverse is built on job creation.
        """
        p, n = self.p, self.n
        a = self.versions[w].base
        c = self.ready[a]
        path = self.path(a, w)
        fac = self.factors(a, path)
        yield None
        cols = []
        for j in range(n):
            cols.append(self.solve(fac, [c[self.versions[h].j][j] for h in path]))
            yield None
        out = []
        for i in range(n):
            row = []
            alpha = [c[i][self.versions[h].i]*self.versions[h].delta % p for h in path]
            for j in range(n):
                row.append((c[i][j]-sum(x*y for x,y in zip(alpha,cols[j]))) % p)
                yield None
            out.append(tuple(row))
        return tuple(out)

    def _tick(self, w):
        job = self.pending[w]
        job.ticks += 1
        count = 0
        if job.result is None:
            for _ in range(self.quantum):
                try:
                    next(job.generator)
                    count += 1
                except StopIteration as exc:
                    job.result = exc.value
                    break
        job.steps += count
        self.max_steps_per_update = max(self.max_steps_per_update, count)
        self.max_ticks_per_update = max(self.max_ticks_per_update, 1)
        if job.ticks == self.B:
            assert job.result is not None, 'checkpoint missed deadline'
            self.ready[w] = job.result
            del self.pending[w]

    def _schedule(self, v, mark):
        if mark in self.pending:
            self._tick(mark)
        if mark in self.ready and self.versions[v].depth-self.versions[mark].depth >= 2*self.B:
            path = self.path(mark, v)
            assert len(path) == 2*self.B
            w = path[self.B-1]
            assert w not in self.pending and w not in self.ready
            charge = set(path[self.B:])
            assert len(charge) == self.B and not charge & self.charged
            self.charged.update(charge)
            self.created += 1
            self.pending[w] = Job(self._materialize(w))

    def add(self, v, i, j, delta):
        p = self.p
        delta %= p
        mark,a = self.marks(v)
        path = self.path(a, v)
        assert len(path) < 3*self.B
        l,d,u = self.factors(a,path)
        c = self.ready[a]
        t = len(path)
        b = [delta*c[self.versions[h].j][i] % p for h in path]
        row = [self.versions[h].delta*c[j][self.versions[h].i] % p for h in path]
        y,z = [], []
        for k in range(t):
            y.append((b[k]-sum(l[k][h]*y[h] for h in range(k))) % p)
            z.append((row[k]-sum(z[h]*u[h][k] for h in range(k))) % p)
        upper = [y[k]*pow(d[k],-1,p) % p for k in range(t)]
        lower = [z[k]*pow(d[k],-1,p) % p for k in range(t)]
        s = (1+delta*c[j][i]-sum(z[k]*upper[k] for k in range(t))) % p
        if not s:
            self.rejects += 1
            raise ValueError('singular')
        if a != self.versions[v].base:
            self.rebases += 1
        new = len(self.versions)
        r = Version(v,self.versions[v].depth+1,a,i,j,delta,tuple(lower),tuple(upper),s,
                    self.versions[v].det*s % p)
        self.versions.append(r)
        self.max_residual = max(self.max_residual, r.depth-self.versions[a].depth)
        self._schedule(new,mark)
        return new

    def audit(self):
        """Expensive instrumentation, not part of the public operations."""
        B = self.B
        assert self.created == len(self.ready)-1+len(self.pending)
        assert B*self.created == len(self.charged) <= len(self.versions)-1
        for i,r in enumerate(self.versions):
            mark,a = self.marks(i)
            md = r.depth-self.versions[mark].depth
            if mark in self.pending:
                assert md <= B+self.pending[mark].ticks < 2*B
            else:
                assert md < 2*B
            assert r.depth-self.versions[a].depth < 3*B
            assert r.depth-self.versions[r.base].depth <= 3*B
            assert len(r.lower) == len(r.upper) <= 3*B
        return True
