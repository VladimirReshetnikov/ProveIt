"""ForkFlow: exact finite-field reference implementation.

Classical resumable checkpoint kernel, not the assumed fast MM kernel.
One manager, sequential calls. Versions are integer handles. Edits are additive.
The optional point-map supports assignment without scanning version ancestry.
"""
from dataclasses import dataclass
from typing import Optional


@dataclass(frozen=True, slots=True)
class Node:
    left: Optional['Node'] = None
    right: Optional['Node'] = None
    value: int = 0


def get(root, i, lo, hi):
    if root is None:
        return 0
    if hi - lo == 1:
        return root.value
    mid = (lo + hi) // 2
    return get(root.left, i, lo, mid) if i < mid else get(root.right, i, mid, hi)


def put(root, i, x, lo, hi):
    if hi - lo == 1:
        return Node(value=x) if x else None
    mid = (lo + hi) // 2
    l, r = (root.left, root.right) if root else (None, None)
    if i < mid:
        l = put(l, i, x, lo, mid)
    else:
        r = put(r, i, x, mid, hi)
    return Node(l, r) if l or r else None


def closure(a, p):
    """Independent dense DAG DP, with empty paths included."""
    n = len(a)
    c = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(n - 1, -1, -1):
        for k in range(i + 1, n):
            for j in range(k, n):
                c[i][j] = (c[i][j] + a[i][k] * c[k][j]) % p
    return c


def ordered(edits, p):
    # Equal tails can be in any order. Zero edits are legal.
    return sorted(((a, b, d % p) for a, b, d in edits), key=lambda e: e[0])


def row_factors(c, e, s, p):
    """x = G[s,:] (I-T)^(-1), on-the-fly unit triangular solve."""
    x = []
    for j, (a, _, d) in enumerate(e):
        z = c[s][a]
        for i in range(j):
            z += x[i] * c[e[i][1]][a]
        x.append(z * d % p)
    return x


def col_factors(c, e, t, p):
    """y = (I-T)^(-1) H[:,t]."""
    y = [0] * len(e)
    for i in range(len(e) - 1, -1, -1):
        b = e[i][1]
        y[i] = (c[b][t] + sum(c[b][e[j][0]] * e[j][2] * y[j]
                              for j in range(i + 1, len(e)))) % p
    return y


def row_entry(c, e, x, s, t, p):
    return (c[s][t] + sum(x[i] * c[b][t] for i, (_, b, _) in enumerate(e))) % p


def col_entry(c, e, y, s, t, p):
    return (c[s][t] + sum(c[s][a] * d * y[i] for i, (a, _, d) in enumerate(e))) % p


def rebuild(c, edits, p):
    """Generator: materializes the new closure by the compact formula.

    Each yield charges one reference work unit (loop body, setup or row).
    Python allocation/sorting overhead is not a measured RAM bound. The
    algorithmic proof uses a resumable quadratic-space bilinear kernel.
    """
    e = ordered(edits, p)
    n, b = len(c), len(e)
    y = []
    for _ in range(b):
        y.append([0] * n)
        yield
    # Y=(I-T)^(-1)H, columns solved simultaneously, classical arithmetic.
    for i in range(b - 1, -1, -1):
        head = e[i][1]
        for j in range(n):
            z = c[head][j]
            for k in range(i + 1, b):
                z += c[head][e[k][0]] * e[k][2] * y[k][j]
                yield
            y[i][j] = z % p
            yield
    result = []
    for i in range(n):
        r = []
        for j in range(n):
            z = c[i][j]
            for k, (a, _, d) in enumerate(e):
                z += c[i][a] * d * y[k][j]
                yield
            r.append(z % p)
            yield
        result.append(tuple(r))
        yield
    return tuple(result)


@dataclass(slots=True)
class Version:
    parent: int
    depth: int
    edit: Optional[tuple]
    weights: Optional[Node]
    mark: Optional['Mark'] = None  # metadata only; represented graph never changes


@dataclass(slots=True)
class Mark:
    dense: Optional[tuple] = None
    job: object = None
    quanta: int = 0
    done: Optional[tuple] = None
    base: Optional[int] = None

    @property
    def ready(self):
        return self.dense is not None


@dataclass(frozen=True, slots=True)
class Scenario:
    prime: int
    base: int
    order: tuple
    prefix: tuple
    suffix: tuple
    cross: tuple

    def evaluate(self, deltas):
        if len(deltas) != len(self.order):
            raise ValueError('wrong delta count')
        d = [deltas[j] % self.prime for j in self.order]
        x = []
        for j in range(len(d)):
            x.append(d[j]*(self.prefix[j]+sum(x[i]*self.cross[i][j]
                                               for i in range(j))) % self.prime)
        return (self.base+sum(a*b for a,b in zip(x,self.suffix))) % self.prime


class ForkFlow:
    def __init__(self, a, batch, prime=1009):
        self.n = n = len(a)
        if not (n >= 1 and 1 <= batch <= n and all(len(row) == n for row in a)):
            raise ValueError('bad dimensions')
        if any(a[i][j] % prime for i in range(n) for j in range(i + 1)):
            raise ValueError('not strictly upper triangular')
        self.p, self.b = prime, batch
        self.quantum = 8 * n * n  # enough for classical rebuild, b<=n
        root = None
        for i in range(n):
            for j in range(i + 1, n):
                if a[i][j] % prime:
                    root = put(root, i * n + j, a[i][j] % prime, 0, n*n)
        self.v = [Version(-1, 0, None, root, Mark(dense=tuple(map(tuple, closure(a, prime)))))]
        self.charged = set()  # audit only, not required by algorithm
        self.jobs = self.finished = self.max_walk = self.max_quantum = 0

    def _validate_edge(self, i, j):
        if not 0 <= i < j < self.n:
            raise ValueError('edits must preserve fixed topological order')

    def weight(self, v, i, j):
        self._validate_edge(i, j)
        return get(self.v[v].weights, i*self.n+j, 0, self.n*self.n)

    def _nearest(self, v, ready):
        start = v
        while self.v[v].mark is None or (ready and not self.v[v].mark.ready):
            v = self.v[v].parent
        self.max_walk = max(self.max_walk, self.v[start].depth - self.v[v].depth)
        return v

    def _path(self, a, v):
        path = []
        while v != a:
            path.append(self.v[v].edit)
            v = self.v[v].parent
            assert v >= 0
        return path[::-1]

    def _advance(self, mark):
        mark.quanta += 1
        units = 0
        if mark.job is not None:
            try:
                for _ in range(self.quantum):
                    next(mark.job)
                    units += 1
            except StopIteration as end:
                mark.done = end.value
                mark.job = None
        self.max_quantum = max(self.max_quantum, units)
        if mark.quanta == self.b:
            assert mark.done is not None, 'job missed deadline'
            mark.dense, mark.done = mark.done, None
            self.finished += 1

    def add(self, v, i, j, delta):
        self._validate_edge(i, j)
        delta %= self.p
        par = self.v[v]
        a = self._nearest(v, False)
        w = len(self.v)
        root = put(par.weights, i*self.n+j, (self.weight(v, i, j)+delta) % self.p,
                   0, self.n*self.n)
        self.v.append(Version(v, par.depth+1, (i, j, delta), root))
        m = self.v[a].mark
        if not m.ready:
            self._advance(m)
        if m.ready and self.v[w].depth - self.v[a].depth == 2*self.b:
            mid, suffix = w, []
            for _ in range(self.b):
                suffix.append(mid)
                mid = self.v[mid].parent
            assert self.v[mid].mark is None
            assert not self.charged.intersection(suffix)
            self.charged.update(suffix)
            edits = self._path(a, mid)
            assert len(edits) == self.b
            self.v[mid].mark = Mark(job=rebuild(m.dense, edits, self.p), base=a)
            self.jobs += 1
        return w

    def assign(self, v, i, j, value):
        return self.add(v, i, j, value - self.weight(v, i, j))

    def _prepare(self, v, temporary):
        temporary = tuple(temporary)
        for i, j, _ in temporary:
            self._validate_edge(i, j)
        a = self._nearest(v, True)
        return self.v[a].mark.dense, ordered(self._path(a, v) + list(temporary), self.p)

    def transfer(self, v, s, t, temporary=()):
        c, e = self._prepare(v, temporary)
        x = row_factors(c, e, s, self.p)
        return row_entry(c, e, x, s, t, self.p)

    def block(self, v, rows, cols, temporary=()):
        c, e = self._prepare(v, temporary)
        cols = tuple(cols)
        return [[row_entry(c, e, x, s, t, self.p) for t in cols]
                for s, x in ((s, row_factors(c, e, s, self.p)) for s in rows)]

    def sensitivity(self, v, s, t, candidates, temporary=()):
        """Return transfer and all independent derivatives at the scenario."""
        candidates = tuple(candidates)
        for i, j in candidates:
            self._validate_edge(i, j)
        c, e = self._prepare(v, temporary)
        x, y = row_factors(c, e, s, self.p), col_factors(c, e, t, self.p)
        # Prototype dictionaries; theorem uses deterministic sorting/dedup or
        # a direct-address array when all n endpoints are requested.
        left = {i: row_entry(c, e, x, s, i, self.p) for i in set(i for i, _ in candidates)}
        right = {j: col_entry(c, e, y, j, t, self.p) for j in set(j for _, j in candidates)}
        return row_entry(c, e, x, s, t, self.p), [left[i]*right[j] % self.p for i, j in candidates]

    def compile_scenario(self, v, s, t, candidates):
        candidates = tuple(candidates)
        for a,b in candidates:
            self._validate_edge(a,b)
        order = tuple(sorted(range(len(candidates)), key=lambda j: candidates[j][0]))
        e = [candidates[j] for j in order]
        # One Cartesian block; duplicates remain valid.
        m = self.block(v, [s]+[b for a,b in e], [t]+[a for a,b in e])
        return Scenario(self.p, m[0][0], order, tuple(m[0][1:]),
                        tuple(r[0] for r in m[1:]), tuple(tuple(r[1:]) for r in m[1:]))

    def hessian(self, v, s, t, candidates, temporary=()):
        """Mixed edge derivatives; classical block reads in this prototype."""
        candidates = tuple(candidates)
        temporary = tuple(temporary)
        c, e = self._prepare(v, temporary)
        x, y = row_factors(c, e, s, self.p), col_factors(c, e, t, self.p)
        tails = tuple(sorted(set(i for i, _ in candidates)))
        heads = tuple(sorted(set(j for _, j in candidates)))
        left = {i: row_entry(c, e, x, s, i, self.p) for i in tails}
        right = {j: col_entry(c, e, y, j, t, self.p) for j in heads}
        rows = self.block(v, heads, tails, temporary)
        between = {(i,j): rows[a][b] for a,i in enumerate(heads) for b,j in enumerate(tails)}
        return [[(left[a]*between[b,c]*right[d] + left[c]*between[d,a]*right[b]) % self.p
                 for c,d in candidates] for a,b in candidates]

    def audit(self):
        for i, ver in enumerate(self.v):
            a = self._nearest(i, False)
            m = self.v[a].mark
            d = ver.depth - self.v[a].depth
            if m.ready:
                assert d < 2*self.b
            else:
                assert d <= self.b + m.quanta < 2*self.b
                assert self.v[m.base].mark.ready
                assert self.v[a].depth - self.v[m.base].depth == self.b
            assert ver.depth - self.v[self._nearest(i, True)].depth < 3*self.b
        assert self.jobs*self.b == len(self.charged) <= len(self.v)-1
