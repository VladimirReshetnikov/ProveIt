"""Signed reduction to two ordinary CNF model counts.

DPLL is a small-instance reference oracle ONLY.  The asymptotic theorem uses
Anthropic's uniform bounded-width counting machine (or OpenAI's fixed-width
one), not this DPLL implementation. Literals are signed, 1-based integers.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from secrets import randbelow


class CNF:
    def __init__(self, n=0):
        self.n = n
        self.clauses = []
        self.markers = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        s = set(lits)
        assert all(0 < abs(l) <= self.n for l in s)
        if any(-l in s for l in s):
            return
        self.clauses.append(tuple(sorted(s)))

    def mark(self):
        z = self.var()
        self.markers.append(z)
        return z

    def assert_false(self, clauses):
        """Assert a CNF predicate false by signed cancellation."""
        z = self.mark()
        for C in clauses:
            self.add(-z, *C)
        return z

    def equal_cnf(self, y, clauses):
        """Signed constraint y <-> AND(clauses); y may be a literal."""
        z = self.mark()
        self.add(-z, -y)
        for C in clauses:
            self.add(-y, *C)
            self.add(-z, *C)
        return z

    def assert_or(self, literals):
        return self.assert_false([(-l,) for l in literals])

    def gate(self, a, b, truth):
        """Unique-extension 3-CNF for z=truth(a,b)."""
        z = self.var()
        for x in (0, 1):
            for y in (0, 1):
                self.add(-a if x else a, -b if y else b,
                         z if truth(x, y) else -z)
        return z

    def xor(self, a, b):
        return self.gate(a, b, lambda x, y: x ^ y)

    def require_size(self, xs, target):
        if not 0 <= target <= len(xs):
            self.add()
            return
        if not xs:
            return
        zero = self.var()
        self.add(-zero)
        # Pad to power of two; all padding uses one forced zero.
        p = 1 << (len(xs) - 1).bit_length()
        level = [[x] for x in xs] + [[zero]] * (p - len(xs))
        while len(level) > 1:
            new = []
            for a, b in zip(level[::2], level[1::2]):
                carry = zero
                out = []
                for x, y in zip(a, b):
                    t = self.xor(x, y)
                    out.append(self.xor(t, carry))
                    u = self.gate(x, y, lambda i, j: i & j)
                    v = self.gate(t, carry, lambda i, j: i & j)
                    carry = self.gate(u, v, lambda i, j: i | j)
                new.append(out + [carry])
            level = new
        for i, b in enumerate(level[0]):
            self.add(b if (target >> i) & 1 else -b)

    def parity(self):
        if not self.markers:
            return None
        p = self.markers[0]
        for z in self.markers[1:]:
            p = self.xor(p, z)
        return p

    def signed_pair(self):
        p = self.parity()
        C = tuple(self.clauses)
        return self.n, (C if p is None else C + ((-p,),)), (C + ((),) if p is None else C + ((p,),))


def at_most(A, r):
    """CNF for sum_{a in A} a <= r. A consists of positive variables."""
    if r < 0:
        return [()]
    return [tuple(-i for i in I) for I in combinations(A, r + 1)]


def compile_instance(n, rows, demands, prefix=(), size=None, hard_clauses=()):
    """Rows are subsets of range(1,n+1); positive integer demands.
    Returns nvars, even CNF, odd CNF. Optional hard clauses involve x only.
    """
    assert n >= 0 and len(rows) == len(demands)
    assert len(prefix) <= n and all(b in (0, 1) for b in prefix)
    rows = [tuple(sorted(set(A))) for A in rows]
    assert all(1 <= i <= n for A in rows for i in A)
    assert all(isinstance(r, int) and r >= 1 for r in demands)
    f = CNF(n)
    if any(r > len(A) for A, r in zip(rows, demands)):
        return n, ((),), ((),)
    tight = [f.var() for _ in rows]
    incidence = [[] for _ in range(n)]
    for A, r, t in zip(rows, demands, tight):
        f.assert_false(at_most(A, r - 1))  # feasibility
        f.equal_cnf(t, at_most(A, r))      # tight iff feasible and <= demand
        for i in A:
            incidence[i-1].append(t)
    for i, ts in enumerate(incidence, 1):
        f.assert_or([-i, *ts])
    for i, b in enumerate(prefix, 1):
        f.add(i if b else -i)
    for C in hard_clauses:
        assert all(0 < abs(l) <= n for l in C)
        f.add(*C)
    if size is not None:
        f.require_size(list(range(1, n+1)), size)
    return f.signed_pair()


def dimacs(n, clauses):
    clauses = sorted(set(clauses))
    return f'p cnf {n} {len(clauses)}\n' + ''.join(' '.join(map(str, C)) + (' ' if C else '') + '0\n' for C in clauses)


def canonical(clauses):
    out = set()
    for C in clauses:
        s = set(C)
        if not any(-l in s for l in s):
            out.add(tuple(sorted(s)))
    return tuple(sorted(out, key=lambda x: (len(x), x)))


def dpll_count(n, clauses):
    """Exact reference counter; not the claimed fast oracle."""
    def restrict(C, l):
        return canonical(tuple(x for x in row if x != -l)
                         for row in C if l not in row)

    @lru_cache(maxsize=100000)
    def rec(C, left):
        while C and len(C[0]) == 1:
            C = restrict(C, C[0][0])
            left -= 1
        if not C:
            return 1 << left
        if not C[0]:
            return 0
        freq = Counter(abs(l) for row in C for l in row)
        v = max(map(abs, C[0]), key=freq.get)
        return rec(restrict(C, v), left-1) + rec(restrict(C, -v), left-1)
    return rec(canonical(clauses), n)


def count(n, rows, demands, prefix=(), size=None, oracle=dpll_count, hard_clauses=()):
    N, even, odd = compile_instance(n, rows, demands, prefix, size, hard_clauses)
    return oracle(N, even) - oracle(N, odd)


def unrank(n, rows, demands, rank, size=None, oracle=dpll_count):
    total = count(n, rows, demands, size=size, oracle=oracle)
    if not 0 <= rank < total:
        raise ValueError('rank out of range')
    p = ()
    for i in range(n):
        c = count(n, rows, demands, p+(0,), size, oracle)
        if rank < c:
            p += (0,)
        else:
            p += (1,)
            rank -= c
    return p


def sample(n, rows, demands, size=None, oracle=dpll_count):
    total = count(n, rows, demands, size=size, oracle=oracle)
    if not total:
        return None
    return unrank(n, rows, demands, randbelow(total), size, oracle)


def graph_rows(n, edges):
    rows = [{i} for i in range(1, n+1)]
    for i, j in edges:
        rows[i-1].add(j)
        rows[j-1].add(i)
    return rows


def rank_of(n, rows, demands, bits, size=None, oracle=dpll_count):
    bits = tuple(bits)
    if len(bits) != n or any(b not in (0, 1) for b in bits):
        raise ValueError('not a selection bitstring')
    if count(n, rows, demands, bits, size, oracle) != 1:
        raise ValueError('not a solution of the restricted family')
    p = (); rank = 0
    for b in bits:
        if b:
            rank += count(n, rows, demands, p+(0,), size, oracle)
        p += (b,)
    return rank


def anthropic_encoding(n, clauses, width=None):
    """Normalize and encode for MainResults.encInput in eth/MainResults.lean.

    Returns (bits, factor, direct). If direct is not None it is the answer;
    otherwise supply the list of Boolean bits to the source counter and
    multiply its decoded count by factor. This does not run that counter.
    """
    C = canonical(clauses)
    if not C:
        return None, 1, 1 << n
    if not C[0]:
        return None, 1, 0
    active = sorted({abs(l) for row in C for l in row})
    assert all(1 <= i <= n for i in active)
    idx = {x:i for i,x in enumerate(active,1)}
    C = [tuple(idx[abs(l)] if l>0 else -idx[abs(l)] for l in row) for row in C]
    v = len(active)
    C += [(v+i,) for i in range(1,5)]
    v += 4
    k = max(map(len,C)) if width is None else width
    assert k >= max(map(len,C))
    W = (2*v).bit_length()
    bits = [True]*k + [False] + [True]*v + [False]
    for row in C:
        slots = [2*(abs(l)-1)+1+int(l>0) for l in row] + [0]*(k-len(row))
        for slot in slots:
            bits.extend(bool((slot>>j)&1) for j in range(W))
    return bits, 1 << (n-len(active)), None
