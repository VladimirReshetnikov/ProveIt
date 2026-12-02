#!/usr/bin/env python3
"""Implicit oracle for OpenAI family 190 and tests of the new padding reduction.

Coordinates are zero-based. This reproduces the published formulas, not the
upstream pinning or edit-distance proofs. No third-party dependencies.
"""
from itertools import product
from random import Random
from math import ceil, log2

S = 64
K = S + 2


def anchor(u, v):
    """0 <= u,v < 64."""
    if u >= 32 and v >= 59:
        return ((u - 32) >> (63 - v)) & 1
    return int(u != v)


def pattern(r, c):
    if r < S and c < S:
        return anchor(r, c)
    if r < S:
        return int(r == c - S)
    if c < S:
        return int(c == r - S)
    return ((1, 0), (1, 1))[r - S][c - S]


H = tuple(tuple(pattern(r, c) for c in range(K)) for r in range(K))


class TreeMatrix:
    def __init__(self, h):
        assert h >= 1
        self.h = h
        self.m = 1 << h
        self.d = 386 * h + 2
        self.n = self.d * self.m
        self.a = 6 * h * S * self.m
        self.v = (2 * h + 1) * self.m
        assert self.a + self.v + self.m == self.n

    def size(self, depth):
        return self.m >> depth

    def subtree(self, depth):
        return (2 * (self.h - depth) + 1) * self.size(depth)

    def anc_pos(self, mode, u, offset=0):
        assert 0 <= mode < 6 * self.h and 0 <= u < S and 0 <= offset < self.m
        return (mode * S + u) * self.m + offset

    def dummy_pos(self, axis, offset=0):
        assert axis in (0, 1) and 0 <= offset < self.m
        return self.a + (self.v if axis == 0 else 0) + offset

    def var_pos(self, axis, depth, p, sign='+', offset=0):
        """axis=0 row, axis=1 column; leaves accept either sign."""
        assert axis in (0, 1) and 0 <= depth <= self.h and 0 <= p < (1 << depth)
        assert sign in ('+', '-') and 0 <= offset < self.size(depth)
        pos = self.a + (self.m if axis else 0)
        for i in range(depth):
            pos += self.size(i)
            if (p >> (depth - i - 1)) & 1:
                pos += self.subtree(i + 1)
        leading = '-' if axis == 0 else '+'
        if depth < self.h and sign != leading:
            pos += self.size(depth) + 2 * self.subtree(depth + 1)
        return pos + offset

    def decode(self, axis, index):
        """Descriptor: ('a', mode, group), ('d',), or ('v',depth,p,sign)."""
        assert axis in (0, 1) and 0 <= index < self.n
        if index < self.a:
            t, u = divmod(index // self.m, S)
            return ('a', t, u)
        k = index - self.a
        if axis == 0 and k >= self.v:
            return ('d',)
        if axis == 1:
            if k < self.m:
                return ('d',)
            k -= self.m
        leading, trailing = ('-', '+') if axis == 0 else ('+', '-')
        depth, p = 0, 0
        while depth < self.h:
            b = self.size(depth)
            if k < b:
                return ('v', depth, p, leading)
            k -= b
            child = self.subtree(depth + 1)
            if k >= 2 * child:
                return ('v', depth, p, trailing)
            side, k = divmod(k, child)
            p = 2 * p + side
            depth += 1
        assert k == 0
        return ('v', depth, p, '*')

    def matches(self, desc, depth, sign, parity=None):
        return (desc[0] == 'v' and desc[1] == depth
                and desc[3] in (sign, '*')
                and (parity is None or desc[2] % 2 == parity))

    def role(self, axis, mode, desc):
        i, kind = divmod(mode, 6)
        i += 1
        dummy = desc[0] == 'd'
        v = lambda depth, sign, parity=None: self.matches(desc, depth, sign, parity)
        if kind == 0:  # V_i^+
            r1, r2 = (v(i, '+'), v(i-1, '+')) if axis == 0 else (dummy, v(i-1, '+'))
        elif kind == 1:  # V_i^-
            r1, r2 = (v(i-1, '-'), v(i, '-')) if axis == 0 else (dummy, v(i-1, '-'))
        elif kind in (2, 3):  # W_{i,d}^+
            d = kind - 2
            r1, r2 = (v(i, '+', d), dummy) if axis == 0 else (v(i-1, '+'), v(i, '+', d))
        else:  # W_{i,d}^-
            d = kind - 4
            r1, r2 = (v(i, '-', d), dummy) if axis == 0 else (v(i, '-', d), v(i-1, '-'))
        assert not (r1 and r2)
        return 0 if r1 else 1 if r2 else None

    def entry(self, r, c):
        x, y = self.decode(0, r), self.decode(1, c)
        if x[0] == y[0] == 'a':
            return anchor(x[2], y[2]) if x[1] == y[1] else 0
        if x[0] == 'a':
            return int(self.role(1, x[1], y) == x[2])
        if y[0] == 'a':
            return int(self.role(0, y[1], x) == y[2])
        if x[0] == 'd' or y[0] == 'd':
            return 1
        _, i, p, sx = x
        _, j, q, sy = y
        if i == j:
            if sx in ('+', '*') and sy in ('+', '*'):
                return int(p <= q)
            if i < self.h and sx == sy == '-':
                return int(p < q)
        if i == j + 1:
            if sx in ('+', '*') and sy == '+':
                return int(p // 2 <= q)
            if sx in ('-', '*') and sy == '-':
                return int(p // 2 < q)
        return 0

    def copy(self, p=0):
        """One explicit copy in W^-_{h,p mod 2} for every leaf p."""
        assert 0 <= p < self.m
        t = 6 * (self.h - 1) + 4 + (p % 2)
        a = [self.anc_pos(t, u) for u in range(S)]
        rows = a + [self.var_pos(0, self.h, p), self.dummy_pos(0)]
        cols = a + [self.var_pos(1, self.h, p), self.var_pos(1, self.h-1, p//2, '-')]
        assert rows == sorted(set(rows)) and cols == sorted(set(cols))
        return rows, cols


def guarded(A, a, b, L, r, c):
    """A 3nL square; offsets a,b in {0,...,n-1}, in coarse units."""
    r, c = r // L - a, c // L - b
    n = A.n
    if not (0 <= r < 2*n and 0 <= c < 2*n):
        return 0
    if r < n or c < n:
        return 1
    return A.entry(r-n, c-n)


def first_one(lo, hi, pred):
    """Binary search; correct for 0...01...1 with known 1 at hi."""
    while lo < hi:
        mid = (lo + hi) // 2
        if pred(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def trial(A, L, query, r, c):
    """Run one adaptive trial at coarse coordinates r,c. Reject on actual H only."""
    n = A.n
    calls = 0
    def ask(i, j):
        nonlocal calls
        calls += 1
        return query(i * L, j * L)
    if not ask(r, c):
        return False, calls
    b = first_one(0, c, lambda j: ask(r, j))
    a = first_one(0, r, lambda i: ask(i, c))
    if not (0 <= a < n and 0 <= b < n):
        return False, calls
    rows, cols = A.copy()
    for i, j in product(range(K), repeat=2):
        if ask(a + n + rows[i], b + n + cols[j]) != H[i][j]:
            return False, calls
    return True, calls


def main():
    rng = Random(1902026)
    cols = tuple(zip(*H))
    assert all(set(row) == {0, 1} for row in H)
    assert all(set(col) == {0, 1} for col in cols)
    assert len(set(H)) == len(set(cols)) == K
    print('Pattern: 66 distinct nonconstant rows and 66 distinct nonconstant columns.')
    print('h | n | eta | explicit copies checked | successful guard trials | max queries')
    for h in (1, 2, 3, 4, 8, 16, 32):
        A = TreeMatrix(h)
        # Check encoding and decoding at random positions, and at block endpoints.
        for axis in (0, 1):
            for _ in range(150):
                depth = rng.randrange(h + 1)
                p = rng.randrange(1 << depth)
                sign = rng.choice(('+', '-'))
                off = rng.randrange(A.size(depth))
                pos = A.var_pos(axis, depth, p, sign, off)
                assert A.decode(axis, pos) == ('v', depth, p, '*' if depth == h else sign)
            for _ in range(25):
                t, u = rng.randrange(6*h), rng.randrange(S)
                assert A.decode(axis, A.anc_pos(t, u, A.m-1)) == ('a', t, u)
            assert A.decode(axis, A.dummy_pos(axis, A.m-1)) == ('d',)
        leaves = list(range(A.m)) if h <= 4 else [0, A.m-1] + [rng.randrange(A.m) for _ in range(4)]
        for p in leaves:
            rows, cols = A.copy(p)
            assert all(A.entry(rows[i], cols[j]) == H[i][j] for i,j in product(range(K), repeat=2))
        max_calls = 0
        successes = 0
        for L in (1, 3, 1000):
            for _ in range(3):
                a, b = rng.randrange(A.n), rng.randrange(A.n)
                r, c = a + rng.randrange(A.n), b + rng.randrange(A.n)
                ans, calls = trial(A, L, lambda i,j: guarded(A, a, b, L, i, j), r, c)
                assert ans
                assert calls <= 1 + 2 * ceil(log2(3*A.n)) + K*K
                successes += ans
                max_calls = max(max_calls, calls)
                # No false rejection for constant-zero and constant-one matrices.
                for bit in (0, 1):
                    yes, _ = trial(A, L, lambda i,j,bit=bit: bit, r,c)
                    assert not yes
        print(f'{h:2d} | {A.n:>15d} | {1/(9*A.d*A.d):.6e} | {len(leaves):>2d} | {successes} | {max_calls}')
    # Exact shift counting: one fixed coarse cell pair sees at most m leaf cells,
    # with each leaf determining at most one offset pair.
    A = TreeMatrix(1)
    targets = [(A.n+A.var_pos(0,A.h,p), A.n+A.var_pos(1,A.h,p)) for p in range(A.m)]
    for r,c in product(range(0,3*A.n,71), repeat=2):
        offsets = {(r-u,c-v) for u,v in targets if 0<=r-u<A.n and 0<=c-v<A.n}
        assert len(offsets) <= A.m
    print('PASS. Checks cover the explicit oracle, witness coordinates, guard search, and shift counting.')
    print('The upstream pinning and repair-distance theorems remain imported mathematical inputs.')


if __name__ == '__main__':
    main()
