#!/usr/bin/env python3
"""Executable checks for the elementary reduction in paper.tex.

No dependencies outside Python's standard library. The hard-set existence
uses the imported single-fold theorem; the tests use explicit toy residuals.
"""
from itertools import product
from math import comb, factorial, isqrt, log
import random


def pack(w):
    assert len(w) >= 1 and all(isinstance(x, int) and x >= 0 for x in w)
    prefix = 0
    rank = 0
    for i, x in enumerate(w, 1):
        prefix += x
        rank += comb(prefix + i - 1, i)
    return 1 + factorial(len(w)) * rank


def unpack(c, m):
    if c < 1 or (c-1) % factorial(m):
        return None
    rank = (c-1) // factorial(m)
    b = [0] * m
    for i in range(m, 0, -1):
        lo, hi = i-1, rank+i+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if comb(mid, i) <= rank:
                lo = mid
            else:
                hi = mid
        b[i-1] = lo
        rank -= comb(lo, i)
    assert rank == 0
    return (b[0],) + tuple(b[i]-b[i-1]-1 for i in range(1, m))


def root_floor(y, r):
    assert y >= 0 and r >= 2
    if r == 2:
        return isqrt(y)
    lo, hi = 0, 1 << ((y.bit_length()+r-1)//r + 1)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**r <= y:
            lo = mid
        else:
            hi = mid
    return lo


def residual(a, w):
    # A unique witness for a perfect square a: w=(sqrt(a), sqrt(a)+1).
    x, z = w
    return (x*x-a, z-x-1)


def norm_F(q, a, w):
    return sum(t*t for t in q(a, w))


def encode(q, a, w, r=2):
    F = norm_F(q, a, w)
    v = (a+1)*F*F
    u = a+v*pack(w)
    return u**r+v


def decode_off_powers(q, y, m, r=2):
    """Returns preimage or None; raises on a power (exceptional query)."""
    u = root_floor(y, r)
    v = y-u**r
    if v == 0:
        raise ValueError('exceptional perfect power')
    if v > u:
        return None
    a = u % v
    c = (u-a)//v
    w = unpack(c, m)
    if w is None or encode(q, a, w, r) != y:
        return None
    return a, w


def cubic(q, a, w):
    b = q(a, w)
    return a, tuple(b), tuple(tuple(t*z for z in w) for t in b)


def decode_cubic(q, y, m):
    """Returns preimage or None; raises on the nonnegative axis."""
    a, b, c = y
    if a < 0:
        return None
    if all(t == 0 for t in b):
        if any(z != 0 for row in c for z in row):
            return None
        raise ValueError('exceptional axis')
    i = next(i for i, t in enumerate(b) if t != 0)
    d = b[i]
    if len(c[i]) != m or any(z % d != 0 or z//d < 0 for z in c[i]):
        return None
    w = tuple(z//d for z in c[i])
    return (a, w) if cubic(q, a, w) == y else None


def exhaustive_small_outputs(q, m, limit, r):
    # A complete comparison for nonpowers <= limit, independent of decoding:
    # a <= U, pack(w) <= U, hence every w_j <= U (the rank dominates
    # each coordinate; this bound suffices for the small limits used here).
    U = root_floor(limit, r)
    known = {}
    # Loop through pack codes instead of an enormous witness box; independently
    # check each code's preimage by generating all w in [0,U]^m.
    for a in range(U+1):
        for w in product(range(U+1), repeat=m):
            if pack(w) > U:
                continue
            y = encode(q, a, w, r)
            if y <= limit and y != root_floor(y, r)**r:
                assert y not in known
                known[y] = (a, w)
    n = 0
    for y in range(limit+1):
        if y == root_floor(y, r)**r:
            continue
        assert decode_off_powers(q, y, m, r) == known.get(y), (r, y)
        n += 1
    return n


def main():
    rng = random.Random(242)
    packing_checks = 0
    for m in range(1, 7):
        # Every rank in an initial interval is decoded exactly.
        for rank in range(2000):
            c = 1+factorial(m)*rank
            w = unpack(c, m)
            assert w is not None and pack(w) == c
            packing_checks += 1
        for _ in range(300):
            w = tuple(rng.randrange(1 << 100) for _ in range(m))
            assert unpack(pack(w), m) == w
            packing_checks += 1
    print(f'Packing round trips: {packing_checks:,}')

    count = 0
    for r in (2, 3, 5, 10):
        seen = set()
        for a in range(41):
            for w in product(range(13), repeat=2):
                y = encode(residual, a, w, r)
                assert y not in seen, (r, a, w, y)
                seen.add(y)
                u = root_floor(y, r)
                if u**r == y:
                    assert y == a**r and w == (isqrt(a), isqrt(a)+1)
                    assert isqrt(a)**2 == a
                else:
                    assert decode_off_powers(residual, y, 2, r) == (a, w)
                count += 1
        print(f'r={r}: {len(seen):,} distinct outputs; round trips passed')
    print(f'Total scalar injection tests: {count:,}')

    # Complete enumeration on these bounded nonsquare/nonpower output domains.
    for r, limit in [(2, 400), (3, 1000), (5, 10000)]:
        n = exhaustive_small_outputs(residual, 2, limit, r)
        print(f'r={r}: checked all {n:,} nonpower queries through {limit:,}')

    seen = set()
    for a in range(41):
        for w in product(range(13), repeat=2):
            y = cubic(residual, a, w)
            assert y not in seen
            seen.add(y)
            if any(y[1]):
                assert decode_cubic(residual, y, 2) == (a, w)
            else:
                assert y == (a, (0, 0), ((0, 0), (0, 0)))
    for _ in range(2000):
        a = rng.randrange(-4, 20)
        b = tuple(rng.randrange(-8, 9) for _ in range(2))
        c = tuple(tuple(rng.randrange(-30, 31) for _ in range(2)) for _ in range(2))
        if a >= 0 and not any(b) and not any(z for row in c for z in row):
            continue
        w = decode_cubic(residual, (a,b,c), 2)
        assert w is None or cubic(residual, *w) == (a,b,c)
    print(f'Cubic injection tests: {len(seen):,}; 2,000 random invalid/candidate queries')
    print('All checks passed. These finite checks do not establish SF or halting-set claims.')


if __name__ == '__main__':
    main()
