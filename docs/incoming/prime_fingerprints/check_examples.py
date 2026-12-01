#!/usr/bin/env python3
"""Exact finite checks and illustrative prime moments; no analytic claims tested."""
from itertools import permutations, combinations
from fractions import Fraction
from math import gcd, log, isqrt


def compose(g, h):
    return tuple(g[h[i]] for i in range(len(g)))


def parity(g):
    return sum(g[i] > g[j] for i in range(len(g)) for j in range(i+1, len(g))) % 2


def orbits(points, H, act):
    unseen = set(points)
    out = []
    while unseen:
        y = min(unseen)
        orbit = frozenset(act(h, y) for h in H)
        assert orbit <= unseen
        unseen -= orbit
        out.append(orbit)
    return out


def fixed(g, points, act):
    return sum(act(g, y) == y for y in points)


def coset_checks():
    for n in range(3, 7):
        G = list(permutations(range(n)))
        H = [g for g in G if parity(g) == 0]
        X = list(range(n))
        Y = list(combinations(range(n), 2))
        ax = lambda g, x: g[x]
        ay = lambda g, y: tuple(sorted(g[i] for i in y))
        for a in (0, 1):
            C = [g for g in G if parity(g) == a]
            lift = C[0]
            assert {compose(h, lift) for h in H} == set(C)
            moments = {}
            for i, j in ((1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (2, 2)):
                # Use direct products of finite G-sets, then the coset orbit count.
                from itertools import product
                pts = list(product(*([X]*i+[Y]*j)))
                def act(g, z):
                    return tuple(ax(g, t) for t in z[:i]) + tuple(ay(g, t) for t in z[i:])
                obs = orbits(pts, H, act)
                orbit_trace = sum(frozenset(act(lift, z) for z in O) == O for O in obs)
                direct = Fraction(sum(fixed(g, X, ax)**i * fixed(g, Y, ay)**j for g in C), len(C))
                assert direct == orbit_trace, (n, a, i, j, direct, orbit_trace)
                moments[i, j] = orbit_trace
            square = moments[2,0] - 2*moments[1,1] + moments[0,2]
            assert square == Fraction(sum((fixed(g,X,ax)-fixed(g,Y,ay))**2 for g in C), len(C))
            assert square >= 0
            print(f'S_{n}, sign={a}: conditional square of point-minus-pair fixed counts = {square}')
    print('All coset Burnside and square-expansion checks passed.')


def trim(a, p):
    a = [x % p for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def sub(a, b, p):
    return trim([(a[i] if i < len(a) else 0)-(b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))], p)


def rem(a, b, p):
    a, b = trim(a, p), trim(b, p)
    assert b
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        k, c = len(a)-len(b), a[-1]*inv % p
        for j, v in enumerate(b):
            a[j+k] = (a[j+k]-c*v) % p
        a = trim(a, p)
    return a


def mul(a, b, p):
    if not a or not b:
        return []
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j]+x*y) % p
    return trim(c, p)


def modpow(a, k, f, p):
    out = [1]
    a = rem(a, f, p)
    while k:
        if k & 1:
            out = rem(mul(out, a, p), f, p)
        a = rem(mul(a, a, p), f, p)
        k //= 2
    return out


def root_count(f, p):
    """Coefficients in increasing degree order; p must be prime."""
    a = trim(f, p)
    assert len(a) > 1
    b = sub(modpow([0, 1], p, a, p), [0, 1], p)
    while b:
        a, b = b, rem(a, b, p)
    return len(a)-1


def primes(n):
    flags = bytearray(b'\1')*(n+1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p:n+1:p] = b'\0'*((n-p*p)//p+1)
    return [p for p in range(2, n+1) if flags[p]]


def quadratic_checks(limit=100000):
    f, g = [-2,0,1], [-3,0,1]
    ps = primes(limit)
    expected = {1:0, 5:0, 7:4, 11:4, 13:4, 17:4, 19:0, 23:0}
    values = {}
    for p in ps:
        if gcd(p,24) != 1:
            continue
        u, v = root_count(f,p), root_count(g,p)
        if p < 100:
            assert u == sum((x*x-2)%p==0 for x in range(p))
            assert v == sum((x*x-3)%p==0 for x in range(p))
        val = (u-v)**2
        assert val == expected[p%24]
        values[p] = val
    print(f'Quadratic example: checked {len(values)} primes through {limit}.')
    for q in (1,8,24):
        phi = sum(gcd(a,q)==1 for a in range(q))
        print(f'Conditional smoothed moment estimates, q={q}, x={limit}:')
        for a in range(q):
            if gcd(a,q)!=1:
                continue
            actual = Fraction(sum(expected[b] for b in expected if b%q==a),
                              sum(b%q==a for b in expected))
            est = (2*phi/limit)*sum(val*log(p)*(1-p/limit) for p,val in values.items() if p%q==a)
            print(f'  class {a:2d}: exact {actual}, estimated {est:.6f}')
    print('Numerical estimates are illustrative, not a certification at the theoretical cutoff.')


if __name__ == '__main__':
    coset_checks()
    quadratic_checks()
