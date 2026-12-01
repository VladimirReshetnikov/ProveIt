#!/usr/bin/env python3
"""Exact finite checks of the Boolean part of the paper; no arithmetic-rank oracle."""
from itertools import product, combinations
from random import Random


def lin(mask, x):
    return (mask & x).bit_count() & 1


def or_gate(masks, x):
    return int(any(lin(m, x) for m in masks))


def anf(values):
    a = list(values)
    r = (len(a) - 1).bit_length()
    for j in range(r):
        for x in range(len(a)):
            if x & (1 << j):
                a[x] ^= a[x ^ (1 << j)]
    return a


def degree(values):
    return max((i.bit_count() for i, a in enumerate(anf(values)) if a), default=-1)


def program(q, cubic):
    """Given values q and three masks for its cubic product, return odd gates."""
    r = (len(q) - 1).bit_length()
    c = q[0]
    h = [q[x] ^ c ^ or_gate(cubic, x) for x in range(1 << r)]
    assert h[0] == 0 and degree(h) <= 2
    gates = []
    while True:
        def polar(i, j):
            return h[(1 << i) ^ (1 << j)] ^ h[1 << i] ^ h[1 << j]
        pair = next(((i, j) for i, j in combinations(range(r), 2) if polar(i, j)), None)
        if pair is None:
            break
        i, j = pair
        u = sum(polar(k, j) << k for k in range(r))
        v = sum(polar(k, i) << k for k in range(r))
        gates.append((u, v))
        h = [h[x] ^ or_gate((u, v), x) for x in range(1 << r)]
    assert degree(h) <= 1
    linear = sum(h[1 << i] << i for i in range(r))
    if linear:
        gates.append((0, linear))
    assert len(gates) <= r // 2 + 1
    for x in range(1 << r):
        y = c ^ or_gate(cubic, x)
        for gate in gates:
            y ^= or_gate(gate, x)
        assert y == q[x]
    return gates


def check():
    for a, b, t in product(range(2), repeat=3):
        assert (int(any((a, b, t))) ^ int(any((a ^ b, a ^ t)))) == a*b*t
    print('PASS: OR3 + OR2(a+b,a+t) = a*b*t (8 inputs)')
    n = 0
    for truth in product(range(2), repeat=8):
        cubic = (1, 2, 4) if anf(truth)[7] else (0, 0, 0)
        program(truth, cubic)
        n += 1
    print(f'PASS: all {n} Boolean functions on 3 variables')
    rng = Random(20261130)
    count = 0
    for r in range(1, 10):
        terms = [x for x in range(1 << r) if x.bit_count() <= 2]
        for _ in range(100):
            chosen = [x for x in terms if rng.randrange(2)]
            abc = tuple(rng.randrange(1 << r) for _ in range(3))
            q = [(sum((x & m) == m for m in chosen) & 1) ^
                 (lin(abc[0], x)*lin(abc[1], x)*lin(abc[2], x)) for x in range(1 << r)]
            program(q, abc)
            if r >= 3 and 0 < sum(q) < (1 << r):
                assert (1 << (r-3)) <= sum(q) <= 7*(1 << (r-3))
            count += 1
    print(f'PASS: {count} seeded quadratic-plus-product cases, r=1..9, including rank-gap checks')
    q = [lin(1,x)*lin(2,x)*lin(4,x) ^ lin(8,x)*lin(16,x) for x in range(64)]
    gates = program(q, (1,2,4))
    assert sum(q) == 20
    print(f'PASS: r=6 sample, degree=64, weight={sum(q)}, local odd gates={gates}')
    bad = [lin(1,x)*lin(2,x)*lin(4,x) ^ lin(8,x)*lin(16,x)*lin(32,x) for x in range(64)]
    def third(u,v,w):
        return bad[0]^bad[u]^bad[v]^bad[w]^bad[u^v]^bad[u^w]^bad[v^w]^bad[u^v^w]
    radical = [u for u in range(64) if all(third(u,1<<i,1<<j)==0 for i,j in combinations(range(6),2))]
    assert radical == [0]
    print('PASS: forbidden cubic has trivial radical in dimension 6')
    print('These tests verify finite Boolean identities, not Goldfeld, BSD, or numerical curve ranks.')

if __name__ == '__main__':
    check()
