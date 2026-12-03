#!/usr/bin/env python3
"""Exact finite checks for the sampling and progression identities.

These computations corroborate finite identities, not asymptotic theorems.
Python 3.10+, standard library only; no network or external data.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, factorial
from random import Random


def face(x, i):
    return x[:i] + x[i+1:]


def degrees(H, r):
    return [Counter(face(x, i) for x in H) for i in range(r)]


def counts(H, r, m):
    """(All force maps, nondegenerate force maps, shared-face edge pairs)."""
    ds = degrees(H, r)
    t = b2 = 0
    for x in product(range(m), repeat=r):
        d = [ds[i][face(x, i)] for i in range(r)]
        z = int(x in H)
        a = b = 1
        for k in d:
            a *= k
            b *= k - z
        t += a
        b2 += b
    b1 = sum(comb(k, 2) for di in ds for k in di.values())
    return t, b2, b1


def brute_forces(H, r, m):
    t = b2 = 0
    for x in product(range(m), repeat=r):
        for y in product(range(m), repeat=r):
            if all(x[:i] + (y[i],) + x[i+1:] in H for i in range(r)):
                t += 1
                b2 += all(a != b for a, b in zip(x, y))
    return t, b2


def clean(H, r, m):
    ds = degrees(H, r)
    return (all(k <= 1 for di in ds for k in di.values()) and
            all((x in H) == all(ds[i][face(x, i)] > 0 for i in range(r))
                for x in product(range(m), repeat=r)))


def prune(H, r, m):
    p = Q(len(H), m**r)
    J = set(H)
    while True:
        ds = degrees(J, r)
        bad = next(((i, f) for i in range(r) for f, k in ds[i].items()
                    if Q(k, m) < p/(2*r)), None)
        if bad is None:
            break
        i, f = bad
        J = {x for x in J if face(x, i) != f}
    assert len(J) * 2 >= len(H)
    return J


def alteration(H, r, m):
    ds = degrees(H, r)
    J = set(H)
    for i, di in enumerate(ds):
        for f, k in di.items():
            if k < 2:
                continue
            edges = [f[:i] + (j,) + f[i:] for j in range(m)
                     if f[:i] + (j,) + f[i:] in H]
            for a, b in combinations(edges, 2):
                if a in J and b in J:
                    J.remove(a)
    for x in product(range(m), repeat=r):
        alternatives = [[x[:i] + (j,) + x[i+1:] for j in range(m)
                         if j != x[i] and x[:i] + (j,) + x[i+1:] in H]
                        for i in range(r)]
        for es in product(*alternatives):
            if all(e in J for e in es):
                J.remove(es[0])
    return J


def test_host(H, r, m, brute=False):
    t0, b2, b1 = counts(H, r, m)
    if brute:
        assert (t0, b2) == brute_forces(H, r, m)
    assert clean(H, r, m) == (b1 == b2 == 0)
    J = alteration(H, r, m)
    assert clean(J, r, m)
    assert len(J) >= len(H) - b1 - b2
    if H:
        p = Q(len(H), m**r)
        t = Q(t0, m**(2*r))
        J = prune(H, r, m)
        assert t >= p**(r+1)/(2*(2*r)**r)
        for di in degrees(J, r):
            assert all(Q(k, m) >= p/(2*r) for k in di.values())
            second = Q(sum(k*k for k in di.values()), m**(r+1))
            assert second <= (2*r/p)**(r-1)*t


def sampling_identity(H, r, m, s=2):
    """Enumerate all independent label assignments, including repeats."""
    total = nedge = npair = nforce = 0
    for lab in product(range(m), repeat=r*s):
        J = {x for x in product(range(s), repeat=r)
             if tuple(lab[i*s+j] for i, j in enumerate(x)) in H}
        _, b2, b1 = counts(J, r, s)
        total += 1
        nedge += len(J)
        npair += b1
        nforce += b2
    ds = degrees(H, r)
    t, _, _ = counts(H, r, m)
    second = Q(sum(k*k for di in ds for k in di.values()), m**(r+1))
    assert Q(nedge, total) == Q(len(H), m**r)*s**r
    assert Q(npair, total) == s**(r-1)*comb(s, 2)*second
    assert Q(nforce, total) == (s*(s-1))**r*Q(t, m**(2*r))


def template(A, r, m):
    H = set()
    for prefix in product(range(m), repeat=r-1):
        x = prefix + ((-sum(prefix)) % m,)
        if sum(i*j for i, j in enumerate(x)) % m in A:
            H.add(x)
    return H


def test_template(A, r, m):
    H = template(A, r, m)
    P = sum(all((a+i*d) % m in A for i in range(r))
            for a, d in product(range(m), repeat=2))
    assert len(H) == len(A)*m**(r-2)
    t, b2, b1 = counts(H, r, m)
    assert t == P*m**(r-2)
    assert b1 == 0
    assert b2 == (P-len(A))*m**(r-2)
    assert clean(H, r, m) == (P == len(A))


def ordinary_count(H, r, m):
    # Ordered ordinary homomorphisms, using independent core and leaf labels.
    # The disjoint parts are labeled i*m + j.
    deg = Counter()
    for x in H:
        e = frozenset(i*m+j for i,j in enumerate(x))
        for v in e:
            deg[e-{v}] += 1
    total = 0
    for x in product(range(r*m), repeat=r):
        a = 1
        for i in range(r):
            f = frozenset(face(x, i))
            if len(f) != r-1:
                a = 0
                break
            a *= deg[f]
        total += a
    return total


def test_ordinary(H,r,m):
    t,_,_ = counts(H,r,m)
    assert ordinary_count(H,r,m) == factorial(r)*t


def main():
    rng = Random(20261202)
    U = list(product(range(2), repeat=3))
    for mask in range(1<<len(U)):
        H = {x for j,x in enumerate(U) if mask>>j&1}
        test_host(H,3,2,True)
        sampling_identity(H,3,2)
        test_ordinary(H,3,2)
    print('PASS: all 256 binary tripartite hosts; exact brute-force force counts,')
    print('      pruning, alteration, symmetrization, all 64 sampling labelings each.')
    for r, m, trials in [(3,3,100),(4,2,150),(4,3,60),(5,2,70)]:
        U=list(product(range(m), repeat=r))
        for j in range(trials):
            p=rng.random()
            H={x for x in U if rng.random()<p}
            test_host(H,r,m,j<15)
            if j<5:
                test_ordinary(H,r,m)
        print(f'PASS: {trials} seeded random hosts, r={r}, m={m}.')
    total=0
    for r in (3,4,5):
        for m in range(2,6):
            for mask in range(1<<m):
                A={i for i in range(m) if mask>>i&1}
                test_template(A,r,m)
                total+=1
        for m in (6,7,8,9):
            for j in range(12):
                A={i for i in range(m) if rng.randrange(2)}
                test_template(A,r,m)
                total+=1
        for A in ({0},{0,1}):
            test_ordinary(template(A,r,2),r,2)
    print(f'PASS: {total} affine templates, including composite moduli and torsion.')
    print('All checks use exact integer/rational arithmetic; no asymptotic proof claim.')


if __name__ == '__main__':
    main()
