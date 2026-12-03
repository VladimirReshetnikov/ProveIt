#!/usr/bin/env python3
"""Exact finite checks for the Pauli observable complexity paper.

All matrix checks use Gaussian integers (pairs of Python integers); all
exponent checks use fractions.Fraction. No floating point enters this file.
The implementation uses ordinary multiplication, not the assumed fast MM
algorithms. Finite checks do not prove the imported asymptotic theorem.
"""
from __future__ import annotations

import itertools
import json
import random
from fractions import Fraction as F
from pathlib import Path

ZERO = (0, 0)
ONE = (1, 0)
I = (0, 1)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def neg(a):
    return (-a[0], -a[1])


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


def scale(a, k):
    return (a[0] * k, a[1] * k)


def divide_exact(a, k):
    assert a[0] % k == a[1] % k == 0
    return (a[0] // k, a[1] // k)


def zeros(m, n):
    return [[ZERO for _ in range(n)] for _ in range(m)]


def identity(n):
    a = zeros(n, n)
    for j in range(n):
        a[j][j] = ONE
    return a


def mm(a, b):
    assert len(a[0]) == len(b)
    c = zeros(len(a), len(b[0]))
    for i, row in enumerate(a):
        for k, x in enumerate(row):
            if x != ZERO:
                for j, y in enumerate(b[k]):
                    if y != ZERO:
                        c[i][j] = add(c[i][j], mul(x, y))
    return c


def dagger(a):
    return [[conj(a[j][i]) for j in range(len(a))] for i in range(len(a[0]))]


def madd(a, b, sign=1, scalar=ONE):
    return [[add(x, scale(mul(scalar, y), sign)) for x, y in zip(ar, br)]
            for ar, br in zip(a, b)]


def trace_product(p, a):
    total = ZERO
    for i in range(len(p)):
        for j in range(len(p)):
            total = add(total, mul(p[i][j], a[j][i]))
    return total


def pauli(n, x, z):
    """Hermitian P(x,z)=i^(popcount(x&z)) X^x Z^z, bit 0 first."""
    out = zeros(1 << n, 1 << n)
    phase = (ONE, I, neg(ONE), neg(I))[(x & z).bit_count() % 4]
    for b in range(1 << n):
        out[b ^ x][b] = scale(phase, -1 if (z & b).bit_count() % 2 else 1)
    return out


def canonical_labels(r, s):
    return [(x, z | (v << r)) for x in range(1 << r)
            for z in range(1 << r) for v in range(1 << s)]


def canonical_blocks(x, y, n, r, s):
    """The explicit reindexing into 2^s rectangular products."""
    d, t, m, k = 1 << r, 1 << s, 1 << (n-r-s), len(x[0])
    out = []
    for b in range(t):
        left, right = zeros(d, m*k), zeros(m*k, d)
        for a in range(d):
            for alpha in range(m):
                row = a | (b << r) | (alpha << (r+s))
                for j in range(k):
                    left[a][alpha*k+j] = x[row][j]
                    right[alpha*k+j][a] = y[j][row]
        out.append(mm(left, right))
    return out


def moments_from_blocks(blocks, r, s):
    out = {}
    for x, z in canonical_labels(r, s):
        p = pauli(r, x, z & ((1 << r)-1))
        v = z >> r
        value = ZERO
        for b, block in enumerate(blocks):
            sign = -1 if (v & b).bit_count() % 2 else 1
            value = add(value, scale(trace_product(p, block), sign))
        out[(x, z)] = value
    return out


def random_matrix(rng, rows, cols):
    return [[(rng.randrange(-2, 3), rng.randrange(-2, 3))
             for _ in range(cols)] for _ in range(rows)]


def gf2_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length()-1
            if p in pivots:
                x ^= pivots[p]
            else:
                pivots[p] = x
                break
    return len(pivots)


def symp(a, b, n):
    mask = (1 << n)-1
    return (((a & mask) & (b >> n)).bit_count()
            + ((b & mask) & (a >> n)).bit_count()) % 2


def symplectic_split(basis, n):
    """Construct hyperbolic pairs and a radical basis inside the span."""
    remaining = list(basis)
    pairs, radical = [], []
    while remaining:
        a = remaining.pop(0)
        j = next((j for j, b in enumerate(remaining) if symp(a, b, n)), None)
        if j is None:
            radical.append(a)
            continue
        b = remaining.pop(j)
        remaining = [w ^ (a if symp(w, b, n) else 0)
                       ^ (b if symp(w, a, n) else 0) for w in remaining]
        pairs.append((a, b))
    return pairs, radical


def all_subspaces(width):
    """Enumerate each GF(2) subspace once by reduced echelon basis."""
    for dim in range(width+1):
        for pivots in itertools.combinations(range(width), dim):
            free = [j for j in range(width) if j not in pivots]
            slots = [(i, j) for i, p in enumerate(pivots) for j in free if j > p]
            for bits in range(1 << len(slots)):
                rows = [1 << p for p in pivots]
                for k, (i, j) in enumerate(slots):
                    if bits >> k & 1:
                        rows[i] |= 1 << j
                yield rows


def omega(a, b, c):
    x, y, z = sorted(map(F, (a, b, c)), reverse=True)
    if z == 0:
        return x+y
    return x+y + max(F(0), (x+y)*z-x*y)**2/(4*x*y*z)


def exponent(n, e, r, s):
    assert min(n, e, r, s) >= 0 and r+s <= n
    ell = n+e-r-s
    if 2*ell <= r:
        return F(2*r+s)
    return F(n+e) + F(r*r, 4*ell)


def clifford_gate(n, kind, a, b=None):
    """H is unnormalized; its squared scalar is two, others are unitary."""
    d = 1 << n
    g = zeros(d, d)
    if kind == 'H':
        for col in range(d):
            bit = col >> a & 1
            base = col & ~(1 << a)
            g[base][col] = ONE
            g[base | (1 << a)][col] = neg(ONE) if bit else ONE
        return g, 2
    if kind == 'S':
        for col in range(d):
            g[col][col] = I if col >> a & 1 else ONE
        return g, 1
    assert kind == 'CX' and b is not None and a != b
    for col in range(d):
        row = col ^ ((1 << b) if col >> a & 1 else 0)
        g[row][col] = ONE
    return g, 1


def verify_subspaces():
    checked, distribution = 0, {}
    for n in (1, 2, 3):
        count = 0
        for basis in all_subspaces(2*n):
            h = len(basis)
            commutator = [sum(symp(a, b, n) << j for j, b in enumerate(basis))
                          for a in basis]
            rank = gf2_rank(commutator)
            assert rank % 2 == 0
            r, s = rank//2, h-rank
            assert r+s <= n
            pairs, radical = symplectic_split(basis, n)
            assert (len(pairs), len(radical)) == (r, s)
            new = [x for pair in pairs for x in pair] + radical
            assert gf2_rank(new) == gf2_rank(new+basis) == h
            for i, a in enumerate(new):
                for j, b in enumerate(new):
                    expected = int(i < 2*r and j < 2*r and i//2 == j//2 and i != j)
                    assert symp(a, b, n) == expected
            distribution[f'n={n},r={r},s={s}'] = distribution.get(f'n={n},r={r},s={s}', 0)+1
            count += 1
        assert count == {1: 5, 2: 67, 3: 2825}[n]
        checked += count
    return checked, distribution


def verify_reductions(rng):
    cases, moments, polarizations = 0, 0, 0
    for n in range(1, 5):
        for e in range(3):
            for r in range(n+1):
                for s in range(n-r+1):
                    d, k = 1 << n, 1 << e
                    x = random_matrix(rng, d, k)
                    y = random_matrix(rng, k, d)
                    xy = mm(x, y)
                    got = moments_from_blocks(canonical_blocks(x, y, n, r, s), r, s)
                    for label, value in got.items():
                        assert value == trace_product(pauli(n, *label), xy)
                        moments += 1
                    # Exact complex polarization recovers XY* from four Grams.
                    z = dagger(y)
                    args = [madd(x,z), madd(x,z,-1), madd(x,z,scalar=I), madd(x,z,-1,I)]
                    grams = [mm(v, dagger(v)) for v in args]
                    for i in range(d):
                        for j in range(d):
                            v = add(add(grams[0][i][j], neg(grams[1][i][j])),
                                    mul(I, add(grams[2][i][j], neg(grams[3][i][j]))))
                            assert divide_exact(v,4) == xy[i][j]
                    polarizations += 1
                    cases += 1
    return cases, moments, polarizations


def verify_cliffords(rng):
    cases, moments = 0, 0
    for n in range(1, 4):
        for r in range(n+1):
            for s in range(n-r+1):
                for repeat in range(3):
                    x = random_matrix(rng, 1 << n, 2)
                    labels = canonical_labels(r, s)
                    ps = [pauli(n, *label) for label in labels]
                    baseline = [trace_product(p, mm(x, dagger(x))) for p in ps]
                    squared_scale = 1
                    for _ in range(7):
                        kind = rng.choice(['H','S','CX'] if n > 1 else ['H','S'])
                        a = rng.randrange(n)
                        b = rng.choice([j for j in range(n) if j != a]) if n > 1 else None
                        g, f = clifford_gate(n, kind, a, b)
                        x = mm(g, x)
                        ps = [[[divide_exact(v, f) for v in row]
                               for row in mm(mm(g,p), dagger(g))] for p in ps]
                        squared_scale *= f
                    gram = mm(x, dagger(x))
                    # Recover Pauli labels and verify the transformed subgroup type.
                    lookup = {}
                    for a in range(1 << n):
                        for b in range(1 << n):
                            p = pauli(n,a,b)
                            lookup[tuple(map(tuple,p))] = a | (b << n)
                            lookup[tuple(tuple(neg(v) for v in row) for row in p)] = a | (b << n)
                    transformed = [lookup[tuple(map(tuple,p))] for p in ps]
                    independent = []
                    for v in transformed:
                        if gf2_rank(independent+[v]) > len(independent):
                            independent.append(v)
                    pairs, radical = symplectic_split(independent,n)
                    assert (len(pairs),len(radical)) == (r,s)
                    for p, v in zip(ps, baseline):
                        assert trace_product(p,gram) == scale(v,squared_scale)
                        moments += 1
                    cases += 1
    return cases, moments


def verify_exponents():
    checked, thresholds = 0, 0
    for n in range(1, 25):
        for e in range(25):
            for r in range(n+1):
                for s in range(n-r+1):
                    ell, h, q = n+e-r-s, 2*r+s, n+e
                    value = exponent(n,e,r,s)
                    assert value == s+omega(r,ell,r)
                    assert value >= max(q,h)
                    assert value <= F(9,8)*max(q,h)
                    assert (value == h) == (2*ell <= r)
                    if value == F(9,8)*max(q,h):
                        assert s == 0 and ell == r and r > 0
                    checked += 1
            for h in range(2*n+1):
                values = [exponent(n,e,r,h-2*r)
                          for r in range(max(0,h-n),h//2+1)]
                assert bool(values)
                all_output = all(v == h for v in values)
                assert all_output == (3*h >= 4*(n+e)-1)
                thresholds += 1
        for h in range(2*n+1):
            rs = range(max(0,h-n),h//2+1)
            vals = [exponent(n,0,r,h-2*r) for r in rs]
            assert min(vals) == max(n,h)
            assert max(vals) == exponent(n,0,h//2,h%2)
            assert all(a <= b for a,b in zip(vals,vals[1:]))
    return checked, thresholds


def main():
    rng = random.Random(20261202)
    subspaces, distribution = verify_subspaces()
    reductions, moments, polarizations = verify_reductions(rng)
    cliffords, clifford_moments = verify_cliffords(rng)
    exponent_cases, thresholds = verify_exponents()
    report = {
        'status': 'PASS', 'seed': 20261202,
        'arithmetic': 'Gaussian integer pairs and rational fractions; no floating point',
        'all_subspaces_GF2_dimensions_2_4_6': subspaces,
        'subspace_type_counts': distribution,
        'canonical_rectangular_reduction_cases': reductions,
        'individual_exact_Pauli_moment_comparisons': moments,
        'full_matrix_polarization_checks': polarizations,
        'random_Clifford_conjugation_cases': cliffords,
        'Clifford_moment_comparisons': clifford_moments,
        'rational_exponent_cases': exponent_cases,
        'integer_threshold_cases': thresholds,
        'scope': 'Finite identity and boundary checks, not a proof of asymptotic optimality or a fast-MM implementation.'
    }
    path = Path(__file__).resolve().parents[1]/'verification'/'checks.json'
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
