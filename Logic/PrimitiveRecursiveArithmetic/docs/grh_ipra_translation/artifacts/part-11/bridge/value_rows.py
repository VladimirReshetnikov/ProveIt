#!/usr/bin/env python3
"""Verify the value-row determinant and support bounds using exact arithmetic.

Includes finite row-rank enumeration over Q and primitive planes over Q(sqrt(2)).
"""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import ceil, factorial, gcd, prod

from height_polygon import det


def row_rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i in sorted(basis):
            c = v[i]
            if c:
                v = [x - c * y for x, y in zip(v, basis[i])]
        pivot = next((i for i, x in enumerate(v) if x), None)
        if pivot is not None:
            basis[pivot] = [x / v[pivot] for x in v]
    return len(basis)


def generalized_weights(rows, weights):
    m, v = len(rows), len(rows[0])
    assert row_rank(rows) == v
    d = [sum(weights)] * (v + 1)
    for size in range(m + 1):
        for S in combinations(range(m), size):
            k = row_rank([rows[i] for i in S])
            remaining = sum(w for i, w in enumerate(weights) if i not in S)
            for h in range(1, v - k + 1):
                d[h] = min(d[h], remaining)
    return d[1:]


def leverage_relaxation(rows, weights, working):
    v = len(rows[0])
    frame = [[sum(t*r[i]*r[j] for r, t in zip(rows, working)) for j in range(v)]
             for i in range(v)]
    d = det(frame)
    adj = [[(-1)**(i+j) * det([row[:i]+row[i+1:] for k, row in enumerate(frame) if k != j])
            for j in range(v)] for i in range(v)]
    leverage = [Fraction(t*sum(r[i]*adj[i][j]*r[j] for i in range(v) for j in range(v)), d)
                for r, t in zip(rows, working)]
    assert all(0 <= x <= 1 for x in leverage) and sum(leverage) == v
    ordered = sorted((w/l, l) for w, l in zip(weights, leverage) if l)
    bounds = []
    for h in range(1, v+1):
        left, price = h, 0
        for rate, length in ordered:
            used = min(left, length)
            price += rate*used
            left -= used
            if not left:
                break
        assert left == 0
        bounds.append(price)
    return bounds


def branch_bound(d, n):
    return Fraction(prod(d[:n]), factorial(n))


# Pairs (a,b) represent a+b sqrt(2). Arithmetic stays in Z[sqrt(2)].
zero = (0, 0)
one = (1, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[0], -x[1]


def mul(x, y):
    return x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def norm(x):
    return x[0]**2 - 2*x[1]**2


def times(k, x):
    return k*x[0], k*x[1]


def dot(row, col):
    return reduce(add, (times(a, x) for a, x in zip(row, col)), zero)


def check_plane(rows, arch_weights, X, generalized):
    # X is integral with an identity minor, so its finite exterior norm is one.
    g = [a * reduce(gcd, row, 0)**2 for row, a in zip(rows, arch_weights)]
    columns = list(zip(*X))
    values = [[dot(row, col) for col in columns] for row in rows]
    determinants = []
    for a, b in combinations(range(len(rows)), 2):
        t = add(mul(values[a][0], values[b][1]), neg(mul(values[a][1], values[b][0])))
        if t != zero:
            determinants.append((a, b, t))
    minor_weight = sum(g[a] * g[b] for a, b, _ in determinants)
    gram_value = reduce(add, (times(arch_weights[a]*arch_weights[b], mul(t, t))
                              for a, b, t in determinants), zero)
    assert norm(gram_value) >= minor_weight**2
    assert minor_weight >= branch_bound(generalized, 2)


def ambient_threshold_bound(rows, prices, cutoffs, n):
    v = len(rows[0])
    assert min(prices) >= cutoffs[0] and row_rank(rows) == v
    bound = Fraction(cutoffs[0])**n
    for lower, next_price in zip(cutoffs, cutoffs[1:]):
        deficiency = v - row_rank([u for u, p in zip(rows, prices) if p >= next_price])
        bound *= Fraction(next_price, lower)**max(n-deficiency, 0)
    return bound


def test_column_orbits():
    # One local place and a rank-four Weyl module. Each h-column chooses
    # an increasing h-subset, and permutations of equal-height columns preserve the row.
    # Two height-one and two height-two columns give 4^2 * 6^2 = 576 ordered fillings.
    types = (list(combinations(range(4), 1)), list(combinations(range(4), 2)))
    groups = Counter((tuple(sorted((a,b))), tuple(sorted((c,d))))
                     for a,b,c,d in product(types[0], types[0], types[1], types[1]))
    for multisets, count in groups.items():
        sizes = [factorial(len(L)) // prod(factorial(t) for t in Counter(L).values())
                 for L in multisets]
        assert count == prod(sizes)
    assert sum(groups.values()) == 576
    # Grouped row prices (2,1,3) and two linearly independent chart columns.
    base_rows = [[1,0], [0,1], [1,1]]
    multiplicity = [2,1,3]
    repeated = [r for r, m in zip(base_rows, multiplicity) for _ in range(m)]
    ungrouped = sum(det([a,b]) != 0 for a,b in combinations(repeated,2))
    grouped = sum(multiplicity[i]*multiplicity[j] for i,j in combinations(range(3),2)
                  if det([base_rows[i],base_rows[j]]))
    assert ungrouped == grouped == 11
    print("576 ordered two-height Weyl fillings grouped into", len(groups),
          "orbits; weighted minor count agrees")


def main():
    test_column_orbits()
    rows0 = [[1, 0, 0], [0, 1, 0], [1, 1, 0], [0, 0, 1]]
    weights = generalized_weights(rows0, [1]*4)
    assert weights == [1, 3, 4] and ceil(branch_bound(weights, 2)) == 2
    print("codimension-one frame: d_h =", weights, "rank-two count >=", 2)

    rows = [[2, 0, 0], [0, 3, 0], [1, 1, 0], [0, 0, 1], [1, 1, -1], [2, 0, -2]]
    arch = [3, 1, 2, 1, 2, 3]
    g = [a * reduce(gcd, row, 0)**2 for row, a in zip(rows, arch)]
    d = generalized_weights(rows, g)
    thresholds = sorted(set(g))
    p = ambient_threshold_bound(rows, g, thresholds, 2)
    # Enumerate two-planes given by normals in a small box, checking the
    # threshold certificate against their largest actual independent pair price.
    total = 0
    for z in product(range(-3, 4), repeat=3):
        if not any(z):
            continue
        best = max(g[i]*g[j] for i, j in combinations(range(len(rows)), 2)
                   if det([rows[i], rows[j], list(z)]))
        assert best >= p
        total += 1
    print("ambient cutoffs certify basis price", p, "on", total, "rational charts")
    for working in ([1]*len(rows), arch, [3, 1, 4, 1, 5, 9]):
        relaxed = leverage_relaxation(rows, g, working)
        assert all(lo <= actual for lo, actual in zip(relaxed, d))
    print("three leverage relaxations verified against exact generalized weights")
    trials = 0
    for i, j in combinations(range(3), 2):
        k = next(k for k in range(3) if k not in (i, j))
        for a, b, c, e in product(range(-2, 3), repeat=4):
            X = [None]*3
            X[i] = (one, zero)
            X[j] = (zero, one)
            X[k] = ((a, b), (c, e))
            check_plane(rows, arch, X, d)
            trials += 1
    print("integer rows, normalized archimedean and finite weights:", g)
    print("weighted generalized weights:", d, "rank-two bound:", branch_bound(d, 2))
    print("Q(sqrt(2)) plane charts passed:", trials)
    print("all exact checks passed")


if __name__ == "__main__":
    main()
