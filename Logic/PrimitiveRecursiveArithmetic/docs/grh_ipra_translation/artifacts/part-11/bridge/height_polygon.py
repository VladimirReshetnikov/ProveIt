#!/usr/bin/env python3
"""Exact rank minima and the lower height polygon for small integral Gram matrices over Q.

Finite gauges are identity. No floating point or external libraries are used.
The enumeration discards nonprimitive exterior coordinates and checks decomposability.
"""
from functools import reduce
from itertools import combinations, product
from math import gcd, isqrt


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * a * det([row[:j] + row[j + 1:] for row in rows[1:]])
               for j, a in enumerate(rows[0]) if a)


def compound(gram, rank):
    bases = list(combinations(range(len(gram)), rank))
    table = [[det([[gram[i][j] for j in J] for i in I]) for J in bases] for I in bases]
    return bases, table


def decomposable(coords, bases, v, rank):
    if rank in (0, 1, v - 1, v):
        return True
    pivot_index = next(j for j, entry in enumerate(coords) if entry)
    pivot = bases[pivot_index]
    value = dict(zip(bases, coords))
    p = value[pivot]
    cols = [[0] * rank for _ in range(v)]
    for j, i in enumerate(pivot):
        cols[i][j] = p
    for i in set(range(v)) - set(pivot):
        for j in range(rank):
            indices = pivot[:j] + (i,) + pivot[j + 1:]
            inversions = sum(x > y for x, y in combinations(indices, 2))
            cols[i][j] = (-1)**inversions * value[tuple(sorted(indices))]
    return all(det([cols[i] for i in I]) == p**(rank - 1) * value[I] for I in bases)


def minimum(gram, rank):
    v = len(gram)
    bases, form = compound(gram, rank)
    size = len(bases)
    cap = min(form[i][i] for i in range(size))
    den = det(form)
    if den <= 0:
        raise ValueError("expected positive definite compound")
    bounds = []
    for i in range(size):
        deleted = [row[:i] + row[i + 1:] for j, row in enumerate(form) if j != i]
        bounds.append(isqrt(cap * det(deleted) // den))
    best, witness = cap, None
    accepted = 0
    for z in product(*(range(-b, b + 1) for b in bounds)):
        if next((x for x in z if x), 0) <= 0 or reduce(gcd, z, 0) != 1:
            continue
        if not decomposable(z, bases, v, rank):
            continue
        accepted += 1
        price = sum(z[i] * form[i][j] * z[j] for i in range(size) for j in range(size))
        if price <= best:
            best, witness = price, z
    assert witness is not None
    return best, witness, accepted


def polygon_vertices(prices):
    vertices = []
    for k, price in enumerate(prices):
        while len(vertices) >= 2:
            i, j = vertices[-2:]
            # Skip the middle vertex if its log height is on or above the chord.
            if prices[j]**(k-i) < prices[i]**(k-j) * price**(j-i):
                break
            vertices.pop()
        vertices.append(k)
    return vertices


def differences(gram):
    return [minimum(gram, r) for r in range(len(gram) + 1)]


def transform(gram, T):
    return [[sum(T[k][i] * gram[k][l] * T[l][j]
                 for k in range(len(T)) for l in range(len(T)))
             for j in range(len(T))] for i in range(len(T))]


def main():
    gram = [[2, 1, 0], [1, 2, 0], [0, 0, 1]]
    results = differences(gram)
    prices = [x[0] for x in results]
    assert prices == [1, 1, 2, 3]
    assert polygon_vertices(prices) == [0, 1, 3]
    print("rank  base_min_squared_price  primitive_Pluecker_witness")
    for rank, (price, z, _) in enumerate(results):
        print(rank, price, z)
    print("lower polygon vertices", polygon_vertices(prices))
    print("universal price at rank 2 is at least sqrt(3) by the lower polygon")

    checked = 0
    for i, j in product(range(-3, 4), repeat=2):
        change = [[1, i, 0], [0, 1, j], [0, 0, 1]]
        data = transform(gram, change)
        assert [x[0] for x in differences(data)] == prices
        checked += 1
    print("unimodular frame comparisons:", checked)

    # Nondecomposable bivector e1^e2+e3^e4, over Q, and the minors of a nonscalar chart.
    bases = list(combinations(range(4), 2))
    assert not decomposable([1, 0, 0, 0, 0, 1], bases, 4, 2)
    rows = [[2, -2], [3, 1], [0, 4], [-1, 2]]
    z = [det([rows[i] for i in I]) for I in bases]
    assert decomposable(z, bases, 4, 2) and decomposable(tuple(-a for a in z), bases, 4, 2)
    gram4 = [[2, 1, 0, 0], [1, 2, 0, 0], [0, 0, 2, 1], [0, 0, 1, 2]]
    p4 = [x[0] for x in differences(gram4)]
    assert p4 == [1, 2, 3, 6, 9] and polygon_vertices(p4) == [0, 4]
    print("rank-four Gram minima:", p4, "polygon vertices:", polygon_vertices(p4))
    print("all exact checks passed")


if __name__ == "__main__":
    main()
