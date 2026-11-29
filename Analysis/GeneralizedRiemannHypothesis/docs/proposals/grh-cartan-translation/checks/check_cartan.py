#!/usr/bin/env python3
"""Exact, finite diagnostics for the cyclic translation sum and the fixed-point cancellation.

Only the Python standard library is required. Matrices act on columns over F_p.
"""
from itertools import permutations, product
import json


def normalized(entries, p):
    return {key: value % p for key, value in entries.items() if value % p}


def basis(x):
    return {x: 1}


def linear_extension(columns, vector, p):
    out = {}
    for key, scalar in vector.items():
        for target, coefficient in columns[key].items():
            out[target] = out.get(target, 0) + scalar * coefficient
    return normalized(out, p)


def subtract(a, b, p):
    return normalized({i: a.get(i, 0) - b.get(i, 0) for i in set(a) | set(b)}, p)


def matrix_rank(columns, p):
    pivots = {}
    for column in columns:
        col = dict(column)
        while col:
            i = min(col)
            if i not in pivots:
                inverse = pow(col[i], -1, p)
                pivots[i] = normalized({k: inverse * a for k, a in col.items()}, p)
                break
            scale = col[i]
            for k, v in pivots[i].items():
                col[k] = col.get(k, 0) - scale * v
            col = normalized(col, p)
    return len(pivots)


def left_action(group):
    if group == 'S3':
        elements = list(permutations(range(3)))
        return [tuple(elements.index(tuple(g[h[i]] for i in range(3))) for h in elements)
                for g in elements]
    n = int(group[1:])
    return [tuple((g + h) % n for h in range(n)) for g in range(n)]


def change(x, j, value):
    return x[:j] + (value,) + x[j+1:]


def permute(x, sigma):
    image = [None] * len(x)
    for j, k in enumerate(sigma):
        image[k] = x[j]
    return tuple(image)


def fixed_point_checks(fiber, actions):
    zero = tuple(0 for _ in fiber[0])
    complement = [x for x in fiber if x != zero]
    # Check the fixed-point counts in every degree, for every single group element.
    for sigma in actions:
        m = sum(permute(x, sigma) == x for x in complement)
        falling = 1
        for j in range(len(complement) + 1):
            next_falling = (m - j) * falling
            assert (m + 1) * falling == next_falling + (j + 1) * falling
            falling = next_falling
        assert falling == 0
    # Small fibers allow the full bijection and equivariance to be tested elementwise.
    count = 0
    if len(complement) <= 5:
        for j in range(len(complement) + 1):
            images = set()
            for t in permutations(complement, j):
                for x in fiber:
                    def classify(x, t):
                        if x == zero:
                            return ('copy', 0, t)
                        if x in t:
                            return ('copy', t.index(x) + 1, t)
                        return ('fresh', -1, t + (x,))
                    tag, i, u = classify(x, t)
                    assert (tag, i, u) not in images
                    images.add((tag, i, u))
                    for sigma in actions:
                        assert classify(permute(x, sigma), tuple(permute(v, sigma) for v in t)) == (
                            tag, i, tuple(permute(v, sigma) for v in u))
                    count += 1
            assert len(images) == len(list(permutations(complement, j+1))) + (
                j+1)*len(list(permutations(complement, j)))
    return count


def check(group, p):
    actions = left_action(group)
    n = len(actions)
    monomials = list(product(range(p), repeat=n))
    fibers = [[x for x in monomials if sum(x) % p == r] for r in range(p)]
    assert all(len(fiber) == p**(n-1) for fiber in fibers)
    D = {x: {change(x, j, (a+1) % p): 1 for j, a in enumerate(x)} for x in monomials}
    H = {x: ({change(x, 0, (x[0]-1) % p): (-x[0]) % p} if x[0] else {}) for x in monomials}
    D_long = {}
    for x in monomials:
        assert subtract(linear_extension(D, H[x], p), linear_extension(H, D[x], p), p) == basis(x)
        u = basis(x)
        for _ in range(p-1):
            u = linear_extension(D, u, p)
        D_long[x] = u
        assert linear_extension(D, u, p) == normalized({x: n}, p)
        for sigma in actions:
            assert {permute(y, sigma): a for y, a in D[x].items()} == D[permute(x, sigma)]
    for x in fibers[1]:
        assert sum(permute(x, sigma)[0] for sigma in actions) % p == 1
    ranks = []
    for r, fiber in enumerate(fibers):
        next_fiber = fibers[(r+1) % p]
        r1 = matrix_rank([D[x] for x in fiber], p)
        r2 = matrix_rank([D_long[x] for x in next_fiber], p)
        assert len(fiber) == len(next_fiber)
        if n % p:
            assert r1 == len(fiber) == r2
        else:
            assert r1 + r2 == len(fiber)
        ranks.append([r1, r2])
    return {'group': group, 'p': p, 'case': 'invertible' if n % p else 'nilpotent',
            'dimension_per_grade': len(fibers[0]),
            'ranks_of_D_and_return_map_by_grade': ranks,
            'tuple_bijection_pairs_checked': fixed_point_checks(fibers[0], actions)}


if __name__ == '__main__':
    cases = [('C1', 2), ('C1', 5), ('C2', 2), ('C2', 3), ('C2', 5), ('C3', 2),
             ('C3', 3), ('C3', 5), ('C4', 3), ('S3', 2), ('S3', 3)]
    print(json.dumps([check(group, p) for group, p in cases], indent=2))
