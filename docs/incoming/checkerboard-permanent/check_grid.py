#!/usr/bin/env python3
"""Exact finite checks of the signed matching grid identities (Python 3).

The polynomial h(G) gives an edge of a matching weight -1 and an unmatched
vertex its specified local weight. All polynomial evaluations use integers.
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial


def signed_matching(weights, edges, deleted=()):
    neighbors = [0] * len(weights)
    for u, v in edges:
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u

    @lru_cache(maxsize=None)
    def solve(mask):
        if not mask:
            return 1
        low = mask & -mask
        u = low.bit_length() - 1
        rest = mask ^ low
        total = weights[u] * solve(rest)
        available = neighbors[u] & rest
        while available:
            other = available & -available
            total -= solve(rest ^ other)
            available ^= other
        return total

    full = (1 << len(weights)) - 1
    return solve(full ^ sum(1 << v for v in deleted))


def same(left, right, description):
    if left != right:
        raise AssertionError(f"{description}: computed {left}, expected {right}")


def check_paths():
    cases = 0
    for q in range(6):
        length = 2*q + 1
        edges = [(v, v+1) for v in range(length)]
        for x, y, remove_x, remove_y in product((-2, 0, 3), (0, 1, 5), (0, 1), (0, 1)):
            ends = [v for v, flag in ((0, remove_x), (length, remove_y)) if flag]
            short_ends = [v for v, flag in enumerate((remove_x, remove_y)) if flag]
            value = signed_matching([x] + [0]*(2*q) + [y], edges, ends)
            expected = (-1)**q * signed_matching([x, y], [(0, 1)], short_ends)
            same(value, expected, f"path length {length}, weights {(x,y)}, deleted {ends}")
            cases += 1
    print(f"odd-path replacement: verified {cases} signed evaluations")


def check_subdivision():
    for n in (3, 4):
        edges = list(combinations(range(n), 2))
        subdivided = []
        for i, (u, v) in enumerate(edges, n):
            subdivided.extend(((u, i), (i, v)))
        for x in product((0, 1), repeat=n):
            weights = [weight + n-1 for weight in x] + [1]*len(edges)
            same(signed_matching(weights, subdivided), signed_matching(x, edges),
                 f"subdivision of K{n}, weights {x}")
        # Both sides are multilinear in x, hence the {0,1} cube suffices.
        print(f"subdivision of K{n}: verified all {2**n} Boolean evaluations")


def check_box(side, sites, exhaustive):
    """x_s + ambient degree at marked even-even sites, z at other black sites."""
    points = list(product(range(side), repeat=2))
    lookup = {p: i for i, p in enumerate(points)}
    edges = [
        (lookup[(a, b)], lookup[(a+da, b+db)])
        for a, b in points for da, db in ((0, 1), (1, 0))
        if (a+da, b+db) in lookup
    ]
    selected = [lookup[p] for p in sites]
    degrees = [0]*len(points)
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
    unselected = [lookup[p] for p in points if sum(p) % 2 == 0 and lookup[p] not in selected]
    d = len(unselected)
    coarse = [(i, j) for i, j in combinations(range(len(sites)), 2)
              if (abs(sites[i][0]-sites[j][0]), abs(sites[i][1]-sites[j][1]))
              in ((0, 2), (2, 0))]
    assignments = (product((0, 1), repeat=len(selected)) if exhaustive
                   else [tuple((3*i+2) % 9 - 3 for i in range(len(selected)))])
    count = 0
    for x in assignments:
        weights = [1]*len(points)
        for u, weight in zip(selected, x):
            weights[u] = weight + degrees[u]
        # d variables are all set to z; degree at most d. The d-th finite
        # difference at zero is d! times the coefficient of z^d.
        difference = 0
        for z in range(d+1):
            for u in unselected:
                weights[u] = z
            difference += (-1)**(d-z) * comb(d, z) * signed_matching(weights, edges)
        same(difference, factorial(d) * signed_matching(x, coarse),
             f"{side}x{side} box, sites {sites}, weights {x}")
        count += 1
    print(f"{side}x{side} one-color grid, {len(sites)} selected, degree {d}: "
          f"verified {count} evaluations")


def main():
    check_paths()
    check_subdivision()
    check_box(3, [], True)
    check_box(3, [(0, 0), (2, 2)], True)
    check_box(3, [(0, 0), (0, 2), (2, 0), (2, 2)], True)
    # Row and column 3 in the 4x4 box contain white sites one step beyond
    # the last row/column of even-even sites; these test boundary leaves.
    check_box(4, [(0, 2), (2, 0), (2, 2)], True)
    check_box(5, [(0, 0), (0, 2), (2, 2), (2, 4), (4, 2)], True)
    check_box(5, list(product((0, 2, 4), repeat=2)), False)


if __name__ == "__main__":
    main()
