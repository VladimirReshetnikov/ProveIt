#!/usr/bin/env python3
"""Enumerate affine permutation pairs and check the quintic prime example.

Run with Python 3.8 or newer. Only the Python standard library is required.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt


def cycle_type(permutation):
    """Return the sorted tuple of cycle lengths, checking bijectivity."""
    size = len(permutation)
    assert sorted(permutation) == list(range(size))
    seen = set()
    lengths = []
    for start in range(size):
        if start in seen:
            continue
        state = start
        length = 0
        while state not in seen:
            seen.add(state)
            length += 1
            state = permutation[state]
        assert state == start
        lengths.append(length)
    return tuple(sorted(lengths))


def affine_check(p, dimension, *, twist=False):
    """Build both actions separately and compare their cycles element by element."""
    vectors = list(product(range(p), repeat=dimension))
    points = list(product(vectors, range(p)))
    labels = {point: label for label, point in enumerate(points)}
    if twist:
        assert (p, dimension) == (2, 1)

    def cycles(u, v, slope, intercept):
        perm = []
        for x, z in points:
            next_x = tuple((x_i + u_i) % p for x_i, u_i in zip(x, u))
            shift = sum(v_i * x_i for v_i, x_i in zip(v, x))
            next_z = (slope * z + shift + intercept) % p
            perm.append(labels[(next_x, next_z)])
        return cycle_type(perm)

    totals = Counter()
    for u, v, slope in product(vectors, vectors, range(1, p)):
        v_right = ((v[0] + u[0]) % 2,) if twist else v
        left_types = [cycles(u, v, slope, t) for t in range(p)]
        right_types = [cycles(u, v_right, slope, s) for s in range(p)]
        for left, right in product(left_types, right_types):
            totals["pairs"] += 1
            totals["fixed"] += left.count(1) != right.count(1)
            totals["type"] += left != right
    degree = len(points)
    order = degree * degree * (p - 1)
    assert totals["pairs"] == order
    assert totals["fixed"] == 2 * (p - 1)
    if twist:
        assert totals["type"] == 10
    else:
        assert totals["fixed"] == totals["type"]
    return degree, order, totals["fixed"], totals["type"]


def quintic_check():
    """Count the roots of x^5-2 and x^5-3 at each unramified prime through 41."""
    first_difference = None
    for prime in range(2, 42):
        if prime in (2, 3, 5):
            continue
        if any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
            continue
        roots = [
            [x for x in range(prime) if pow(x, 5, prime) == radicand % prime]
            for radicand in (2, 3)
        ]
        print(f"{prime:>3}  {len(roots[0]):>3}  {len(roots[1]):>3}")
        if len(roots[0]) != len(roots[1]) and first_difference is None:
            first_difference = (prime, roots)
    assert first_difference == (41, [[], [11, 12, 28, 34, 38]])
    print("First distinguishing unramified prime: 41")
    print("Roots modulo 41: x^5-2 has none; x^5-3 has 11, 12, 28, 34, 38.")


def main():
    print("Affine pairs; exhaustive enumeration of all parameter tuples")
    print("p   r   degree  group_order  fixed_disagree  type_disagree  density")
    for p, dimension in ((2, 0), (3, 0), (2, 1), (5, 0), (2, 2),
                         (3, 1), (2, 3), (5, 1), (3, 2)):
        degree, order, fixed, different = affine_check(p, dimension)
        print(f"{p:<3} {dimension:<3} {degree:>6} {order:>12} {fixed:>15}"
              f" {different:>14}  {Fraction(different, order)}")
    degree, order, fixed, different = affine_check(2, 1, twist=True)
    print()
    print("Quartic example with quotient twist (u,v) -> (u,v+u)")
    print(f"Fixed-count disagreement: {fixed}/{order} = {Fraction(fixed, order)}")
    print(f"Cycle-type disagreement: {different}/{order} = {Fraction(different, order)}")
    print()
    print("Quintic fields: unramified prime and counts for x^5-2, x^5-3")
    print("  p    2    3")
    quintic_check()


if __name__ == "__main__":
    main()
