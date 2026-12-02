#!/usr/bin/env python3
"""Finite exact minimization of the integer product-variance score.

Input matrices have rational entries and must be symmetric positive definite.
This deliberately elementary enumeration is for small examples. It makes no
polynomial-time claim. Rows are canonicalized under signs and permutations.

The finite bound is proved in the accompanying paper. If L=1/tr(S^{-1}) and
P=product_i S_ii, every row of a unimodular competitor with score <=P satisfies
||row||_2^2 <= P/L^n. Since the identity has score P, this finite set contains
every global minimizer. L <= lambda_min(S) follows from the eigenvalues.

Example:
    python3 exact_integer_basis.py '[["1","1"],["1","5"]]'
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import reduce
from itertools import combinations, product
from math import gcd, isqrt, prod
import json


def rational_matrix(values):
    return [[Fraction(x) for x in row] for row in values]


def determinant(matrix):
    a = rational_matrix(matrix)
    n = len(a)
    result = Fraction(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            result = -result
        d = a[j][j]
        result *= d
        for i in range(j + 1, n):
            c = a[i][j] / d
            for k in range(j + 1, n):
                a[i][k] -= c * a[j][k]
            a[i][j] = Fraction(0)
    return result


def inverse(matrix):
    n = len(matrix)
    a = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            raise ValueError("Singular matrix")
        a[j], a[pivot] = a[pivot], a[j]
        d = a[j][j]
        a[j] = [x / d for x in a[j]]
        for i in range(n):
            if i != j:
                c = a[i][j]
                a[i] = [x - c * y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def transpose(a):
    return [list(row) for row in zip(*a)]


def matmul(a, b):
    bt = transpose(b)
    return [[sum(x * y for x, y in zip(row, col)) for col in bt] for row in a]


def congruence(a, s):
    return matmul(matmul(a, s), transpose(a))


def quadratic_form(s, row):
    return sum(row[i] * s[i][j] * row[j]
               for i in range(len(row)) for j in range(len(row)))


def score(s, rows):
    return prod(quadratic_form(s, row) for row in rows)


def canonical_basis(rows):
    answer = []
    for row in rows:
        row = tuple(int(x) for x in row)
        first = next((x for x in row if x), 0)
        if not first:
            raise ValueError("Zero basis row")
        answer.append(row if first > 0 else tuple(-x for x in row))
    return tuple(sorted(answer))


def exact_minimizers(values, max_cube_points=2_000_000, max_combinations=5_000_000):
    """Return all global minimizers, modulo row signs/permutations.

    Resource guards produce an explicit failure instead of silently truncating
    the mathematically complete enumeration. Increase them for larger inputs.
    """
    s = rational_matrix(values)
    n = len(s)
    if not n or any(len(row) != n for row in s):
        raise ValueError("Input must be a nonempty square matrix")
    if any(s[i][j] != s[j][i] for i in range(n) for j in range(n)):
        raise ValueError("Input must be symmetric")
    for k in range(1, n + 1):
        if determinant([row[:k] for row in s[:k]]) <= 0:
            raise ValueError("Input is not positive definite")

    sinv = inverse(s)
    lower = 1 / sum(sinv[i][i] for i in range(n))
    identity_score = prod(s[i][i] for i in range(n))
    squared_radius = identity_score / lower ** n
    radius = isqrt(squared_radius.numerator // squared_radius.denominator)
    cube_points = (2 * radius + 1) ** n
    if cube_points > max_cube_points:
        raise RuntimeError(f"Complete row cube has {cube_points} points; resource guard is {max_cube_points}")

    rows = []
    for row in product(range(-radius, radius + 1), repeat=n):
        if sum(x * x for x in row) > squared_radius:
            continue
        first = next((x for x in row if x), 0)
        if first <= 0 or reduce(gcd, map(abs, row), 0) != 1:
            continue
        rows.append(row)
    rows.sort()
    count = 1
    for j in range(n):
        count = count * (len(rows) - j) // (j + 1)
    if count > max_combinations:
        raise RuntimeError(f"Complete basis enumeration has {count} combinations; resource guard is {max_combinations}")

    best = identity_score
    winners = []
    admissible = 0
    row_values = {row: quadratic_form(s, row) for row in rows}
    for candidate in combinations(rows, n):
        value = prod(row_values[row] for row in candidate)
        if value > best:
            continue
        if abs(determinant(candidate)) != 1:
            continue
        admissible += 1
        if value < best:
            best = value
            winners = []
        winners.append(candidate)
    return {
        "dimension": n,
        "covariance": [[str(x) for x in row] for row in s],
        "eigenvalue_lower_bound": str(lower),
        "squared_row_radius_bound": str(squared_radius),
        "cube_points": cube_points,
        "canonical_candidate_rows": len(rows),
        "basis_combinations": count,
        "competitive_unimodular_bases_examined": admissible,
        "identity_score": str(identity_score),
        "minimum_score": str(best),
        "minimizers": [[list(row) for row in basis] for basis in winners],
        "enumeration_complete": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix", help="JSON matrix; use strings for rational entries")
    args = parser.parse_args()
    print(json.dumps(exact_minimizers(json.loads(args.matrix)), indent=2))


if __name__ == "__main__":
    main()
