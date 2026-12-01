#!/usr/bin/env python3
"""Exact finite checks for the local bosonic probability reduction (Python 3)."""

from fractions import Fraction
from itertools import permutations, product
from math import prod
from random import Random


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def multiply(left, right):
    return [[sum(a * b for a, b in zip(row, column)) for column in zip(*right)]
            for row in left]


def permanent(matrix):
    n = len(matrix)
    return sum(prod(matrix[i][j] for i, j in enumerate(sigma))
               for sigma in permutations(range(n)))


def convolve(a, b, degree):
    return [sum(a[j] * b[k-j] for j in range(k+1)) for k in range(degree+1)]


def series_permanent(entries, degree):
    n = len(entries)
    total = [0] * (degree + 1)
    for sigma in permutations(range(n)):
        term = [1] + [0] * degree
        for i, j in enumerate(sigma):
            term = convolve(term, entries[i][j], degree)
        total = [a + b for a, b in zip(total, term)]
    return total


def check_case(x):
    n = len(x)
    size = 2*n
    cutoff = 2*n + 2
    skew = [[0]*size for _ in range(size)]
    for i, j in product(range(n), repeat=2):
        skew[n+i][j] = x[i][j]
        skew[j][n+i] = -x[i][j]

    # U(t) = I + 2 sum_{k>=1} (t K)^k. Get the off-diagonal block.
    power = identity(size)
    entries = [[[0]*(cutoff+1) for _ in range(n)] for _ in range(n)]
    for k in range(1, cutoff+1):
        power = multiply(power, skew)
        for i, j in product(range(n), repeat=2):
            entries[i][j][k] = 2*power[n+i][j]
    amplitude = series_permanent(entries, cutoff)
    probability = convolve(amplitude, amplitude, cutoff)
    target = permanent(x)
    assert all(v == 0 for v in amplitude[:n]) and amplitude[n] == 2**n*target
    assert all(v == 0 for v in probability[:2*n])
    assert probability[2*n] == 4**n*target**2 and probability[2*n+1] == 0

    # Check the next coefficient using the permanent differential at X.
    cubic = multiply(multiply(x, list(zip(*x))), x)
    derivative = 0
    for i, j in product(range(n), repeat=2):
        minor = [[x[r][c] for c in range(n) if c != j]
                 for r in range(n) if r != i]
        derivative += cubic[i][j] * permanent(minor)
    assert amplitude[n+2] == -(2**n)*derivative
    assert probability[2*n+2] == -(2*4**n)*target*derivative

    # Recover per(X) as the top coefficient of the square root at I.
    shifted = [[[int(i == j), x[i][j]] + [0]*(n-1) for j in range(n)]
               for i in range(n)]
    p = series_permanent(shifted, n)
    q = convolve(p, p, n)
    root = [Fraction(1)]
    for k in range(1, n+1):
        known_terms = sum(root[j]*root[k-j] for j in range(1, k))
        root.append(Fraction(q[k] - known_terms, 2))
    assert root == p and root[n] == target


def main():
    cases = [[[v]] for v in (-1, 0, 1)]
    for entries in product((-1, 0, 1), repeat=4):
        cases.append([list(entries[:2]), list(entries[2:])])
    generator = Random(1729)
    for n in (3, 4):
        cases.append(identity(n))
        cases.append([[1]*n for _ in range(n)])
        for _ in range(10):
            cases.append([[generator.randrange(-3, 4) for _ in range(n)] for _ in range(n)])
    for x in cases:
        check_case(x)
    print(f"PASS: {len(cases)} exact matrix cases, dimensions 1 through 4.")


if __name__ == "__main__":
    main()
