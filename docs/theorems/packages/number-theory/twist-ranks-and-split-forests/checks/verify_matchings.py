#!/usr/bin/env python3
"""Exact finite checks for the perfect-matching rank law. Python 3.8+, standard library.

This compares a parity-code enumeration with a separate permutation enumeration.
It checks the combinatorial reduction, not the Goldfeld or circuit assumptions.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial, prod


def edge_bit(i, j, n):
    return 1 << (n * i + j)


def parity_code(n):
    """All row-major n by n binary matrices with odd row and column sums."""
    rows = [sum(edge_bit(i, j, n) for j in range(n)) for i in range(n)]
    columns = [sum(edge_bit(i, j, n) for i in range(n)) for j in range(n)]
    for free in range(1 << ((n - 1) ** 2)):
        matrix = 0
        for i in range(n - 1):
            for j in range(n - 1):
                if (free >> (i * (n - 1) + j)) & 1:
                    matrix |= edge_bit(i, j, n)
        for i in range(n - 1):
            if bin(matrix & rows[i]).count('1') % 2 == 0:
                matrix |= edge_bit(i, n - 1, n)
        for j in range(n):
            if bin(matrix & columns[j]).count('1') % 2 == 0:
                matrix |= edge_bit(n - 1, j, n)
        assert all(bin(matrix & line).count('1') % 2 for line in rows + columns)
        yield matrix


def permutation_matrices(n):
    for p in permutations(range(n)):
        yield sum(edge_bit(i, j, n) for i, j in enumerate(p))


def rank_of_product(word, allowed, full):
    # Factors corresponding to forbidden edges are included twice.
    return bin(word).count('1') + bin(word & (full ^ allowed)).count('1')


def verify(n):
    full = (1 << (n * n)) - 1
    code = list(parity_code(n))
    matches = list(permutation_matrices(n))
    assert len(set(code)) == len(code) == 2 ** ((n - 1) ** 2)
    assert set(matches) == {word for word in code if bin(word).count('1') == n}
    graphs = range(full + 1) if n < 4 else [
        0, full, matches[0], full ^ matches[0], 0x2eea, 0xf148, 0xbcc9]
    for graph in graphs:
        observed = sum(rank_of_product(word, graph, full) == n for word in code)
        expected = sum((word & graph) == word for word in matches)
        assert observed == expected
    weights = [(-1) ** t * (3 * t + 1) for t in range(n * n)]

    def monomial(word):
        return prod(x for t, x in enumerate(weights) if (word >> t) & 1)

    density_evaluation = Fraction(
        sum(monomial(word) for word in code if bin(word).count('1') == n), len(code))
    determinant_free_sum = sum(monomial(word) for word in matches)
    assert density_evaluation * len(code) == determinant_free_sum
    probability = Fraction(factorial(n), len(code))
    print(f'n={n}: {len(code)} codewords, {len(graphs)} graphs, '
          f'Pr(minimum total rank)={probability}')
    if n == 3:
        print('n=3 full rank-weight counts:', sorted(Counter(
            bin(word).count('1') for word in code).items()))


if __name__ == '__main__':
    for size in range(1, 5):
        verify(size)
