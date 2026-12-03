#!/usr/bin/env python3
"""Independent finite checks of the matching reduction.

Permanents here use literal permutation enumeration, independently of the
subset dynamic program in verify_reduction.py. All arithmetic is rational.
These checks are finite examples, not a proof of the general lower bound.
"""
import argparse
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
import json


def permanent(a):
    total = F(0)
    for p in permutations(range(len(a))):
        term = F(1)
        for i, j in enumerate(p):
            term *= a[i][j]
        total += term
    return total


def marginal(a, i, j):
    total = F(0)
    selected = F(0)
    for p in permutations(range(len(a))):
        term = F(1)
        for k, l in enumerate(p):
            term *= a[k][l]
        total += term
        if p[i] == j:
            selected += term
    return selected / total


def direction(x, z, odd=False):
    # The n=1 balanced matrix is written independently, without an import.
    c = [[x, F(0), -x], [F(0), z, -z], [-x, -z, x + z]]
    size = 7 if odd else 6
    d = [[F(0) for _ in range(size)] for _ in range(size)]
    for i in range(3):
        for j in range(3):
            d[i][j + 3] = c[i][j]
            d[j + 3][i] = c[i][j]
    return d


def permuted(a, i, j):
    # First two labels become i,j; simultaneously relabel both axes.
    p = [i, j] + [k for k in range(len(a)) if k not in (i, j)]
    return [[a[p[k]][p[l]] for l in range(len(a))]
            for k in range(len(a))]


def derivative_permanent(b, d, t):
    n = len(b)
    value = F(0)
    for p in permutations(range(n)):
        for k in range(n):
            term = d[k][p[k]]
            for i in range(n):
                if i != k:
                    term *= b[i][p[i]] + t * d[i][p[i]]
            value += term
    return value


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    checks = {'permutation_relabelings': 0,
              'nonuniform_base_log_derivatives': 0,
              'explicit_small_gadget_values': 0,
              'positive_probability_inputs': 0}
    for odd in (False, True):
        n = 7 if odd else 6
        e = direction(F(2), F(-1), odd)
        b = [[F(1, n) + F(1, 1000) * e[i][j]
              for j in range(n)] for i in range(n)]
        assert all(sum(row) == 1 for row in b)
        assert all(b[i][i] == F(1, n) for i in range(n))
        assert all(v > 0 for row in b for v in row)
        d = direction(F(-1), F(2), odd)
        for t in (F(0), F(1, 2000)):
            a = [[b[i][j] + t * d[i][j] for j in range(n)]
                 for i in range(n)]
            assert all(v > 0 for row in a for v in row)
            assert all(sum(row) == 1 for row in a)
            assert all(a[i][i] == F(1, n) for i in range(n))
            checks['positive_probability_inputs'] += 1
            rhs = F(0)
            for i in range(n):
                for j in range(n):
                    if i == j or not d[i][j]:
                        continue
                    mu = marginal(a, i, j)
                    from_single = marginal(permuted(a, i, j), 0, 1)
                    assert from_single == mu
                    checks['permutation_relabelings'] += 1
                    rhs += d[i][j] * from_single / a[i][j]
            lhs = derivative_permanent(b, d, t) / permanent(a)
            assert lhs == rhs
            checks['nonuniform_base_log_derivatives'] += 1
    for x in (F(-2), F(1, 3), F(3)):
        for z in (F(-2), F(0), F(1), F(2)):
            c = [[x, F(0), -x], [F(0), z, -z], [-x, -z, x + z]]
            assert permanent(c) == 2*x*x*z + 2*x*z*z
            assert permanent(direction(x, z)) == (2*x*x*z + 2*x*z*z)**2
            checks['explicit_small_gadget_values'] += 1
    report = {'status': 'all independent exact checks passed',
              'method': 'literal permutation enumeration; fractions.Fraction',
              'scope': 'finite checks of identities and positive inputs only',
              'checks': checks}
    text = json.dumps(report, indent=2)
    if args.output:
        args.output.write_text(text + '\n')
    print(text)


if __name__ == '__main__':
    main()
