#!/usr/bin/env python3
"""Exact rational certificates for the cyclic-demand optimization.

This is a certificate checker, not an optimizer.  Input numbers are integers
or rational strings.  Positive semidefiniteness is checked by exact rational
Schur complements.  Only the optional decimal display uses floating point.

Run from the archive root:
  python3 code/check_cycle_certificate.py verification/square_certificate.json
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sympy as sp


def psd(matrix):
    """An exact LDL congruence test, also valid for singular PSD matrices."""
    a = [[Q(x) for x in row] for row in matrix]
    n = len(a)
    if any(len(row) != n for row in a):
        return False
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(n)):
        return False
    for k in range(n):
        pivot = a[k][k]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(a[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            for j in range(i, n):
                a[i][j] -= a[i][k] * a[k][j] / pivot
                a[j][i] = a[i][j]
    return True


def lap_add(matrix, i, j, weight):
    matrix[i][i] += weight
    matrix[j][j] += weight
    matrix[i][j] -= weight
    matrix[j][i] -= weight


def check(data):
    b = [Q(x) for x in data['source_exponents']]
    n = len(b)
    assert n >= 3 and all(x > 0 for x in b)
    xy = [[Q(x) for x in row] for row in data['points']]
    assert len(xy) == n and len({len(row) for row in xy}) == 1
    demands = [(int(i), int(j), Q(a)) for i, j, a in data['demands']]
    assert demands and all(0 <= i < j < n and a > 0 for i, j, a in demands)
    assert len({(i,j) for i,j,a in demands}) == len(demands)
    mu = [Q(x) for x in data['edge_dual']]
    lam = [Q(x) for x in data['demand_dual']]
    assert len(mu) == n and all(x >= 0 for x in mu)
    assert len(lam) == len(demands) and all(x > 0 for x in lam)
    def d2(i, j):
        return sum((x-y)**2 for x, y in zip(xy[i], xy[j]))
    assert all(d2(i, (i+1)%n) <= 1/b[i]**2 for i in range(n))
    m = [[Q(0) for _ in range(n)] for _ in range(n)]
    for i, weight in enumerate(mu):
        lap_add(m, i, (i+1)%n, weight)
    for (i,j,a), weight in zip(demands, lam):
        lap_add(m, i, j, -weight)
    assert psd(m), 'The dual Laplacian difference is not PSD.'
    lower = sum(sp.Rational(a.numerator,a.denominator)*sp.sqrt(sp.Rational(d2(i,j).numerator,d2(i,j).denominator)) for i,j,a in demands)
    upper = sum(mu[i]/b[i]**2 for i in range(n)) + sum(a*a/(4*l) for (_,_,a),l in zip(demands,lam))
    upper_sym = sp.Rational(upper.numerator,upper.denominator)
    return {
        'certificate_valid': True,
        'arithmetic': 'Exact rational feasibility and PSD; symbolic primal value',
        'parties': n,
        'lower_exact': str(sp.simplify(lower)),
        'upper_exact': str(upper),
        'lower_decimal': str(sp.N(lower, 35)),
        'upper_decimal': str(sp.N(upper_sym, 35)),
        'gap_decimal': str(sp.N(upper_sym-lower, 12)),
        'scope': 'A certificate for the finite geometric constant C; not a numerical proof of the tensor inputs.'
    }


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate', type=Path)
    p.add_argument('--output', type=Path)
    args = p.parse_args()
    result = check(json.loads(args.certificate.read_text()))
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(text)
    print(text, end='')
