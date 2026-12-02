#!/usr/bin/env python3
"""Exact finite checks for scalar-series research identities.

These checks do not verify the imported Fourier/convolution lower bounds,
nor replace the asymptotic proofs.  No numerical Fourier evaluations occur.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
import json
from math import comb, factorial
from pathlib import Path
import random

import sympy as sp


def convolution(a, b, n):
    out = [0] * (n + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j <= n:
                out[i + j] += x * y
    return out


def compose_from_taylor(taylor, a, n):
    out = [0] * (n + 1)
    power = [1] + [0] * n
    for coefficient in taylor:
        for i in range(n + 1):
            out[i] += coefficient * power[i]
        power = convolution(power, a, n)
    return [sp.expand(x) if isinstance(x, sp.Basic) else x for x in out]


def formal_cubic(n):
    terms = defaultdict(int)
    for i in range(n + 1):
        for j in range(n - i + 1):
            k = n - i - j
            terms[tuple(sorted((i, j, k)))] += 1
    return dict(terms)


def reduce_mod(terms, p):
    return {m: c % p for m, c in terms.items() if c % p}


def check_characteristics():
    cases = 0
    for n in range(51):
        cubic = formal_cubic(n)
        char2 = defaultdict(int)
        for j in range(n // 2 + 1):
            char2[tuple(sorted((j, j, n - 2 * j)))] += 1
        char3 = {(n // 3,) * 3: 1} if n % 3 == 0 else {}
        assert reduce_mod(cubic, 2) == reduce_mod(char2, 2)
        assert reduce_mod(cubic, 3) == char3
        if n >= 2:
            appearing = {i for m in reduce_mod(cubic, 2) for i in m}
            assert len(appearing) >= n // 2 + 1
        cases += 1
    return cases


def nilpotent_product(a, b, n):
    out = [[0] * (n + 1) for _ in range(8)]
    for left in range(8):
        for right in range(8):
            if left & right:
                continue
            value = convolution(a[left], b[right], n)
            dest = out[left | right]
            for i in range(n + 1):
                dest[i] += value[i]
    return out


def check_jets():
    rng = random.Random(3794)
    cases = 0
    for n in range(2, 31):
        m = n // 2 + 1
        shift = n - 2 * m + 2
        for _ in range(4):
            u = [rng.randint(-4, 4) for _ in range(m)]
            v = [rng.randint(-4, 4) for _ in range(m)]
            w = [rng.randint(-4, 4) for _ in range(2 * m - 1)]
            a = [[0] * (n + 1) for _ in range(8)]
            a[0] = [rng.randint(-4, 4) for _ in range(n + 1)]
            a[1][:m] = u
            a[2][:m] = v
            a[4][shift:shift + len(w)] = w
            cubic = nilpotent_product(nilpotent_product(a, a, n), a, n)
            uv = convolution(u, v, 2 * m - 2)
            expected = 6 * sum(uv[i] * w[2 * m - 2 - i]
                               for i in range(2 * m - 1))
            assert cubic[7][n] == expected
            cases += 1
    return cases


def check_hessians():
    cases = 0
    n = 8
    symbols = sp.symbols(f'a1:{n+1}')
    a = [0, *symbols]
    families = {
        'cubic': [0, 0, 0, 1],
        'quartic_plus_quadratic': [0, 0, 3, 0, 2],
        'quintic': [0, 0, 0, 0, 0, 1],
        'reciprocal': [1] * (n + 1),
        'logarithm': [0] + [sp.Rational((-1)**(k+1), k)
                            for k in range(1, n + 1)],
        'exponential': [sp.Rational(1, factorial(k))
                        for k in range(n + 1)],
    }
    for name, coefficients in families.items():
        f = compose_from_taylor(coefficients, a, n)[n]
        second = [(k + 2) * (k + 1) * coefficients[k + 2]
                  for k in range(len(coefficients) - 2)]
        g = compose_from_taylor(second, a, n)
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                expected = g[n - i - j] if n >= i + j else 0
                assert sp.expand(sp.diff(f, symbols[i-1], symbols[j-1])
                                 - expected) == 0, (name, i, j)
                cases += 1
        d = next(k for k in range(3, len(coefficients)) if coefficients[k])
        expected_diagonal = d*(d-1)*(d-2)*coefficients[d]*symbols[0]**(d-3)
        for k in range(n - d + 1):
            entry = g[d - 2 + k]
            assert sp.expand(sp.diff(entry, symbols[k]) - expected_diagonal) == 0
            for j in range(k + 1, n):
                assert sp.diff(entry, symbols[j]) == 0
        cases += n - d + 1
    return cases


def check_fourier_embedding():
    cases = 0
    for d in range(3, 10):
        for n in range(d + 4, 81):
            m = (n - d + 2) // 2
            assert n - 2*m >= d - 2
            modulus = 2*m
            for i in range(1, m + 1):
                for j in range(1, m + 1):
                    k = n - i - j
                    assert d - 2 <= k <= n - 2
                    # q has order 2m; q^2 is the mth root in F_m.
                    exponent_after_scaling = ((n-k)**2 - i*i - j*j) % modulus
                    assert exponent_after_scaling == (2*i*j) % modulus
                    cases += 1
    return cases


def compositions(n):
    if n == 0:
        yield ()
    for first in range(1, n + 1):
        for rest in compositions(n - first):
            yield (first, *rest)


def check_recurrence_and_cumulants():
    cases = 0
    n = 11
    weights = [0] + [Fraction(i + 1, 2*i + 3) for i in range(1, n + 1)]
    reciprocal = compose_from_taylor([1]*(n+1), weights, n)
    recurrence = [1] + [0] * n
    for k in range(1, n + 1):
        recurrence[k] = sum(weights[i]*recurrence[k-i] for i in range(1, k+1))
        brute = 0
        for composition in compositions(k):
            value = Fraction(1)
            for part in composition:
                value *= weights[part]
            brute += value
        assert recurrence[k] == reciprocal[k] == brute
        cases += 1
    nodes = [Fraction(0), Fraction(1, 3), Fraction(1)]
    masses = [Fraction(1, 5), Fraction(3, 10), Fraction(1, 2)]
    moments = [sum(p*x**k for p, x in zip(masses, nodes)) for k in range(n+1)]
    series = [0] + [moments[k]/factorial(k) for k in range(1, n+1)]
    log_coefficients = [0] + [Fraction((-1)**(k+1), k) for k in range(1, n+1)]
    log_series = compose_from_taylor(log_coefficients, series, n)
    cumulants = [0] * (n + 1)
    for k in range(1, n + 1):
        cumulants[k] = moments[k] - sum(comb(k-1, j-1)*cumulants[j]*moments[k-j]
                                        for j in range(1, k))
        assert cumulants[k] == factorial(k)*log_series[k]
        cases += 1
    for degree in range(1, 8):
        nodes = [sp.Rational(i, degree) for i in range(degree+1)]
        # Independent weights p_1,...,p_degree, with p_0=1-sum p_i.
        moment_jacobian = sp.Matrix([[nodes[j]**k-nodes[0]**k
                                     for j in range(1, degree+1)]
                                    for k in range(1, degree+1)])
        assert moment_jacobian.det() != 0
        cases += 1
    return cases


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = {
        'status': 'passed',
        'characteristic_formal_identity_cases': check_characteristics(),
        'generic_base_cubic_jet_cases': check_jets(),
        'symbolic_hessian_and_triangular_map_cases': check_hessians(),
        'exact_chirp_exponent_checks': check_fourier_embedding(),
        'recurrence_cumulant_and_moment_interior_cases': check_recurrence_and_cumulants(),
        'scope': 'Finite exact identities only; imported lower bounds and asymptotic theorems are not machine-verified.',
        'sympy_version': sp.__version__,
    }
    text = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
