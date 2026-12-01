#!/usr/bin/env python3
"""Check the finite polynomial identities in the four-state posterior proof.

Usage:
    python3 code/verify_algebra.py
    python3 code/verify_algebra.py --output verification/algebra.json

All arithmetic in the identities is exact. The script checks the Taylor
coefficients for two and three independent branches, and the simplification
of the limiting cubic coefficient. The proof explains why these cases
determine the coefficients for every fixed number of branches.

This checks algebraic identities, not the probabilistic remainder bounds,
the source theorem, the limiting arguments, or a Lean formalization.
"""

import argparse
import hashlib
import json
import platform
from pathlib import Path

import sympy as sp


M, TAU, A4, B4 = sp.symbols('m tau a4 b4')


def marginal_expectation(poly, variables, degree, cutoff):
    """Average using permutation/even-sign symmetry and independence.

    E X_j^2 = m/3; E X_1 X_2 X_3 = tau;
    E X_j^4 = a4; E X_j^2 X_k^2 = b4 for distinct j,k.
    Thus the fourth radial moment is F4 = 3*a4+6*b4.
    """
    answer = 0
    for powers, coefficient in sp.Poly(poly, *variables).as_dict().items():
        if sum(powers) > cutoff:
            continue
        factor = coefficient
        for branch in range(degree):
            exponents = powers[3*branch:3*branch+3]
            if sum(exponents) == 0:
                continue
            if sorted(exponents) == [0, 0, 2]:
                factor *= M / 3
            elif exponents == (1, 1, 1):
                factor *= TAU
            elif sorted(exponents) == [0, 0, 4]:
                factor *= A4
            elif sorted(exponents) == [0, 2, 2]:
                factor *= B4
            elif sum(exponents) == 1 or not (
                    exponents[0] % 2 == exponents[1] % 2 == exponents[2] % 2):
                factor = 0
                break
            else:
                # Pure high moments cancel before expectation is taken.
                raise AssertionError(('unexpected moment', exponents,
                                      powers, coefficient))
        answer += factor
    return sp.expand(answer)


def check_branch_count(degree):
    variables = sp.symbols(f'x:{3*degree}')
    branches = [variables[3*i:3*i+3] for i in range(degree)]
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    likelihoods = [
        sp.prod(1 + sum(sign[a]*branches[i][a] for a in range(3))
                for i in range(degree)) for sign in signs
    ]
    normalizer = sp.expand(sum(likelihoods)/4)
    numerator = [
        sp.expand(sum(sign[a]*weight
                      for sign, weight in zip(signs, likelihoods))/4)
        for a in range(3)
    ]
    correction = normalizer - 1
    norm_squared = sp.Poly(sum(n*n for n in numerator), *variables)

    # Quadratic statistic: |N|^2/Z. Since Z-1 starts at degree two,
    # only 1-(Z-1)+(Z-1)^2 contributes through total degree six.
    quadratic = norm_squared
    for power in (1, 2):
        raw = norm_squared * sp.Poly(correction, *variables)**power
        clipped = {powers: (-1)**power*coefficient
                   for powers, coefficient in raw.as_dict().items()
                   if sum(powers) <= 6}
        quadratic += sp.Poly.from_dict(clipped, variables)

    quadratic_average = marginal_expectation(
        quadratic.as_expr(), variables, degree, 6)
    # Denominator corrections have degree at least five/six here,
    # so they do not affect the requested degree-four truncations.
    third_average = marginal_expectation(
        sp.prod(numerator), variables, degree, 4)
    fourth_average = marginal_expectation(
        sum(n*n for n in numerator)**2, variables, degree, 4)

    pairs, triples = sp.binomial(degree, 2), sp.binomial(degree, 3)
    radial_fourth = 3*A4 + 6*B4
    expected_quadratic = (
        degree*M - 8*pairs*M*TAU
        + sp.Rational(2, 3)*pairs*M*radial_fourth
        - sp.Rational(14, 9)*triples*M**3 + 6*pairs*TAU**2
    )
    expected_third = degree*TAU + sp.Rational(2, 3)*pairs*M**2
    expected_fourth = degree*radial_fourth + sp.Rational(10, 3)*pairs*M**2
    identities = [
        ('quadratic', quadratic_average, expected_quadratic),
        ('third', third_average, expected_third),
        ('fourth', fourth_average, expected_fourth),
    ]
    output = {}
    for name, actual, expected in identities:
        residual = sp.expand(actual - expected)
        if residual != 0:
            raise AssertionError((degree, name, residual))
        output[name] = {'actual': str(actual), 'expected': str(expected),
                        'residual': '0', 'passed': True}
    return output


def check_critical_coefficient():
    # Parameterize d=s^2 to make square roots algebraic and transparent.
    s = sp.symbols('s', positive=True)
    degree, lam = s**2, 1/s
    pairs = degree*(degree-1)/2
    triples = degree*(degree-1)*(degree-2)/6
    third_ratio = sp.factor(
        (sp.Rational(2, 3)*pairs*lam**4)/(1-degree*lam**3))
    fourth_ratio = sp.factor(
        (sp.Rational(10, 3)*pairs*lam**4)/(1-degree*lam**4))
    coefficient = (
        -8*pairs*lam**5*third_ratio
        + sp.Rational(2, 3)*pairs*lam**6*fourth_ratio
        - sp.Rational(14, 9)*triples*lam**6
    )
    kappa = (degree-1)*(7*degree+36*s+7)/(27*degree**2)
    residuals = {
        'third_ratio': sp.factor(third_ratio - (1+lam)/3),
        'fourth_ratio': sp.factor(fourth_ratio - sp.Rational(5, 3)),
        'cubic_coefficient': sp.factor(coefficient + kappa),
    }
    if any(residual != 0 for residual in residuals.values()):
        raise AssertionError(residuals)
    return {
        'parameterization': 'd=s^2, lambda=1/s, s>1',
        'third_ratio': str(third_ratio),
        'fourth_ratio': str(fourth_ratio),
        'negative_cubic_coefficient': str(sp.factor(coefficient)),
        'kappa': str(sp.factor(kappa)),
        'residuals': {key: str(value) for key, value in residuals.items()},
        'passed': True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).resolve().parents[1]
                                / 'verification' / 'algebra.json')
    args = parser.parse_args()
    report = {
        'scope': 'Exact polynomial identities only; not a formal proof audit.',
        'python': platform.python_version(),
        'sympy': sp.__version__,
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'branches': {str(d): check_branch_count(d) for d in (2, 3)},
        'critical_coefficient': check_critical_coefficient(),
        'all_checks_passed': True,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print('PASS: six branch identities and three critical-coefficient identities.')
    print(f'Report: {args.output}')


if __name__ == '__main__':
    main()
