#!/usr/bin/env python3
"""Exact checks for the odd-order numerical-range trace argument.

No floating-point assertions are used. These finite algebra checks verify
identities and normalization, not the analytic estimates or their inputs.
Run from the paper directory: python3 code/verify_exact.py
"""

from __future__ import annotations

import itertools
import json
import math
import random
from pathlib import Path

import sympy as sp


def compositions(total: int, length: int):
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def product_chain(matrices, directions, powers):
    result = matrices[0] ** powers[0]
    for j, direction in enumerate(directions):
        result = result * direction * matrices[j + 1] ** powers[j + 1]
    return result


def ordered_monomial(degree, matrices, directions):
    """Contour coefficient M_m(z^degree), computed by its Laurent expansion."""
    m = len(directions)
    result = sp.zeros(matrices[0].rows, matrices[-1].cols)
    if degree < m:
        return result
    for powers in compositions(degree - m, m + 1):
        result += product_chain(matrices, directions, powers)
    return result


def cyclic_monomial(degree, matrices, directions):
    """C_k(z^degree); the last direction closes the trace."""
    k = len(matrices)
    assert len(directions) == k
    if degree < k - 1:
        return sp.Integer(0)
    total = sp.Integer(0)
    for powers in compositions(degree - (k - 1), k):
        term = product_chain(matrices, directions[:-1], powers)
        total += sp.trace(term * directions[-1])
    return total


def mixed_derivative_trace(degree, matrix, directions):
    k = len(directions)
    if degree < k:
        return sp.Integer(0)
    total = sp.Integer(0)
    for perm in itertools.permutations(directions):
        for powers in compositions(degree - k, k + 1):
            total += sp.trace(product_chain([matrix] * (k + 1), perm, powers))
    return total


def random_matrix(rng, rows=2, cols=2):
    return sp.Matrix(rows, cols, [rng.randrange(-2, 3) for _ in range(rows * cols)])


def check_cyclic_differentiation():
    count = 0
    rng = random.Random(20261201)
    for k in range(2, 6):
        for degree in range(k, k + 3):
            matrix = random_matrix(rng)
            directions = [random_matrix(rng) for _ in range(k)]
            left = mixed_derivative_trace(degree, matrix, directions)
            right = sp.Integer(0)
            for perm in itertools.permutations(directions[:-1]):
                right += degree * cyclic_monomial(
                    degree - 1, [matrix] * k, list(perm) + directions[-1:]
                )
            assert left == right, (k, degree, left, right)
            count += 1
    return count


def check_one_factor_representation():
    """Exact Fourier constant-coefficient check, including the boundary pole.

    A0=2J, radius R=3/2, S=diag(1,4/3), S A0 S^-1=R J.
    Lambda(t)=I+t^-1 J+t J^*, |t|=1, is positive semidefinite,
    has mean I, and represents every polynomial in R J.
    """
    rng = random.Random(6421)
    J = sp.Matrix([[0, 1], [0, 0]])
    A0 = 2 * J
    R = sp.Rational(3, 2)
    S = sp.diag(1, sp.Rational(4, 3))
    Sinv = S.inv()
    assert S * A0 * Sinv == R * J
    count = 0
    for k in range(2, 7):
        dims = [2] + [1 + (j % 3) for j in range(1, k)]
        matrices = [A0] + [random_matrix(rng, dim, dim) for dim in dims[1:]]
        directions = [random_matrix(rng, dims[j - 1], dims[j]) for j in range(1, k)]
        directions.append(random_matrix(rng, dims[-1], dims[0]))
        for degree in range(k - 1, k + 3):
            left = cyclic_monomial(degree, matrices, directions)
            right = sp.Integer(0)
            # g_lambda(w)=sum_{b=0}^{degree-1} lambda^(degree-1-b) w^b.
            # Only powers lambda^0 and lambda^1 can survive integration
            # against Lambda(t); its other Fourier term has positive power.
            for exponent, density_coefficient in [(0, sp.eye(2)), (1, J)]:
                b = degree - 1 - exponent
                if b < 0:
                    continue
                M = ordered_monomial(b, matrices[1:], directions[1:-1])
                term = density_coefficient * S * directions[0] * M * directions[-1] * Sinv
                right += R ** exponent * sp.trace(term)
            assert left == right, (k, degree, left, right)
            count += 1
    return count


def check_divided_difference_factor():
    w, lam, s = sp.symbols("w lam s")
    count = 0
    for degree in range(1, 7):
        quotient = sum(w ** b * lam ** (degree - 1 - b) for b in range(degree))
        for m in range(0, 5):
            left = sp.diff(quotient, w, m)
            if degree >= m + 1:
                coefficient = sp.factorial(degree) / sp.factorial(degree - m - 1)
                integrand = s ** m * coefficient * (lam + s * (w - lam)) ** (degree - m - 1)
                right = sp.integrate(sp.expand(integrand), (s, 0, 1))
            else:
                right = sp.Integer(0)
            assert sp.expand(left - right) == 0
            count += 1
    return count


def check_third_order_example():
    A = sp.Matrix([[0, 2], [0, 0]])
    E = sp.Matrix([[1, 0], [1, 1]])
    t = sp.symbols("t")
    trace_poly = sp.expand(sp.trace((A + t * E) ** 4))
    derivative = sp.diff(trace_poly, t, 3).subs(t, 0)
    hs_squared = sp.trace(E.T * E)
    assert derivative == 144
    assert hs_squared == 3
    ratio_squared = sp.factor(derivative ** 2 / (24 ** 2 * hs_squared ** 3))
    assert ratio_squared == sp.Rational(4, 3)
    return {
        "trace_polynomial": str(trace_poly),
        "third_derivative": int(derivative),
        "hilbert_schmidt_norm_squared": int(hs_squared),
        "supremum_third_scalar_derivative_on_unit_disk": 24,
        "ratio_squared": str(ratio_squared),
        "ratio": "2/sqrt(3)",
    }


def main():
    report = {
        "method": "Exact integer/rational symbolic arithmetic with SymPy",
        "sympy_version": sp.__version__,
        "cyclic_differentiation_cases": check_cyclic_differentiation(),
        "one_factor_boundary_identity_cases": check_one_factor_representation(),
        "scalar_divided_difference_derivative_cases": check_divided_difference_factor(),
        "third_order_example": check_third_order_example(),
        "all_checks_passed": True,
        "scope": "Finite algebra identities and normalization only; not a formal proof of the analytic theorem",
    }
    destination = Path(__file__).resolve().parents[1] / "verification" / "exact_checks.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
