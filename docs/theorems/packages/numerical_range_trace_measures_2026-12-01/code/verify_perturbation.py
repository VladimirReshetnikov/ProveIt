#!/usr/bin/env python3
"""Reproducible diagnostics for the alternating contraction / trace formulas.

Run: python3 verify_perturbation.py --output verification_results.json

The exact checks below use rational complex matrices and SymPy.  The numerical
checks use a fixed random seed and NumPy.  Neither is a formal proof of the
universal theorems.  In particular, floating-point norm comparisons are tests,
not interval-certified inequalities.  Their scalar derivative bounds are
mathematically justified enclosing-disk bounds, not sampled maxima.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
import platform
import time
from pathlib import Path

import numpy as np
import sympy as sp


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for tail in compositions(total - first, length - 1):
                yield (first,) + tail


def exact_matrix(rows, cols, offset):
    """Small, deterministic, generally nonreal rational entries."""
    return sp.Matrix(rows, cols, lambda i, j:
                     sp.Rational((3 * i + 2 * j + offset) % 7 - 3, 5)
                     + sp.I * sp.Rational((i + 4 * j + offset) % 5 - 2, 7))


def zero_matrix(matrix):
    return all(sp.simplify(x) == 0 for x in matrix)


def ordered_kernel(nodes, directions, coefficients):
    """Independent polynomial formula: sum c_d A0^a0 E1 ... Ek Ak^ak."""
    k = len(directions)
    result = sp.zeros(nodes[0].rows, nodes[-1].cols)
    max_power = max(coefficients, default=0) - k
    if max_power < 0:
        return result
    powers = [[A ** j for j in range(max_power + 1)] for A in nodes]
    for degree, coefficient in coefficients.items():
        if degree < k:
            continue
        for exponents in compositions(degree - k, k + 1):
            term = powers[0][exponents[0]]
            for j, E in enumerate(directions, start=1):
                term = term * E * powers[j][exponents[j]]
            result += coefficient * term
    return result.applyfunc(sp.expand)


def alternating_kernel(nodes, coefficients, order):
    """Kronecker polynomial kernel, with ordinary transpose in odd slots."""
    dimension = math.prod(A.rows for A in nodes)
    result = sp.zeros(dimension, dimension)
    max_power = max(coefficients, default=0) - order
    if max_power < 0:
        return result
    powers = [[A ** j for j in range(max_power + 1)] for A in nodes]
    for degree, coefficient in coefficients.items():
        if degree < order:
            continue
        for exponents in compositions(degree - order, order + 1):
            factors = [powers[j][a] if j % 2 == 0 else powers[j][a].T
                       for j, a in enumerate(exponents)]
            result += coefficient * sp.kronecker_product(*factors)
    return result.applyfunc(sp.expand)


def tensor_contraction(nodes, directions, kernel):
    """Contract odd edges into input and even edges into output, by indices.

    k even: M = L Q R, where L and R have operator norms equal to the
    products of the Hilbert--Schmidt norms of their respective directions.
    k odd: vec_C(M) = L Q u, with the same product norm rule.
    No adjoint is substituted for the ordinary transpose in Q.
    """
    k = len(directions)
    sizes = [A.rows for A in nodes]
    indices = list(itertools.product(*(range(n) for n in sizes)))
    dimension = len(indices)
    if k % 2 == 0:
        left = sp.zeros(sizes[0], dimension)
        right = sp.zeros(dimension, sizes[-1])
        for a, index in enumerate(indices):
            left[index[0], a] = sp.prod(directions[j - 1][index[j - 1], index[j]]
                                              for j in range(2, k + 1, 2))
            right[a, index[-1]] = sp.prod(directions[j - 1][index[j - 1], index[j]]
                                               for j in range(1, k + 1, 2))
        return (left * kernel * right).applyfunc(sp.expand)
    left = sp.zeros(sizes[0] * sizes[-1], dimension)
    column = sp.zeros(dimension, 1)
    for a, index in enumerate(indices):
        left[index[0] * sizes[-1] + index[-1], a] = sp.prod(
            directions[j - 1][index[j - 1], index[j]]
            for j in range(2, k + 1, 2))
        column[a, 0] = sp.prod(directions[j - 1][index[j - 1], index[j]]
                                   for j in range(1, k + 1, 2))
    result = left * kernel * column
    return sp.Matrix(sizes[0], sizes[-1], list(result)).applyfunc(sp.expand)


def mixed_coefficient(A, directions, coefficients, numeric=False):
    """Coefficient of t1*...*tk in p(A+sum ti Ei), by noncommutative words.

    A bitmask records which direction variables occur.  Repeated variables
    are discarded because they cannot contribute to this squarefree term.
    This is independent of the divided-difference implementation.
    """
    n, k = A.shape[0], len(directions)
    zero = (lambda: np.zeros((n, n), dtype=complex)) if numeric else (lambda: sp.zeros(n))
    identity = np.eye(n, dtype=complex) if numeric else sp.eye(n)
    states = {0: identity}
    target = (1 << k) - 1
    result = zero()
    for degree in range(max(coefficients, default=0) + 1):
        if degree in coefficients and target in states:
            result += coefficients[degree] * states[target]
        next_states = {}
        for mask, matrix in states.items():
            terms = [(mask, matrix @ A if numeric else matrix * A)]
            for j, E in enumerate(directions):
                if not (mask >> j) & 1:
                    terms.append((mask | (1 << j), matrix @ E if numeric else matrix * E))
            for new_mask, term in terms:
                if new_mask not in next_states:
                    next_states[new_mask] = zero()
                next_states[new_mask] += term
        states = next_states
    return result if numeric else result.applyfunc(sp.expand)


def exact_checks():
    checks = []
    dimensions = {
        1: [2, 3],
        2: [2, 3, 2],
        3: [2, 3, 2, 2],
        4: [2, 3, 2, 1, 2],
        5: [2, 1, 2, 1, 2, 2],
    }
    for k, sizes in dimensions.items():
        nodes = [exact_matrix(n, n, 2 * j + 1) for j, n in enumerate(sizes)]
        directions = [exact_matrix(sizes[j - 1], sizes[j], j + 4)
                      for j in range(1, k + 1)]
        coefficients = {k: sp.Rational(2, 3), k + 1: sp.I / 5,
                        k + 2: sp.Rational(-3, 7)}
        direct = ordered_kernel(nodes, directions, coefficients)
        tensor = tensor_contraction(nodes, directions,
                                    alternating_kernel(nodes, coefficients, k))
        passed = zero_matrix(direct - tensor)
        assert passed, f"alternating contraction failed at order {k}"
        checks.append({"name": "ordered_kernel_equals_alternating_tensor",
                       "order": k, "node_dimensions": sizes,
                       "arithmetic": "exact rational complex", "passed": passed})

    A = exact_matrix(2, 2, 1)
    for k in range(1, 5):
        directions = [exact_matrix(2, 2, j + 3) for j in range(k)]
        coefficients = {k: sp.Rational(1, 3), k + 1: sp.Rational(-2, 5),
                        k + 2: sp.I / 7}
        coefficient = mixed_coefficient(A, directions, coefficients)
        permutation_sum = sp.zeros(2)
        for permutation in itertools.permutations(directions):
            permutation_sum += ordered_kernel([A] * (k + 1), permutation, coefficients)
        passed = zero_matrix(coefficient - permutation_sum)
        assert passed, f"mixed Frechet identity failed at order {k}"
        checks.append({"name": "mixed_frechet_coefficient_equals_permutation_sum",
                       "order": k, "permutations": math.factorial(k),
                       "arithmetic": "exact rational complex", "passed": passed})

    E = exact_matrix(2, 2, 6)
    for k in (2, 4, 6):
        coefficients = {k: sp.Rational(1, 3), k + 1: sp.I / 5,
                        k + 2: sp.Rational(-2, 7)}
        derivative_coefficients = {d - 1: d * c for d, c in coefficients.items() if d}
        lhs = math.factorial(k) * sp.trace(ordered_kernel([A] * (k + 1), [E] * k,
                                                        coefficients))
        rhs = math.factorial(k - 1) * sp.trace(
            ordered_kernel([A] * k, [E] * (k - 1), derivative_coefficients) * E)
        passed = sp.simplify(lhs - rhs) == 0
        assert passed, f"cyclic trace identity failed at order {k}"
        checks.append({"name": "trace_derivative_equals_derivative_of_fprime",
                       "order": k, "arithmetic": "exact rational complex", "passed": passed})

    # The Taylor check uses symbolic t and independent differentiation of p(A+tE).
    t = sp.symbols("t", real=True)
    for k in (2, 4, 6):
        coefficients = {k: sp.Rational(1, 3), k + 1: sp.Rational(-2, 5),
                        k + 2: sp.Rational(1, 7)}
        trace_curve = sp.expand(sum(c * sp.trace((A + t * E) ** d)
                                    for d, c in coefficients.items()))
        remainder = trace_curve.subs(t, 1) - sum(
            sp.diff(trace_curve, t, j).subs(t, 0) / math.factorial(j) for j in range(k))
        integral = sp.integrate((1 - t) ** (k - 1) * sp.diff(trace_curve, t, k)
                                / math.factorial(k - 1), (t, 0, 1))
        passed = sp.simplify(remainder - integral) == 0
        assert passed, f"trace Taylor formula failed at order {k}"
        checks.append({"name": "trace_taylor_integral_remainder", "order": k,
                       "arithmetic": "exact rational complex", "passed": passed})

    return checks


def lower_obstruction():
    A = sp.Matrix([[0, 2], [0, 0]])
    E = sp.Matrix([[sp.Rational(1, 2), 0], [1 / sp.sqrt(2), sp.Rational(1, 2)]])
    epsilon = sp.symbols("epsilon", real=True, positive=True)
    f = {3: sp.Rational(1, 6)}
    norm_squared = sp.simplify(sp.trace(E.H * E))
    second_trace = sp.simplify(2 * sp.trace(ordered_kernel([A] * 3, [E] * 2, f)))
    remainder = sp.simplify(sp.trace((A + epsilon * E) ** 3 / 6 - A ** 3 / 6
                                    - epsilon * ordered_kernel([A, A], [E], f)))
    expected_remainder = epsilon ** 2 / sp.sqrt(2) + epsilon ** 3 / 24
    assert norm_squared == 1
    assert sp.simplify(second_trace - sp.sqrt(2)) == 0
    assert sp.simplify(remainder - expected_remainder) == 0
    # For equal real diagonal a and positive off-diagonals b,c, the numerical
    # range is an ellipse with real semiaxis (b+c)/2 and center a.  Its numerical
    # radius is a+(b+c)/2.  This gives the exact supremum of |f''| on K_epsilon.
    numerical_radius = 1 + epsilon * (sp.Rational(1, 2) + 1 / (2 * sp.sqrt(2)))
    ratio = sp.simplify(remainder / (epsilon ** 2 * numerical_radius))
    limit = sp.simplify(sp.limit(ratio, epsilon, 0, dir="+"))
    quarter_ratio = sp.simplify(ratio.subs(epsilon, sp.Rational(1, 4)))
    assert limit == 1 / sp.sqrt(2)
    assert bool(quarter_ratio > sp.Rational(1, 2))
    return {
        "name": "nonnormal_trace_lower_obstruction", "passed": True,
        "A": str(A), "E": str(E), "f": "z**3/6",
        "hilbert_schmidt_norm_squared": str(norm_squared),
        "second_directional_trace_derivative": str(second_trace),
        "exact_trace_remainder": str(sp.expand(remainder)),
        "numerical_range_derivative_supremum": str(numerical_radius),
        "remainder_ratio_limit": str(limit),
        "ratio_at_epsilon_one_quarter": str(quarter_ratio),
        "ratio_at_epsilon_one_quarter_decimal": float(quarter_ratio),
        "consequence": "A universal trace-remainder constant 1/2 is impossible; the constant is at least 1/sqrt(2).",
    }


def numeric_direction(rng, n=2):
    E = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return E / np.linalg.norm(E, "fro")


def derivative_disk_bound(coefficients, order, radius):
    return sum(abs(c) * math.factorial(d) / math.factorial(d - order)
               * radius ** (d - order) for d, c in coefficients.items() if d >= order)


def curve_coefficients(A, E, coefficients):
    """All coefficients of p(A+tE), using ordinary polynomial multiplication."""
    n = len(A)
    states = [np.eye(n, dtype=complex)]
    output = [np.zeros((n, n), dtype=complex) for _ in range(max(coefficients) + 1)]
    for degree in range(max(coefficients) + 1):
        for power, M in enumerate(states):
            if degree in coefficients:
                output[power] += coefficients[degree] * M
        next_states = [np.zeros((n, n), dtype=complex) for _ in range(len(states) + 1)]
        for power, M in enumerate(states):
            next_states[power] += M @ A
            next_states[power + 1] += M @ E
        states = next_states
    return output


def numerical_checks():
    seed = 20261201
    rng = np.random.default_rng(seed)
    A = np.array([[0.0, 2.0], [0.0, 0.0]], dtype=complex)
    # W(A) is exactly the unit disk, so none of the suprema below are obtained
    # by sampling the numerical range or by an eigenvalue approximation.
    result = []
    for k in range(1, 7):
        ratios = []
        trace_ratios = []
        for trial in range(12):
            directions = [numeric_direction(rng) for _ in range(k)]
            if trial % 3 == 0:
                coefficients = {k + 1: 1.0 / math.factorial(k + 1)}
            elif trial % 3 == 1:
                coefficients = {d: 1.0 / math.factorial(d) for d in range(k + 4)}
            else:
                coefficients = {k: (1 + 1j) / math.factorial(k),
                                k + 2: (1 - 2j) / math.factorial(k + 2)}
            M = mixed_coefficient(A, directions, coefficients, numeric=True)
            value = np.linalg.norm(M, "fro") if k % 2 else np.linalg.norm(M, 2)
            scalar_bound = derivative_disk_bound(coefficients, k, 1.0)
            bound = 2 * scalar_bound * math.prod(np.linalg.norm(E, "fro") for E in directions)
            ratio = float(value / bound) if bound else 0.0
            assert ratio <= 1 + 1e-11
            ratios.append(ratio)
            if k % 2 == 0:
                repeated_E = numeric_direction(rng)
                repeated_derivative = mixed_coefficient(A, [repeated_E] * k, coefficients,
                                                         numeric=True)
                trace_ratio = float(abs(np.trace(repeated_derivative)) / (2 * scalar_bound))
                assert trace_ratio <= 1 + 1e-11
                trace_ratios.append(trace_ratio)
        result.append({
            "name": "mixed_frechet_bound", "order": k, "trials": len(ratios),
            "output_norm": "Hilbert-Schmidt" if k % 2 else "operator",
            "largest_lhs_over_bound": max(ratios), "passed": True,
            "even_trace_largest_lhs_over_bound": max(trace_ratios) if trace_ratios else None,
        })

    # Numerical remainder tests avoid catastrophic subtraction by summing the
    # independently computed coefficients of p(A+tE) of degrees >= k.
    for k in range(1, 7):
        ratios = []
        trace_ratios = []
        step = 0.125
        for _ in range(8):
            E = step * numeric_direction(rng)
            coefficients = {d: 1.0 / math.factorial(d) for d in range(k + 4)}
            powers = curve_coefficients(A, E, coefficients)
            remainder = sum(powers[k:], np.zeros_like(A))
            radius = 1.0 + step
            # W(A+tE) is inside disk(0,1+||E||op), itself in disk(0,1+step).
            scalar_bound = derivative_disk_bound(coefficients, k, radius)
            value = np.linalg.norm(remainder, "fro") if k % 2 else np.linalg.norm(remainder, 2)
            bound = 2.0 / math.factorial(k) * scalar_bound * np.linalg.norm(E, "fro") ** k
            ratio = float(value / bound)
            assert ratio <= 1 + 1e-11
            ratios.append(ratio)
            if k % 2 == 0:
                trace_ratio = float(abs(np.trace(remainder)) / bound)
                assert trace_ratio <= 1 + 1e-11
                trace_ratios.append(trace_ratio)
        result.append({
            "name": "taylor_remainder_bound", "order": k, "trials": len(ratios),
            "output_norm": "Hilbert-Schmidt" if k % 2 else "operator",
            "enclosing_disk_radius": radius,
            "largest_lhs_over_bound": max(ratios), "passed": True,
            "even_trace_largest_lhs_over_bound": max(trace_ratios) if trace_ratios else None,
        })
    return {"seed": seed, "status": "floating-point diagnostics only",
            "scalar_supremum_method": "analytic triangle bound on a rigorously enclosing disk; no sampled maxima",
            "cases": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("verification_results.json"))
    args = parser.parse_args()
    start = time.perf_counter()
    report = {
        "title": "Alternating Hilbert-Schmidt contractions and trace remainders: reproducible diagnostics",
        "proof_status": "Exact finite-instance identities and floating-point diagnostics; not formal verification or a proof of universal bounds.",
        "python": platform.python_version(), "sympy": sp.__version__, "numpy": np.__version__,
        "exact_checks": exact_checks(),
        "lower_obstruction": lower_obstruction(),
        "numerical_checks": numerical_checks(),
    }
    report["elapsed_seconds"] = round(time.perf_counter() - start, 3)
    report["all_checks_passed"] = True
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"output": str(args.output), "exact_checks": len(report["exact_checks"]),
                      "numerical_groups": len(report["numerical_checks"]["cases"]),
                      "lower_obstruction_passed": True, "all_checks_passed": True,
                      "elapsed_seconds": report["elapsed_seconds"]}, indent=2))


if __name__ == "__main__":
    main()
