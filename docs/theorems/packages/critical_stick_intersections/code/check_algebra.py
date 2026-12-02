#!/usr/bin/env python3
"""Exact finite checks for algebraic interfaces in the proof.

These checks support the manuscript; they do not replace its infinite-
sequence, probability, Hausdorff-measure, or first-passage proofs.
"""

import argparse
from bisect import bisect_left
from fractions import Fraction
from itertools import product
import json
import math
from pathlib import Path
import platform

import numpy as np
import scipy
from scipy.optimize import brentq, minimize_scalar
import matplotlib


def rising(theta, n):
    value = Fraction(1)
    for j in range(n):
        value *= theta + j
    return value


def compositions(n):
    if n == 0:
        yield ()
    else:
        for first in range(1, n + 1):
            for rest in compositions(n - first):
                yield (first,) + rest


def eppf(theta, sizes):
    return (theta**len(sizes)
            * math.prod(math.factorial(s - 1) for s in sizes)
            / rising(theta, sum(sizes)))


def check_paintbox_recursion():
    """Verify the regeneration equation exactly using rational beta moments."""
    cases = 0
    parameters = [Fraction(s) for s in ("1/3", "1/2", "1", "3/2", "5/2")]
    for theta in parameters:
        for n in range(1, 10):
            for sizes in compositions(n):
                lhs = (1 - theta / (theta + n)) * eppf(theta, sizes)
                rhs = Fraction(0)
                for index, r in enumerate(sizes):
                    beta_moment = (math.factorial(r) * rising(theta, n - r)
                                   / rising(theta + 1, n))
                    rest = sizes[:index] + sizes[index + 1:]
                    rhs += beta_moment * eppf(theta, rest)
                assert lhs == rhs, (theta, sizes, lhs, rhs)
                cases += 1
    return {
        "status": "passed",
        "cases": cases,
        "theta_values": list(map(str, parameters)),
        "total_block_size_range": [1, 9],
        "method": "Exact Fraction arithmetic; all ordered positive compositions.",
    }


def weak_compositions(n, length):
    if length == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for rest in weak_compositions(n - first, length - 1):
                yield (first,) + rest


def alphabet_sums(weights, alphabet):
    return sorted({sum(a * p for a, p in zip(digits, weights))
                   for digits in product(alphabet, repeat=len(weights))})


def directed_hausdorff(first, second):
    largest = Fraction(0)
    for value in first:
        index = bisect_left(second, value)
        candidates = []
        if index:
            candidates.append(value - second[index - 1])
        if index < len(second):
            candidates.append(second[index] - value)
        largest = max(largest, min(candidates))
    return largest


def check_half_l1():
    vectors = [tuple(Fraction(j, 4) for j in comp)
               for comp in weak_compositions(4, 4)]
    alphabets = [tuple(map(Fraction, values)) for values in
                 [("0", "1"), ("0", "1/3", "1"),
                  ("-2", "1", "4"), ("-1", "0", "1/4", "2")]]
    summaries = []
    total = 0
    for alphabet in alphabets:
        sets = [alphabet_sums(p, alphabet) for p in vectors]
        diameter = max(alphabet) - min(alphabet)
        max_ratio = Fraction(0)
        witness = None
        cases = 0
        for i, p in enumerate(vectors):
            for j in range(i, len(vectors)):
                q = vectors[j]
                distance = max(directed_hausdorff(sets[i], sets[j]),
                               directed_hausdorff(sets[j], sets[i]))
                bound = diameter * sum(abs(a - b) for a, b in zip(p, q)) / 2
                assert distance <= bound, (p, q, alphabet, distance, bound)
                if bound and distance / bound > max_ratio:
                    max_ratio = distance / bound
                    witness = {"p": list(map(str, p)), "q": list(map(str, q)),
                               "hausdorff_distance": str(distance),
                               "half_l1_bound": str(bound)}
                cases += 1
        total += cases
        summaries.append({"alphabet": list(map(str, alphabet)), "cases": cases,
                          "maximum_observed_ratio": str(max_ratio),
                          "witness": witness})
    return {
        "status": "passed", "cases": total,
        "probability_vectors": len(vectors),
        "vector_definition": "All four-coordinate probability vectors with denominator four.",
        "method": "Exact rational finite sets and exact Hausdorff distances.",
        "alphabets": summaries,
    }


def numerical_report():
    a = math.log(2)
    critical_rows, root_rows, subcritical_rows = [], [], []
    for k in (2, 3, 4):
        theta_c = (k - 1) / (k * a)
        theta_total = k * theta_c
        beta = k - 1
        critical_rows.append({
            "k": k, "equal_parameter_critical_theta": theta_c,
            "sum_of_dimensions_at_critical": k * min(1.0, theta_c * a),
            "mean_tuple_count_exponent": (k - 1) * (1 / a - 1),
            "poisson_covering_variance_rate": theta_total * a * a,
        })
        for q in (1e-8, 1e-5, 0.01, 1.0):
            def psi(value):
                return theta_total * (math.expm1(-a * value) + a * value)
            upper = 1.0
            while psi(upper) < q:
                upper *= 2
            phi = brentq(lambda value: psi(value) - q, 0.0, upper,
                         xtol=1e-14, rtol=1e-14)
            residual = abs(psi(phi) - q)
            assert residual < 1e-11
            leading = math.sqrt(2 * q / (theta_total * a * a))
            root_rows.append({"k": k, "q": q, "Phi_q": phi,
                              "absolute_residual": residual,
                              "ratio_to_small_q_leading_term": phi / leading})
        for ratio in (0.25, 0.75, 0.95):
            theta = ratio * theta_c
            total = k * theta
            stationary = math.log(beta / (a * total)) / a
            zeta = min(1.0, max(0.0, stationary))
            def objective(value):
                return beta * value - total * math.expm1(a * value)
            exact_formula_value = objective(zeta)
            numerical = minimize_scalar(lambda value: -objective(value),
                                        bounds=(0.0, 1.0), method="bounded",
                                        options={"xatol": 1e-14})
            numerical_value = max(objective(0.0), objective(1.0), -numerical.fun)
            error = abs(numerical_value - exact_formula_value)
            assert error < 1e-10
            assert exact_formula_value > 0
            subcritical_rows.append({"k": k, "theta_over_theta_c": ratio,
                                     "theta": theta, "maximizing_zeta": zeta,
                                     "kappa": exact_formula_value,
                                     "optimization_absolute_error": error})
    return {
        "status": "passed",
        "warning": "Floating-point diagnostics of stated formulas; not interval-certified proofs.",
        "critical_parameters": critical_rows,
        "first_passage_roots": root_rows,
        "subcritical_exponent_checks": subcritical_rows,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1]
                        / "data" / "algebra_verification.json")
    args = parser.parse_args()
    result = {
        "scope": "Finite diagnostics; all mathematical theorems are proved in the manuscript.",
        "paintbox_recursion": check_paintbox_recursion(),
        "finite_alphabet_hausdorff_bound": check_half_l1(),
        "numeric_formulas": numerical_report(),
        "runtime": {"python": platform.python_version(), "numpy": np.__version__,
                    "scipy": scipy.__version__, "matplotlib": matplotlib.__version__},
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"output": str(args.output),
                      "paintbox_recursion_cases": result["paintbox_recursion"]["cases"],
                      "hausdorff_cases": result["finite_alphabet_hausdorff_bound"]["cases"],
                      "numeric_status": result["numeric_formulas"]["status"],
                      "runtime": result["runtime"]}, indent=2))
