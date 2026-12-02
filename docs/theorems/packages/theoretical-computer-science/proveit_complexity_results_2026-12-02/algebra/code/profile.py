#!/usr/bin/env python3
"""Numerical profiler for the proved square-zero algebra complexity formulas.

Uses Python binary floating point and is a diagnostic, not interval arithmetic.
The reported spectral-grid error is the proved discretization error in exact
real arithmetic; it excludes floating-point rounding. No fast multiplication
kernel is constructed or implemented here.
"""
from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path


def logsumexp(values):
    values = list(values)
    if not values:
        return -math.inf
    top = max(values)
    return top + math.log(sum(math.exp(x - top) for x in values))


def psi(q):
    if not 0 <= q <= 9 / 8 + 1e-12:
        raise ValueError("q must be in [0, 9/8]")
    return 1 + 4 * q * q / (9 * (9 - 4 * q))


def omega_square(a, c):
    """Omega(a,a,c); also accepts exact Fraction arguments."""
    if a < 0 or c < 0:
        raise ValueError("dimension exponents must be nonnegative")
    if c <= a / 2:
        return 2 * a
    return a + c + a * a / (4 * c)


def log_weight(d, r):
    if r == 0:
        return -math.inf
    return omega_square(math.log(d), math.log(r))


def batch_grid(pairs, epsilon=1e-3):
    if epsilon <= 0:
        raise ValueError("epsilon must be positive")
    pairs = [(d, r) for d, r in pairs if r]
    if not pairs:
        return {"log_grid_value": None, "log_upper_from_mesh": None,
                "grid_points": 0, "maximizing_grid_t": None}
    logs = [(math.log(d), math.log(r)) for d, r in pairs]
    curvature = max(c for _, c in logs)
    subdivisions = max(1, math.ceil(math.sqrt(curvature / epsilon)))
    best, best_t = -math.inf, None
    for j in range(subdivisions + 1):
        t = j / subdivisions
        value = logsumexp((1 + t) * a + (1 - t * t) * c for a, c in logs)
        if value > best:
            best, best_t = value, t
    return {
        "log_grid_value": best,
        "log_upper_from_mesh": best + curvature / subdivisions**2,
        "grid_points": subdivisions + 1,
        "maximizing_grid_t": best_t,
        "exact_arithmetic_log_mesh_error": curvature / subdivisions**2,
    }


def analyze(ds, multiplicities, epsilon=1e-3):
    ds = list(ds)
    s = len(ds)
    if not ds or any(not isinstance(d, int) or d < 1 for d in ds):
        raise ValueError("d must be a nonempty list of positive integers")
    if len(multiplicities) != s or any(len(row) != s for row in multiplicities):
        raise ValueError("m must be a square matrix with len(d) rows")
    if any(not isinstance(m, int) or m < 0 for row in multiplicities for m in row):
        raise ValueError("multiplicities must be nonnegative integers")
    outgoing = [sum(multiplicities[i][j] * ds[j] for j in range(s)) for i in range(s)]
    incoming = [sum(multiplicities[j][i] * ds[j] for j in range(s)) for i in range(s)]
    dim_s = sum(d * d for d in ds)
    dim_j = sum(d * r for d, r in zip(ds, outgoing))
    assert dim_j == sum(d * c for d, c in zip(ds, incoming))
    dim = dim_s + dim_j
    if dim < 2:
        raise ValueError("the asymptotic normalization requires dimension >= 2")
    log_q = logsumexp(2.25 * math.log(d) for d in ds)
    left = batch_grid(zip(ds, outgoing), epsilon)
    right = batch_grid(zip(ds, incoming), epsilon)
    lower = max([log_q] + [b["log_grid_value"] for b in (left, right)
                           if b["log_grid_value"] is not None])
    upper = max([log_q] + [b["log_upper_from_mesh"] for b in (left, right)
                           if b["log_upper_from_mesh"] is not None])
    log_h = logsumexp([log_q] + [log_weight(d, r) for d, r in zip(ds, outgoing) if r]
                     + [log_weight(d, c) for d, c in zip(ds, incoming) if c])
    q = log_q / math.log(dim)
    return {
        "dimension": dim,
        "semisimple_dimension": dim_s,
        "radical_dimension": dim_j,
        "outgoing_widths": outgoing,
        "incoming_widths": incoming,
        "log_Q": log_q,
        "q": q,
        "sharp_worst_case_frontier_Psi": psi(q),
        "left_batch": left,
        "right_batch": right,
        "log_B_grid": lower,
        "log_B_upper_from_mesh": upper,
        "log_H": log_h,
        "B_exponent_relative_to_D_grid": lower / math.log(dim),
        "arank_log_upper_3B": upper + math.log(3),
        "precision_scope": "Binary floating-point diagnostics. Mesh bounds assume exact real arithmetic.",
    }


def exact_fixed_example(a, c):
    """For M_(n^a) x F with Mat_(n^a,n^c) radical."""
    a, c = Fraction(a), Fraction(c)
    if a < 0 or c < 0:
        raise ValueError("nonnegative exponents required")
    delta = max(2 * a, a + c)
    if not delta:
        raise ValueError("a growing family is required")
    quotient = Fraction(9, 4) * a
    product = max(quotient, omega_square(a, c), a + c)
    q = quotient / delta
    frontier = 1 + 4 * q * q / (9 * (9 - 4 * q))
    return {key: str(value) for key, value in {
        "a": a, "c": c, "dimension_exponent": delta,
        "quotient_exponent": quotient, "product_exponent": product,
        "q": q, "product_exponent_in_D": product / delta,
        "Psi(q)": frontier,
    }.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help='JSON with keys "d" and "m"')
    parser.add_argument("--output", type=Path)
    parser.add_argument("--epsilon", type=float, default=1e-3)
    args = parser.parse_args()
    if args.input:
        data = json.loads(args.input.read_text())
        result = analyze(data["d"], data["m"], args.epsilon)
    else:
        result = {
            "exact_49_over_45_example": exact_fixed_example(4, 5),
            "exact_25_over_24_example": exact_fixed_example(1, 2),
            "finite_n_2_headline_example": analyze([16, 1], [[0, 32], [0, 0]], args.epsilon),
        }
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
