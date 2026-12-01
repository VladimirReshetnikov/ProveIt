#!/usr/bin/env python3
r"""Independent floating-point Fourier diagnostic for the four reference energies.

This script uses NumPy/SciPy and direct Fourier coefficients of balls, disks,
and intervals. It does not use Robin constants, an Ewald sum, the eta product,
or the arithmetic routines in certify_constants.py.

These are independent numerical consistency checks, NOT a sign certificate.
The tail inequalities below are mathematically derived bounds for exact sums,
but finite sums, special functions, and displayed bounds are evaluated in
ordinary floating-point arithmetic. The rigorous sign proof is supplied by
certify_constants.py and constants_certificate.json.

Normalization: Q(E) = sum_{k != 0} |hat(1_E)(k)|^2/(4*pi^2*|k|^2).

Tail derivations for an infinity-norm cutoff M >= 1:

BALL, radius R in three dimensions:
  hat(1_B)(k) = 4*pi*(sin t-t*cos t)/(2*pi*|k|)^3,
  t = 2*pi*R*|k|.
  Since (sin t-t*cos t)^2 <= 1+t^2, each energy summand is
  <= R^2/(4*pi^4*|k|^6) + 1/(16*pi^6*|k|^8).
  The shell |k|_infinity=j contains 24*j^2+2 points, and |k|>=j.
  Using sum_{j>M} j^(-p) <= M^(1-p)/(p-1) gives
    tail <= R^2/(4*pi^4)*(8/M^3+2/(5*M^5))
             +1/(16*pi^6)*(24/(5*M^5)+2/(7*M^7)).

CYLINDER, radius r and axial period one:
  Only axial frequency zero survives. The disk coefficient is
  r*J_1(2*pi*r*|k|)/|k| for k in Z^2\{0}.
  The elementary integral representation of integer-order Bessel functions
  implies |J_1(t)|<=1. The shell count is 8*j, hence
    tail <= r^2/(4*pi^2)*8*sum_{j>M} j^(-3)
          <= r^2/(pi^2*M^2).
  This intentionally coarse bound avoids an asymptotic Bessel estimate.

SLAB, width v:
  Only its normal frequency survives. Summing the positive/negative pair,
  Q = sum_{n>=1} sin(pi*n*v)^2/(2*pi^4*n^4).
  Therefore tail <= 1/(6*pi^4*M^3).

Run from any directory:
  python3 code/check_fourier.py
Optional arguments select the certificate, output path, and cutoffs.
"""

from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
import json
import math
from pathlib import Path

import numpy as np
import scipy
from scipy.special import j1


def shell_multiplicities(dimension: int, cutoff: int) -> tuple[np.ndarray, np.ndarray]:
    """Squared Euclidean norms and exact integer multiplicities in a cube."""
    coordinates = np.arange(-cutoff, cutoff + 1, dtype=np.int64)
    squares = coordinates * coordinates
    pair_squares = (squares[:, None] + squares[None, :]).ravel()
    if dimension == 2:
        counts = np.bincount(pair_squares, minlength=2 * cutoff * cutoff + 1)
    elif dimension == 3:
        counts = np.zeros(3 * cutoff * cutoff + 1, dtype=np.int64)
        for square in squares:
            counts += np.bincount(pair_squares + square, minlength=len(counts))
    else:
        raise ValueError("only dimensions two and three are used")
    counts[0] = 0
    norms_squared = np.flatnonzero(counts)
    return norms_squared, counts[norms_squared]


def ball_energy(radius: float, cutoff: int) -> tuple[float, float, int]:
    squared, multiplicities = shell_multiplicities(3, cutoff)
    norms = np.sqrt(squared.astype(np.float64))
    t = 2.0 * math.pi * radius * norms
    coefficients = 4.0 * math.pi * (np.sin(t) - t * np.cos(t)) / (2.0 * math.pi * norms) ** 3
    terms = multiplicities * coefficients ** 2 / (4.0 * math.pi ** 2 * squared)
    partial = math.fsum(terms)
    m = float(cutoff)
    tail = (radius ** 2 / (4.0 * math.pi ** 4) * (8.0 / m ** 3 + 2.0 / (5.0 * m ** 5))
            + 1.0 / (16.0 * math.pi ** 6) * (24.0 / (5.0 * m ** 5) + 2.0 / (7.0 * m ** 7)))
    return partial, tail, int(np.sum(multiplicities))


def cylinder_energy(radius: float, cutoff: int) -> tuple[float, float, int]:
    squared, multiplicities = shell_multiplicities(2, cutoff)
    norms = np.sqrt(squared.astype(np.float64))
    coefficients = radius * j1(2.0 * math.pi * radius * norms) / norms
    terms = multiplicities * coefficients ** 2 / (4.0 * math.pi ** 2 * squared)
    partial = math.fsum(terms)
    tail = radius ** 2 / (math.pi ** 2 * cutoff ** 2)
    return partial, tail, int(np.sum(multiplicities))


def slab_energy(width: float, cutoff: int) -> tuple[float, float, int]:
    n = np.arange(1, cutoff + 1, dtype=np.float64)
    terms = np.sin(math.pi * n * width) ** 2 / (2.0 * math.pi ** 4 * n ** 4)
    partial = math.fsum(terms)
    tail = 1.0 / (6.0 * math.pi ** 4 * cutoff ** 3)
    return partial, tail, 2 * cutoff


def compare(name: str, partial: float, tail: float, frequencies: int,
            cutoff: int, certificate: dict, slack: float) -> dict:
    certified = certificate["intervals"][name]
    with localcontext() as context:
        context.prec = 80
        lower_decimal = Decimal(certified["lower"])
        upper_decimal = Decimal(certified["upper"])
        midpoint = float((lower_decimal + upper_decimal) / 2)
    lower = float(lower_decimal)
    upper = float(upper_decimal)
    agrees = (partial <= upper + slack and partial + tail >= lower - slack)
    return {
        "certificate_entry": name,
        "infinity_norm_cutoff": cutoff,
        "number_of_nonzero_frequencies": frequencies,
        "fourier_partial_sum_float": partial,
        "analytic_tail_bound_evaluated_as_float": tail,
        "diagnostic_lower_float": partial,
        "diagnostic_upper_float": partial + tail,
        "reference_interval_decimal": certified,
        "reference_midpoint_float": midpoint,
        "reference_minus_partial_float": midpoint - partial,
        "roundoff_slack_for_diagnostic_only": slack,
        "consistent_with_reference": agrees,
    }


def main() -> None:
    project = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--certificate", type=Path, default=project / "data" / "constants_certificate.json")
    parser.add_argument("--output", type=Path, default=project / "data" / "fourier_check.json")
    parser.add_argument("--ball-cutoff", type=int, default=64)
    parser.add_argument("--cylinder-cutoff", type=int, default=256)
    parser.add_argument("--slab-cutoff", type=int, default=256)
    args = parser.parse_args()
    if min(args.ball_cutoff, args.cylinder_cutoff, args.slab_cutoff) < 1:
        parser.error("all cutoffs must be positive")

    certificate = json.loads(args.certificate.read_text(encoding="utf-8"))
    # This tolerance is only a diagnostic convenience; it is not an error proof.
    slack = 1e-13
    cases = []
    for name, method, radius, cutoff in [
        ("Q_ball_at_first_transition", ball_energy, 1.0 / 3.0, args.ball_cutoff),
        ("Q_cylinder_at_first_transition", cylinder_energy, 2.0 / 9.0, args.cylinder_cutoff),
        ("Q_cylinder_at_second_transition", cylinder_energy, 1.0 / math.pi, args.cylinder_cutoff),
        ("Q_slab_at_second_transition", slab_energy, 1.0 / math.pi, args.slab_cutoff),
    ]:
        partial, tail, frequencies = method(radius, cutoff)
        cases.append(compare(name, partial, tail, frequencies, cutoff, certificate, slack))

    result = {
        "description": "Independent direct-Fourier consistency diagnostics for four torus energies",
        "status": "floating-point diagnostic; NOT a rigorous sign certificate",
        "normalization": "Q(E)=sum_{k!=0}|hat(1_E)(k)|^2/(4*pi^2*|k|^2)",
        "independence": "No Robin constants, Ewald/eta sums, or interval-arithmetic routines are used",
        "numpy_version": np.__version__,
        "scipy_version": scipy.__version__,
        "all_consistency_checks_passed": all(case["consistent_with_reference"] for case in cases),
        "cases": cases,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    if not result["all_consistency_checks_passed"]:
        raise SystemExit("A direct Fourier diagnostic disagrees with the reference certificate.")


if __name__ == "__main__":
    main()
