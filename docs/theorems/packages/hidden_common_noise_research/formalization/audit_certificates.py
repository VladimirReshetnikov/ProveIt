#!/usr/bin/env python3
"""Exact rational certificate for a biased-mixture counterexample.

This is not a formal verification of the main theorem. It uses only Python's
arbitrary-precision integers and fractions to certify the two stated entropy
inequalities. No floating-point calculation is used in the proof checks.
"""

from fractions import Fraction as Q
import json


def psi_bounds(x: Q, terms: int = 100) -> tuple[Q, Q]:
    """Bounds for psi(x), using its nonnegative even-power series.

    psi(x) = sum_{j>=1} x^(2j)/(2j(2j-1)). The remaining denominators
    are at least (2J+2)(2J+1), giving the displayed geometric tail bound.
    """
    if not -1 < x < 1:
        raise ValueError("This certificate uses interior arguments only")
    x2 = x*x
    power = x2
    total = Q(0)
    for j in range(1, terms+1):
        total += power / (2*j*(2*j-1))
        power *= x2
    tail = power / ((2*terms+2)*(2*terms+1)*(1-x2))
    return total, total+tail


def info_bounds(values: list[Q]) -> tuple[Q, Q]:
    mean = sum(values, Q(0))/len(values)
    lo, hi = psi_bounds(mean)
    intervals = [psi_bounds(x) for x in values]
    return (sum((p[0] for p in intervals), Q(0))/len(values)-hi,
            sum((p[1] for p in intervals), Q(0))/len(values)-lo)


def main() -> None:
    mean = Q(1, 2)
    epsilon = Q(1, 100)
    direction = [Q(1), Q(1), Q(1), Q(-3)]
    full = [mean+epsilon*x for x in direction]
    half = [mean+epsilon*x/2 for x in direction]
    assert sum(full)/4 == mean == sum(half)/4
    assert all(-1 < x < 1 for x in full+half)
    # The half vector is exactly (T_0 + T_1)/2 applied to the full vector.
    assert half == [(x+mean)/2 for x in full]

    full_lo, full_hi = info_bounds(full)
    half_lo, half_hi = info_bounds(half)
    upper_full_radius = Q(19914, 10**6)
    lower_half_radius = Q(9978, 10**6)
    psi_upper_lo, _ = psi_bounds(upper_full_radius)
    _, psi_lower_hi = psi_bounds(lower_half_radius)

    # psi is strictly increasing on [0,1]. These imply R_full < .019914
    # and R_half > .009978, respectively.
    assert 0 < full_lo <= full_hi < psi_upper_lo
    assert psi_lower_hi < half_lo <= half_hi
    gap_lower = lower_half_radius-upper_full_radius/2
    assert gap_lower == Q(21, 10**6)

    result = {
        "status": "PASS",
        "arithmetic": "exact fractions; positive series and geometric remainder",
        "mean": str(mean),
        "input": [str(x) for x in full],
        "mixture_output": [str(x) for x in half],
        "mixture": "(delta_0 + delta_1)/2",
        "input_radius_strict_upper_bound": str(upper_full_radius),
        "output_radius_strict_lower_bound": str(lower_half_radius),
        "radius_profile_violation_strict_lower_bound": str(gap_lower),
        "series_terms": 100,
        "scope": "biased-mixture counterexample only; not a Lean proof"
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
