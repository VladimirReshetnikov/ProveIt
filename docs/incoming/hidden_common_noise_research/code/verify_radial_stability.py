#!/usr/bin/env python3
"""Independent high-precision checks of quantitative radial stability.

Run: python code/verify_radial_stability.py

The assertions tested are
  c R(u)-R(cu) >= c(1-c) Var(u^2)/(256 R(u)),
and, for balanced inputs,
  psi(c R(u))-E psi(cu) >= c^2(1-c) Var(u^2)/512.

These numerical checks do not constitute a proof. In particular, the stated
constants come from the manuscript's analytic argument, not these experiments.
Small amplitudes and c close to zero or one are computed with 90 decimal digits
and a cancellation-free power series for psi near zero.

Dependencies: Python 3.10+, numpy, mpmath.
"""

from __future__ import annotations

import argparse
from collections import Counter
from decimal import Decimal
import json
from pathlib import Path
import platform

import mpmath as mp
import numpy as np


SEED = 31415926
DECIMAL_DIGITS = 90
mp.mp.dps = DECIMAL_DIGITS
LOG2 = mp.log(2)
INVERSE_RELATIVE_TOLERANCE = mp.mpf("1e-73")
INEQUALITY_RELATIVE_TOLERANCE = mp.mpf("1e-30")
EQUALITY_NORMALIZED_TOLERANCE = mp.mpf("1e-55")


def psi(x):
    x = abs(mp.mpf(x))
    if x == 0:
        return mp.mpf(0)
    if x == 1:
        return LOG2
    if not 0 < x < 1:
        raise ValueError(f"psi argument outside its domain: {x}")
    if x < mp.mpf("0.1"):
        power = x*x
        square = power
        total = mp.mpf(0)
        for k in range(1, 1000):
            term = power/(2*k*(2*k-1))
            total += term
            if abs(term) < abs(total)*mp.mpf("1e-94"):
                return total
            power *= square
        raise ArithmeticError("psi series did not converge")
    return ((1+x)*mp.log1p(x)+(1-x)*mp.log1p(-x))/2


def inverse_psi(y):
    y = mp.mpf(y)
    if y <= 0:
        if y < -mp.mpf("1e-85"):
            raise ValueError("negative inverse argument")
        return mp.mpf(0)
    if y >= LOG2:
        if y > LOG2+mp.mpf("1e-85"):
            raise ValueError("inverse argument exceeds log(2)")
        return mp.mpf(1)
    lo, hi = mp.mpf(0), mp.mpf(1)
    x = min(mp.sqrt(2*y), mp.mpf("0.99"))
    for _ in range(350):
        residual = psi(x)-y
        if abs(residual) <= INVERSE_RELATIVE_TOLERANCE*y:
            return x
        if residual > 0:
            hi = x
        else:
            lo = x
        proposal = x-residual/mp.atanh(x)
        x = proposal if lo < proposal < hi else (lo+hi)/2
    raise ArithmeticError("inverse did not reach the requested precision")


def as_decimal(value):
    return repr(float(value))


def endpoint_c(exponent, near_one):
    epsilon = Decimal(10) ** (-int(exponent))
    return str(Decimal(1)-epsilon if near_one else epsilon)


def build_cases():
    rng = np.random.default_rng(SEED)
    cases = []

    def add(group, values, raw_weights, c, balanced, weighted):
        cases.append({"id": len(cases), "group": group,
                      "values": [as_decimal(x) for x in values],
                      "raw_weights": [as_decimal(w) for w in raw_weights],
                      "c": c if isinstance(c, str) else as_decimal(c),
                      "balanced": bool(balanced), "weighted": bool(weighted)})

    def weights(size, weighted):
        return np.maximum(rng.gamma(0.7, 1.0, size=size), 1e-15) if weighted else np.ones(size)

    for index in range(1000):
        size = int(rng.integers(1, 33))
        weighted = index % 2 == 0
        values = rng.uniform(-1, 1, size=size)*rng.uniform(0.03, 1)
        add("general", values, weights(size, weighted), rng.uniform(.005, .995), False, weighted)

    for index in range(600):
        pairs = int(rng.integers(1, 17))
        weighted = index % 2 == 0
        magnitude = rng.uniform(.03, .98, size=pairs)
        raw = weights(pairs, weighted)
        add("balanced", np.r_[magnitude, -magnitude], np.r_[raw, raw],
            rng.uniform(.005, .995), True, weighted)

    for index in range(200):
        balanced = index % 2 == 0
        weighted = index % 3 != 0
        amplitude = 10.0**(-(3+index % 10))
        c = ["0.1", "0.5", "0.9", "0.00000001", "0.99999999"][index % 5]
        if balanced:
            pairs = int(rng.integers(2, 17))
            magnitude = amplitude*rng.uniform(.1, 1.0, size=pairs)
            raw = weights(pairs, weighted)
            add("small_amplitude", np.r_[magnitude, -magnitude], np.r_[raw, raw], c, True, weighted)
        else:
            size = int(rng.integers(2, 33))
            add("small_amplitude", amplitude*rng.uniform(-1, 1, size=size),
                weights(size, weighted), c, False, weighted)

    for index in range(120):
        balanced = index % 2 == 0
        weighted = index % 3 != 0
        c = endpoint_c(1+index % 12, near_one=index % 4 < 2)
        if balanced:
            pairs = int(rng.integers(3, 17))
            magnitude = rng.uniform(.2, 1.0, size=pairs)
            magnitude[0], magnitude[1] = 1.0, 0.0
            raw = weights(pairs, weighted)
            add("boundary_and_endpoints", np.r_[magnitude, -magnitude], np.r_[raw, raw], c, True, weighted)
        else:
            size = int(rng.integers(4, 33))
            values = rng.uniform(-1, 1, size=size)
            values[:3] = [1.0, -1.0, 0.0]
            add("boundary_and_endpoints", values, weights(size, weighted), c, False, weighted)

    for index in range(80):
        balanced = index % 2 == 0
        weighted = index % 3 != 0
        amplitude = [0.2, 0.999, 1.0, 1e-12][index % 4]
        c = ["0.5", "0.000000000001", "0.999999999999", "0.3"][index % 4]
        if balanced:
            pairs = int(rng.integers(1, 17))
            raw = weights(pairs, weighted)
            magnitude = np.full(pairs, amplitude)
            add("constant_magnitude", np.r_[magnitude, -magnitude], np.r_[raw, raw], c, True, weighted)
        else:
            size = int(rng.integers(1, 33))
            add("constant_magnitude", np.full(size, amplitude), weights(size, weighted), c, False, weighted)
    assert len(cases) == 2000
    return cases


def number(x):
    return mp.nstr(x, 45)


def evaluate(cases):
    radial_min = (mp.inf, None)
    reset_min = (mp.inf, None)
    radial_equality_residual = mp.mpf(0)
    reset_equality_residual = mp.mpf(0)
    positive_variance = reset_positive_variance = 0
    constant_magnitude = reset_constant_magnitude = 0

    for case in cases:
        values = [mp.mpf(x) for x in case["values"]]
        raw = [mp.mpf(w) for w in case["raw_weights"]]
        normalizer = mp.fsum(raw)
        w = [weight/normalizer for weight in raw]
        c = mp.mpf(case["c"])
        expectation = lambda terms: mp.fsum(weight*term for weight, term in zip(w, terms))
        initial_information = expectation(psi(x) for x in values)
        M = inverse_psi(initial_information)
        scaled_information = expectation(psi(c*x) for x in values)
        scaled_M = inverse_psi(scaled_information)
        mean_square = expectation(x*x for x in values)
        variance = expectation((x*x-mean_square)**2 for x in values)
        # Exact equal-magnitude inputs may have a roundoff-sized common offset
        # in mean_square after weight normalization. Their variance is zero by
        # their exact defining data, so classify them before using the ratio.
        exact_constant_magnitude = all(abs(x) == abs(values[0]) for x in values)
        if exact_constant_magnitude:
            variance = mp.mpf(0)
        if not (M > 0 and 0 < c < 1):
            raise AssertionError("invalid sampled domain")
        radial_left = c*M-scaled_M
        radial_right = c*(1-c)*variance/(256*M)
        reset_left = psi(c*M)-scaled_information
        reset_right = c*c*(1-c)*variance/512

        if variance > 0:
            positive_variance += 1
            ratio = radial_left/radial_right
            if ratio < 1-INEQUALITY_RELATIVE_TOLERANCE:
                raise AssertionError(f"radial inequality failed for case {case['id']}: {ratio}")
            if ratio < radial_min[0]:
                radial_min = (ratio, {**case, "radius": number(M), "variance_u_squared": number(variance),
                                      "left": number(radial_left), "right": number(radial_right)})
        else:
            constant_magnitude += 1
            residual = abs(radial_left)/(c*M)
            radial_equality_residual = max(radial_equality_residual, residual)
            if residual > EQUALITY_NORMALIZED_TOLERANCE:
                raise AssertionError("radial equality residual exceeded tolerance")

        if case["balanced"]:
            mean = expectation(values)
            if abs(mean) > mp.mpf("1e-80"):
                raise AssertionError("balanced construction lost its mean-zero property")
            if variance > 0:
                reset_positive_variance += 1
                ratio = reset_left/reset_right
                if ratio < 1-INEQUALITY_RELATIVE_TOLERANCE:
                    raise AssertionError(f"reset inequality failed for case {case['id']}: {ratio}")
                if ratio < reset_min[0]:
                    reset_min = (ratio, {**case, "radius": number(M), "variance_u_squared": number(variance),
                                        "left": number(reset_left), "right": number(reset_right)})
            else:
                reset_constant_magnitude += 1
                residual = abs(reset_left)/(c*c*M*M)
                reset_equality_residual = max(reset_equality_residual, residual)
                if residual > EQUALITY_NORMALIZED_TOLERANCE:
                    raise AssertionError("reset equality residual exceeded tolerance")
    return {
        "radial": {"tested_cases": len(cases), "positive_variance_cases": positive_variance,
                   "constant_magnitude_cases": constant_magnitude,
                   "minimum_left_to_right_ratio_for_positive_variance": number(radial_min[0]),
                   "case_attaining_sample_minimum": radial_min[1],
                   "maximum_equality_residual_divided_by_cR": number(radial_equality_residual)},
        "balanced_reset_information": {"tested_cases": sum(c["balanced"] for c in cases),
                   "positive_variance_cases": reset_positive_variance,
                   "constant_magnitude_cases": reset_constant_magnitude,
                   "minimum_left_to_right_ratio_for_positive_variance": number(reset_min[0]),
                   "case_attaining_sample_minimum": reset_min[1],
                   "maximum_equality_residual_divided_by_c_squared_R_squared": number(reset_equality_residual)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1]/"artifacts/radial_verification.json")
    args = parser.parse_args()
    cases = build_cases()
    results = evaluate(cases)
    report = {
        "status": "all configured high-precision checks passed",
        "scope": "Numerical verification of sampled fields only; not a proof or an optimization of constants.",
        "seed": SEED,
        "decimal_digits": DECIMAL_DIGITS,
        "inverse_relative_tolerance": str(INVERSE_RELATIVE_TOLERANCE),
        "inequality_relative_tolerance": str(INEQUALITY_RELATIVE_TOLERANCE),
        "equality_normalized_tolerance": str(EQUALITY_NORMALIZED_TOLERANCE),
        "radial_constant": "1/256",
        "balanced_reset_constant": "1/512",
        "logarithm_base": "natural",
        "environment": {"python": platform.python_version(), "numpy": np.__version__, "mpmath": mp.__version__},
        "cases_by_group": dict(Counter(case["group"] for case in cases)),
        "weighted_cases": sum(case["weighted"] for case in cases),
        "uniform_weight_cases": sum(not case["weighted"] for case in cases),
        "smallest_sampled_amplitude_scale": "1e-12",
        "near_endpoint_c_values": "Includes c=1e-12 and c=1-1e-12; exact 0 and 1 are outside the proposition's open domain.",
        "method": "Weighted sums at 90 decimal digits; psi power series near zero; safeguarded Newton inversion; exact-decimal input strings.",
        **results,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": report["status"], "radial_cases": len(cases),
                      "balanced_reset_cases": report["balanced_reset_information"]["tested_cases"],
                      "minimum_radial_ratio": report["radial"]["minimum_left_to_right_ratio_for_positive_variance"],
                      "minimum_reset_ratio": report["balanced_reset_information"]["minimum_left_to_right_ratio_for_positive_variance"],
                      "output": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
