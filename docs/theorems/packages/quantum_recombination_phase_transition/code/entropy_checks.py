#!/usr/bin/env python3
"""Deterministic numerical diagnostics for biased-recombination entropy.

The proof is analytic; these calculations are consistency checks only.
Dependencies: Python 3 and mpmath.  Default output: entropy_checks.json.
Run: python3 entropy_checks.py --output entropy_checks.json
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import mpmath as mp


mp.mp.dps = 90
P = mp.mpf(3) / 4
Q = 1 - P
Y0, Y1 = -mp.log(P), -mp.log(Q)


def number(x: mp.mpf, digits: int = 28) -> str:
    """JSON stores decimal strings, preserving more than binary64 accuracy."""
    return mp.nstr(x, digits)


def normal_cdf(z: mp.mpf) -> mp.mpf:
    return (1 + mp.erf(z / mp.sqrt(2))) / 2


def escort(a: mp.mpf) -> tuple[mp.mpf, mp.mpf, mp.mpf]:
    z = P**a + Q**a
    q0 = P**a / z
    h = q0 * Y0 + (1 - q0) * Y1
    variance = q0 * (1 - q0) * (Y1 - Y0) ** 2
    return z, h, variance


Z2, H2, V2 = escort(mp.mpf(2))
_, H, V = escort(mp.mpf(1))
_, H0, V0 = escort(mp.mpf(0))


def k_kernel(n: int, u: mp.mpf) -> mp.mpf:
    """Exact finite-n formula, evaluated without tiny-u cancellation."""
    if u == 0:
        return mp.mpf(0)
    if u == 1:
        return mp.mpf(1)
    x = n * u
    if x < mp.mpf("0.01"):
        # k_n(u) = sum_{ell>=1} (-1)^(ell+1) C(n,ell+1)u^ell/(n-1).
        term = n * u / 2
        total = term
        ell = 1
        while ell < n - 1:
            term *= -(n - ell - 1) * u / (ell + 2)
            total += term
            ell += 1
            if abs(term) < abs(total) * mp.eps:
                break
            if ell > 1000:
                raise ArithmeticError("Unexpectedly slow kernel series")
        return total
    return (mp.mpf(n) / (n - 1)) * (
        1 + mp.expm1(n * mp.log1p(-u)) / x
    )


def exact_entropy(n: int, t: int) -> dict[str, mp.mpf]:
    """Binary donor exact sum: only t+1 distinct word probabilities."""
    eta = mp.mpf(0)
    occupied = mp.mpf(0)
    min_late = mp.mpf(0)
    min_early = mp.mpf(0)
    poisson = mp.mpf(0)
    for j in range(t + 1):
        u = P ** (t - j) * Q**j
        multiplicity = mp.binomial(t, j)
        mass = multiplicity * u
        x = n * u
        occ = mp.mpf(1) if u == 1 else -mp.expm1(n * mp.log1p(-u))
        eta += mass * k_kernel(n, u)
        occupied += multiplicity * occ
        min_late += mass * min(1, x)
        min_early += mass * min(1, 1 / x)
        # 1 + expm1(-x)/x also needs a small-x series.
        if x < mp.mpf("0.01"):
            g = mp.mpf(0)
            term = x / 2
            ell = 1
            while True:
                g += term
                term *= -x / (ell + 2)
                ell += 1
                if abs(term) < max(abs(g), mp.mpf("1e-200")) * mp.eps:
                    break
        else:
            g = 1 + mp.expm1(-x) / x
        poisson += mass * g
    delta = (occupied - 1) / (n - 1)
    tolerance = mp.mpf("1e-72")
    assert abs(eta + delta - 1) < tolerance
    lower_late = (1 - mp.exp(-1)) / 2
    lower_early = (1 - mp.exp(-1)) * (1 - Z2) / (2 - Z2)
    assert eta + tolerance >= lower_late * min_late
    assert eta <= min_late + tolerance
    assert abs(eta - poisson) <= mp.mpf(1) / (n - 1) + tolerance
    if t >= 1:
        assert delta + tolerance >= lower_early * min_early
        assert delta <= 2 * min_early + tolerance
    return {"eta": eta, "deficit": delta, "occupied": occupied}


def rate(c: mp.mpf, late: bool) -> tuple[mp.mpf, mp.mpf]:
    """Optimize the proved one-variable concave rate function by bisection."""
    if late:
        if c * H <= 1:
            return mp.mpf(0), mp.mpf(0)
        if c * H2 >= 1:
            return c * (-mp.log(Z2)) - 1, mp.mpf(1)
        lo, hi = mp.mpf(0), mp.mpf(1)
        for _ in range(160):
            s = (lo + hi) / 2
            _, h, _ = escort(1 + s)
            if c * h > 1:
                lo = s
            else:
                hi = s
        s = (lo + hi) / 2
        return -s - c * mp.log(P ** (1 + s) + Q ** (1 + s)), s
    if c * H >= 1:
        return mp.mpf(0), mp.mpf(0)
    if c * H0 <= 1:
        return 1 - c * mp.log(2), mp.mpf(1)
    lo, hi = mp.mpf(0), mp.mpf(1)
    for _ in range(160):
        s = (lo + hi) / 2
        _, h, _ = escort(1 - s)
        if c * h < 1:
            lo = s
        else:
            hi = s
    s = (lo + hi) / 2
    return s - c * mp.log(P ** (1 - s) + Q ** (1 - s)), s


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("entropy_checks.json"))
    args = parser.parse_args()

    shannon_rows = []
    for exponent in range(3, 13):
        n = 10**exponent
        L = mp.log(n)
        for z in [-2, -1, 0, 1, 2]:
            t = max(1, int(mp.nint(L / H + z * mp.sqrt(V * L / H**3))))
            values = exact_entropy(n, t)
            z_actual = (t * H - L) / mp.sqrt(t * V)
            approximation = normal_cdf(-z_actual)
            shannon_rows.append({
                "n": n, "t": t, "target_z": z,
                "actual_standardized_offset": number(z_actual),
                "eta": number(values["eta"]),
                "normal_approximation_at_actual_integer_t": number(approximation),
                "absolute_error": number(abs(values["eta"] - approximation)),
            })

    rate_rows = []
    for exponent in [3, 6, 9, 12]:
        n = 10**exponent
        L = mp.log(n)
        for c in [mp.mpf("0.8"), 1 / H0, mp.mpf("1.4"), 1 / H,
                  mp.mpf("2.0"), 1 / H2, mp.mpf("3.0"), mp.mpf("4.0")]:
            t = max(1, int(mp.nint(c * L)))
            actual_c = mp.mpf(t) / L
            values = exact_entropy(n, t)
            late_rate, late_s = rate(actual_c, True)
            early_rate, early_s = rate(actual_c, False)
            rate_rows.append({
                "n": n, "t": t, "target_c": number(c),
                "actual_c": number(actual_c),
                "eta": number(values["eta"]), "deficit": number(values["deficit"]),
                "observed_late_exponent": number(-mp.log(values["eta"]) / L),
                "rate_late_at_actual_c": number(late_rate),
                "optimizer_late_s": number(late_s),
                "observed_early_exponent": number(-mp.log(values["deficit"]) / L),
                "rate_early_at_actual_c": number(early_rate),
                "optimizer_early_s": number(early_s),
            })

    tilted_rows = []
    for exponent in [3, 6, 9, 12]:
        n = 10**exponent
        L = mp.log(n)
        for a, h, variance in [(0, H0, V0), (2, H2, V2)]:
            for z in [-1, 0, 1]:
                t = max(1, int(mp.nint(L / h + z * mp.sqrt(variance * L / h**3))))
                values = exact_entropy(n, t)
                actual_z = (t * h - L) / mp.sqrt(t * variance)
                if a == 2:
                    normalized = values["eta"] / (mp.mpf(n) * Z2**t / 2)
                    target = normal_cdf(actual_z)
                else:
                    normalized = values["deficit"] / (mp.mpf(2)**t / n)
                    target = normal_cdf(-actual_z)
                tilted_rows.append({
                    "escort_a": a, "n": n, "t": t, "target_z": z,
                    "actual_standardized_offset": number(actual_z),
                    "normalized_exact_coefficient": number(normalized),
                    "normal_approximation_at_actual_integer_t": number(target),
                })

    payload = {
        "purpose": "Deterministic numerical diagnostics, not a proof",
        "arithmetic": "mpmath with 90 decimal digits; stable finite-n kernels",
        "p": ["3/4", "1/4"],
        "parameters": {
            "H": number(H), "V": number(V), "h_0": number(H0), "v_0": number(V0),
            "h_2": number(H2), "v_2": number(V2), "Z_2": number(Z2),
            "saturation_c": number(1 / H0), "shannon_c": number(1 / H),
            "collision_c": number(1 / H2),
        },
        "validated_identities": [
            "eta + deficit = 1 to absolute error < 1e-72",
            "late and early multiplicative kernel comparisons",
            "uniform Poisson-kernel absolute error <= 1/(n-1)",
        ],
        "shannon_window": shannon_rows,
        "logarithmic_rates": rate_rows,
        "escort_windows": tilted_rows,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.output}: {len(shannon_rows)} Shannon-window rows, "
          f"{len(rate_rows)} rate rows, {len(tilted_rows)} escort-window rows.")
    print("All deterministic identity and inequality diagnostics passed.")
    print("Thresholds c=t/log n: saturation=" + number(1 / H0, 12)
          + ", Shannon=" + number(1 / H, 12)
          + ", collision=" + number(1 / H2, 12))
    for exponent in [3, 6, 9, 12]:
        errors = [mp.mpf(row["absolute_error"]) for row in shannon_rows
                  if row["n"] == 10**exponent]
        print(f"n=10^{exponent}: max sampled Shannon-window error="
              + number(max(errors), 10))


if __name__ == "__main__":
    main()
