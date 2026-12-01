#!/usr/bin/env python3
"""Exact rational checks and arbitrary-precision diagnostics for paper.tex.

The asymptotic theorems are proved in the paper. These computations are
independent checks of finite formulas, not a substitute for those proofs.
Only the Python standard library is needed for --exact-only.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
import json
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def stirling_table(n):
    table = [[0] * (n + 1) for _ in range(n + 1)]
    table[0][0] = 1
    for j in range(1, n + 1):
        for k in range(1, j + 1):
            table[j][k] = table[j - 1][k - 1] + k * table[j - 1][k]
    return table


def moments_from_powers(n, eps, powers):
    """E T^j for independent Bernoulli(eps) donor bits; exact if rational."""
    st = stirling_table(n)
    cumulants = [eps * 0] * (n + 1)
    for j in range(1, n + 1):
        cumulants[j] = powers[j] * sum(
            (-1) ** (k - 1) * factorial(k - 1) * st[j][k] * eps**k
            for k in range(1, j + 1)
        )
    moments = [eps * 0 + 1]
    for j in range(1, n + 1):
        moments.append(sum(comb(j - 1, k - 1) * cumulants[k]
                           * moments[j - k] for k in range(1, j + 1)))
    return moments


def diagonals_from_moments(n, moments):
    return [sum((-1)**j * comb(n - k, j) * moments[k + j]
                for j in range(n - k + 1)) for k in range(n + 1)]


def donor_weights(p, t):
    weights = [Fraction(1)]
    for _ in range(t):
        weights = [w * q for w in weights for q in p]
    return weights


def direct_diagonals(n, eps, weights):
    """Independent exact enumeration over donor bits, not cumulants."""
    out = [Fraction(0)] * (n + 1)
    for bits in product((0, 1), repeat=len(weights)):
        count = sum(bits)
        mass = eps**count * (1 - eps)**(len(weights) - count)
        theta = sum((w for w, bit in zip(weights, bits) if bit), Fraction(0))
        for k in range(n + 1):
            out[k] += mass * theta**k * (1 - theta)**(n - k)
    return out


def exact_checks():
    cases = 0
    for n in range(2, 7):
        for p in ((Fraction(1, 2), Fraction(1, 2)),
                  (Fraction(3, 4), Fraction(1, 4))):
            for t in range(3):
                eps = Fraction(1, 17)
                weights = donor_weights(p, t)
                powers = [Fraction(0)] + [sum(w**k for w in weights)
                                          for k in range(1, n + 1)]
                moments = moments_from_powers(n, eps, powers)
                ds = diagonals_from_moments(n, moments)
                assert ds == direct_diagonals(n, eps, weights)
                assert sum(comb(n, k) * ds[k] for k in range(n + 1)) == 1
                assert all(x >= 0 for x in ds)
                assert sum(comb(n - 1, k - 1) * ds[k]
                           for k in range(1, n + 1)) == eps
                z2 = powers[n]**2 * eps * (1 - eps)
                assert z2 <= ds[0] * ds[n]
                cases += 1

    # A rational, finite example: three qubits, four uniform binary rounds.
    n, t, eps = 3, 4, Fraction(1, 10000)
    p = (Fraction(1, 2), Fraction(1, 2))
    powers = [Fraction(0)] + [(sum(q**k for q in p))**t
                              for k in range(1, n + 1)]
    ds = diagonals_from_moments(n, moments_from_powers(n, eps, powers))
    z2 = powers[n]**2 * eps * (1 - eps)
    cut2 = ds[1] * ds[2]
    assert cut2 < z2 < 9 * cut2
    return {
        "method": "Python fractions.Fraction, exact rational arithmetic",
        "moment_formula_cases": cases,
        "all_exact_checks_passed": True,
        "three_qubit_example": {
            "p": ["1/2", "1/2"], "rounds": t, "epsilon": str(eps),
            "diagonal_per_word_by_hamming_weight": [str(x) for x in ds],
            "corner_coherence_squared": str(z2),
            "single_cut_threshold_squared": str(cut2),
            "z2_minus_cut2": str(z2 - cut2),
            "nine_cut2_minus_z2": str(9 * cut2 - z2),
            "classification": "biseparable and NPT across every nontrivial cut",
        },
    }


def scaled_diagonals(n, t, p, alpha, dps=100):
    """Return d_k/eps for 1<=k<n, avoiding tiny common factors."""
    import mpmath as mp
    mp.mp.dps = dps
    p = [mp.mpf(str(x)) for x in p]
    alpha = mp.mpf(alpha)
    eps = mp.exp(-alpha * n * n)
    st = stirling_table(n)
    powers = [mp.mpf(0)] + [sum(x**j for x in p)**t
                            for j in range(1, n + 1)]
    cscaled = [mp.mpf(0)] * (n + 1)
    for j in range(1, n + 1):
        cscaled[j] = powers[j] * sum(
            (-1)**(k - 1) * factorial(k - 1) * st[j][k] * eps**(k - 1)
            for k in range(1, j + 1))
    mscaled = [mp.mpf(0)] * (n + 1)
    for j in range(1, n + 1):
        mscaled[j] = cscaled[j] + eps * sum(
            comb(j - 1, k - 1) * cscaled[k] * mscaled[j - k]
            for k in range(1, j))
    ds = [None] + [sum((-1)**j * comb(n - k, j) * mscaled[k + j]
                      for j in range(n - k + 1)) for k in range(1, n)]
    assert all(ds[k] > 0 for k in range(1, n))
    return p, alpha, eps, powers, ds


def numerical_row(n, t, p, alpha, dps=100):
    import mpmath as mp
    p, alpha, eps, powers, ds = scaled_diagonals(n, t, p, alpha, dps)
    a = max(p)
    m = sum(x == a for x in p)
    h = -mp.log(a)
    b = h - mp.log(m)
    weighted = [mp.mpf(0)] + [mp.mpf(comb(n, k)) * mp.sqrt(ds[k] * ds[n-k])
                              for k in range(1, n)]
    Dscaled = sum(weighted) / 2
    log_ratio = alpha*n*n/2 + mp.log(powers[n]) + mp.log1p(-eps)/2 - mp.log(Dscaled)
    log_balanced = (n - 1) * mp.log(2)
    log_singleton = mp.log(n) + t*b/2
    log_sum = max(log_balanced, log_singleton) + mp.log1p(
        mp.exp(-abs(log_balanced - log_singleton)))
    predicted = (alpha*n*n - n*h*t)/2 - log_sum
    cut_mass = (weighted[1] + weighted[-1]) / sum(weighted)
    predicted_edge = 1 / (1 + mp.exp(log_balanced - log_singleton))
    return {
        "n": n, "t": t, "p": [str(x) for x in p], "alpha": str(alpha),
        "precision_decimal_digits": dps,
        "log_z_over_D": float(log_ratio),
        "two_term_prediction": float(predicted),
        "absolute_log_error": float(abs(log_ratio - predicted)),
        "singleton_contribution_fraction": float(cut_mass),
        "asymptotic_singleton_fraction": float(predicted_edge),
        "GME": bool(log_ratio > 0),
    }


def numerical_checks():
    import mpmath as mp
    mp.mp.dps = 100
    rows = []
    for p in (("0.75", "0.25"), ("0.4", "0.4", "0.2"), ("0.5", "0.5")):
        a = max(map(mp.mpf, p))
        h = -mp.log(a)
        for alpha in (mp.mpf(1), mp.mpf(2)):
            for n in (16, 32, 64, 128):
                center = alpha*n/h
                offsets = (-2*mp.log(2)/h, -alpha/h, mp.mpf(0))
                times = sorted({max(1, int(mp.floor(center + off))) for off in offsets})
                for t in times:
                    rows.append(numerical_row(n, t, p, alpha))
    # Check precision stability on a genuinely nontrivial finite case.
    low = numerical_row(32, 106, ("0.75", "0.25"), "1", 80)
    high = numerical_row(32, 106, ("0.75", "0.25"), "1", 150)
    assert abs(low["log_z_over_D"] - high["log_z_over_D"]) < 1e-12
    return {"description": "Finite moment computations; no asymptotic theorem inferred from samples",
            "precision_stability_passed": True, "rows": rows}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--exact-only", action="store_true")
    args = parser.parse_args()
    out = ROOT / "results"
    out.mkdir(exist_ok=True)
    exact = exact_checks()
    (out / "exact_certificates.json").write_text(json.dumps(exact, indent=2) + "\n")
    print(f"Exact rational checks passed: {exact['moment_formula_cases']} cases.")
    print("Certified three-qubit output is biseparable and NPT across all cuts.")
    if not args.exact_only:
        numeric = numerical_checks()
        (out / "entanglement_diagnostics.json").write_text(json.dumps(numeric, indent=2) + "\n")
        print(f"High-precision entanglement diagnostics: {len(numeric['rows'])} rows.")
        print("80/150-digit precision cross-check passed.")


if __name__ == "__main__":
    main()
