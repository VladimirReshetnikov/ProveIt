#!/usr/bin/env python3
"""Exact identities and stable numerical checks for biased recombination.

Run from any directory: python3 code/verify.py
Outputs are written to ../verification/ and ../data/ relative to this file.
This is computational verification of identities and numerical implementations;
it is not a formal proof of the asymptotic theorems.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import comb, factorial, log
from pathlib import Path
import json

import numpy as np
from scipy.special import gammaln, logsumexp, roots_hermitenorm
from scipy.stats import norm

ROOT = Path(__file__).resolve().parents[1]


def word_weights(p: tuple[Fraction, ...], t: int) -> list[Fraction]:
    out = []
    for word in product(range(len(p)), repeat=t):
        w = Fraction(1)
        for j in word:
            w *= p[j]
        out.append(w)
    return out


def exact_eta(n: int, p: tuple[Fraction, ...], t: int) -> Fraction:
    weights = word_weights(p, t)
    occupied = sum((1 - (1 - w) ** n for w in weights), Fraction())
    return (n - occupied) / (n - 1)


def _log_kernels(n: int, logw: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Return log f_n(w), log g_n(w) without subtracting nearly equal values.

    f_n=1-[1-(1-w)^n]/(n*w), g_n=1-f_n. In the small n*w
    regime use the convergent binomial expansion, retaining finite-n factors.
    """
    logw = np.asarray(logw, dtype=float)
    logx = log(n) + logw
    logf = np.empty_like(logx)
    logg = np.empty_like(logx)
    small = logx < -4.0
    huge = logx > 35.0
    middle = ~(small | huge)
    if np.any(small):
        x = np.exp(logx[small])
        invn = 1.0 / n
        # f_n = (x/2)(1-1/n)*[1-(x/3)(1-2/n)+...].
        polynomial = np.ones_like(x)
        falling = np.ones_like(x)
        for r in range(2, 11):
            falling *= 1.0 - r * invn
            polynomial += ((-1.0) ** (r + 1)) * (
                2.0 * falling * x ** (r - 1) / factorial(r + 1)
            )
        logf[small] = (
            logx[small] - log(2.0) + np.log1p(-invn) + np.log(polynomial)
        )
        logg[small] = np.log1p(-np.exp(logf[small]))
    if np.any(huge):
        # exp(-n*w) is far below double precision in this regime.
        logg[huge] = -logx[huge]
        logf[huge] = np.log1p(-np.exp(logg[huge]))
    if np.any(middle):
        lw = logw[middle]
        x = np.exp(logx[middle])
        w = np.exp(lw)
        with np.errstate(divide="ignore", invalid="ignore"):
            log_empty = float(n) * np.log1p(-np.minimum(w, 1.0))
        occupied = -np.expm1(log_empty)
        g = occupied / x
        # Roundoff may overshoot 1 by a few ulps only; x>=exp(-4) here.
        g = np.clip(g, 0.0, 1.0)
        logg[middle] = np.log(g)
        logf[middle] = np.log1p(-g)
    return logf, logg


def binary_logs(n: int, p: float, t: int) -> tuple[float, float]:
    """Stable log(eta), log(1-eta), exact binomial type sum up to roundoff."""
    if n < 2 or not 0.0 < p < 1.0 or t < 0:
        raise ValueError("Require n>=2, 0<p<1, t>=0")
    if t == 0:
        return 0.0, float("-inf")
    k = np.arange(t + 1, dtype=float)
    lw = k * np.log(p) + (t - k) * np.log1p(-p)
    lpmf = gammaln(t + 1) - gammaln(k + 1) - gammaln(t - k + 1) + lw
    # A normalization removes harmless cumulative gammaln rounding error.
    lpmf -= logsumexp(lpmf)
    lf, lg = _log_kernels(n, lw)
    leta = log(n) - log(n - 1) + float(logsumexp(lpmf + lf))
    lK = log(n) + float(logsumexp(lpmf + lg))
    lgap = lK + np.log1p(-np.exp(-lK)) - log(n - 1)
    return float(min(0.0, leta)), float(min(0.0, lgap))


def poisson_f_logx(logx: np.ndarray | float) -> np.ndarray:
    """Stable f(exp(logx)), f(x)=1-(1-exp(-x))/x."""
    y = np.asarray(logx, dtype=float)
    result = np.empty_like(y)
    small = y < -4.0
    huge = y > 35.0
    middle = ~(small | huge)
    x = np.exp(y[small])
    series = np.zeros_like(x)
    for r in range(10, 0, -1):
        series = x * (series + ((-1.0) ** (r + 1)) / factorial(r + 1))
    result[small] = series
    result[huge] = -np.expm1(-y[huge])
    x = np.exp(y[middle])
    result[middle] = 1.0 + np.expm1(-x) / x
    return result


_GH_X, _GH_W = roots_hermitenorm(256)
_GH_W = _GH_W / np.sqrt(2.0 * np.pi)


def crossover(a: float, v: float) -> float:
    if v < 0:
        raise ValueError("v must be nonnegative")
    return float(np.dot(_GH_W, poisson_f_logx(a + v / 2 + np.sqrt(v) * _GH_X)))


def crossover_derivative(a: float, v: float) -> float:
    y = a + v / 2 + np.sqrt(v) * _GH_X
    # x exp(-x) is zero at double precision for log x>35.
    value = np.zeros_like(y)
    keep = y < 35
    value[keep] = np.exp(y[keep] - np.exp(y[keep]))
    return float(np.dot(_GH_W, value) / 2)


def exact_checks() -> dict:
    vectors = [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 3), Fraction(2, 3)),
        (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)),
    ]
    cases = assertions = 0
    for n in range(2, 8):
        for p in vectors:
            for t in range(5):
                weights = word_weights(p, t)
                m = len(p)
                K = sum((1 - (1 - w) ** n for w in weights), Fraction())
                eta = (n - K) / (n - 1)
                moments = sum(
                    ((-1) ** r * comb(n, r) * sum(x ** r for x in p) ** t
                     for r in range(2, n + 1)), Fraction()
                ) / (n - 1)
                assert eta == moments
                assertions += 1
                sb = sum((w * (1 - (1 - (1 - w) ** n) / (n * w))
                          for w in weights), Fraction()) * Fraction(n, n - 1)
                assert eta == sb
                assertions += 1
                A = sum((1 - (1 - w) ** n for w in weights), Fraction()) / m ** t
                assert K == m ** t * A
                assertions += 1
                r2 = sum(x * x for x in p)
                q2 = tuple(x * x / r2 for x in p)
                tilted = word_weights(q2, t)
                B = sum((z * (n * w - 1 + (1 - w) ** n) /
                         (comb(n, 2) * w * w)
                         for w, z in zip(weights, tilted)), Fraction())
                assert eta == Fraction(n, 2) * r2 ** t * B
                assertions += 1
                assert 0 <= eta <= 1
                assertions += 1
                cases += 1
    return {"rational_cases": cases, "exact_assertions": assertions,
            "status": "PASS"}


def floating_checks() -> dict:
    max_eta_error = max_gap_error = 0.0
    cases = 0
    for n in (2, 3, 5, 10, 20, 50):
        for t in range(7):
            target = float(exact_eta(n, (Fraction(1, 3), Fraction(2, 3)), t))
            leta, lgap = binary_logs(n, 1 / 3, t)
            e1 = abs(np.exp(leta) - target)
            e2 = abs(np.exp(lgap) - (1 - target))
            assert e1 < 2e-12 and e2 < 2e-12
            max_eta_error = max(max_eta_error, e1)
            max_gap_error = max(max_gap_error, e2)
            cases += 1
    return {"binary_numerical_cases": cases,
            "maximum_eta_absolute_error": max_eta_error,
            "maximum_gap_absolute_error": max_gap_error,
            "tolerance": 2e-12, "status": "PASS"}


def derivative_checks() -> dict:
    import sympy as sp
    x = sp.symbols("x", positive=True)
    f = 1 - (1 - sp.exp(-x)) / x
    residual = sp.simplify(x * sp.diff(f, x) + x ** 2 * sp.diff(f, x, 2) / 2
                           - x * sp.exp(-x) / 2)
    assert residual == 0
    errors = []
    for a in (-3.0, 0.0, 2.0):
        for v in (0.2, 1.0, 4.0):
            h = 1e-4
            numerical = (crossover(a, v + h) - crossover(a, v - h)) / (2 * h)
            claimed = crossover_derivative(a, v)
            error = abs(numerical - claimed)
            errors.append(error)
            assert error < 2e-6 and claimed > 0
    return {"symbolic_residual": str(residual), "finite_difference_cases": len(errors),
            "maximum_derivative_absolute_error": max(errors),
            "tolerance": 2e-6, "status": "PASS"}


def main() -> None:
    report = {"scope": "Exact rational identities, numerical formula comparison, and derivative checks.",
              "not_a_formal_proof": True,
              "exact": exact_checks(), "floating": floating_checks(),
              "crossover_derivative": derivative_checks()}
    destination = ROOT / "verification"
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "verification_results.json").write_text(json.dumps(report, indent=2) + "\n")
    (destination / "verification_results.txt").write_text(
        "Biased recombination computational verification\n\n" +
        json.dumps(report, indent=2) + "\n"
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
