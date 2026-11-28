#!/usr/bin/env python3
"""Exact algebra and relative-error numerical checks for the binomial selector.

These checks exercise the formulas in the mathematical proof. They do not
establish the quantified analytic theorem and are not Lean verification.

Run: python3 verify_binomial_cutoff.py
Dependencies: sympy, mpmath (available in the analysis environment).
"""

from __future__ import annotations

import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp


HERE = Path(__file__).resolve().parent
mp.mp.dps = 110
REL_TOL = mp.mpf("1e-75")
QUAD_TOL = mp.mpf("1e-65")
counts: Counter[str] = Counter()
tail_records: list[dict] = []
laplace_records: list[dict] = []
boundary_records: list[dict] = []


def exact_zero(expression, category: str) -> None:
    residual = sp.cancel(sp.expand(expression))
    assert residual == 0, (category, residual)
    counts[category] += 1


def exact_nonnegative(expression, category: str) -> None:
    result = sp.simplify(expression)
    assert result.is_nonnegative is True, (category, result)
    counts[category] += 1


def dec(value, digits: int = 22) -> str:
    return mp.nstr(value, digits)


def to_mp(value):
    real, imag = sp.sympify(value).as_real_imag()
    return mp.mpc(str(sp.N(real, 120)), str(sp.N(imag, 120)))


def require_relative_close(actual, expected, category: str, tol=REL_TOL):
    assert expected != 0, "relative check requires a nonzero expected value"
    error = abs(actual / expected - 1)
    assert error <= tol, (category, dec(error), dec(actual), dec(expected))
    counts[category] += 1
    return error


def require_ratio_at_most_one(ratio, category: str, tol=QUAD_TOL):
    # The comparison is made after scaling out the complete (possibly tiny)
    # positive bound. There is no absolute tolerance for the original tail.
    assert ratio >= 0, (category, dec(ratio))
    assert ratio <= 1 + tol, (category, dec(ratio))
    counts[category] += 1


def sample_mean(n: int, t, z):
    return sp.cancel(
        n * t * sum(
            (-1) ** j * sp.binomial(n - 1, j) / (z + (j + 1) * t)
            for j in range(n)
        )
    )


def product_mean(n: int, t, z):
    return sp.factorial(n) * t ** n / sp.prod(z + k * t for k in range(1, n + 1))


def check_exact_algebra():
    v, t = sp.symbols("v t", positive=True)
    z = sp.symbols("z")
    for n in range(2, 13):
        for degree in range(n - 1):
            total = sum(
                (-1) ** j * sp.binomial(n - 1, j) * (j + 1) ** degree
                for j in range(n)
            )
            exact_zero(total, "polynomial_annihilation")

            # A translated rational progression checks that the cancellation is
            # not accidentally relying on a monomial vanishing at the origin.
            translated = sum(
                (-1) ** j * sp.binomial(n - 1, j)
                * (sp.Rational(1, 5) + sp.Rational(3, 7) * (j + 1)) ** degree
                for j in range(n)
            )
            exact_zero(translated, "translated_polynomial_annihilation")

        leading = sum(
            (-1) ** j * sp.binomial(n - 1, j) * (j + 1) ** (n - 1)
            for j in range(n)
        )
        exact_zero(leading - (-1) ** (n - 1) * sp.factorial(n - 1),
                   "leading_difference_sign")

        cdf = (1 - sp.exp(-t * v)) ** n
        density = n * t * sp.exp(-t * v) * (1 - sp.exp(-t * v)) ** (n - 1)
        exact_zero(sp.diff(cdf, v) - density, "density_cdf_derivative")
        exact_zero(cdf.subs(v, 0), "cdf_at_zero")
        exact_zero(sp.limit(cdf, v, sp.oo) - 1, "cdf_at_infinity")

        # Integrating the finite exponential expansion term by term gives this
        # exact rational identity, independently of the CDF differentiation.
        mass = n * sum(
            (-1) ** j * sp.binomial(n - 1, j) / sp.Integer(j + 1)
            for j in range(n)
        )
        exact_zero(mass - 1, "normalized_integral")

        # This is the Laplace integral for exp(-z v), either by the substitution
        # u=exp(-t v) and the integer beta integral, or elementary partial fractions.
        partial = n * sum(
            (-1) ** j * sp.binomial(n - 1, j) / (z + j + 1)
            for j in range(n)
        )
        product = sp.factorial(n) / sp.prod(z + k for k in range(1, n + 1))
        exact_zero(partial - product, "generic_laplace_sample_identity")

        exact_coefficient = n * sum(
            sp.binomial(n - 1, j) * (j + 1) ** (n - 1)
            for j in range(n)
        )
        coarse_coefficient = sp.Integer(n) ** n * 2 ** (n - 1)
        exact_nonnegative(coarse_coefficient - exact_coefficient,
                          "coefficient_bound_D_N")

        for rate in (sp.Rational(1, 16), sp.Rational(1, 7), sp.Rational(2, 5)):
            for exponent in (sp.Integer(1), sp.Rational(3, 2), 1 - 2 * sp.I,
                             -sp.I, 2 - sp.Rational(3, 2) * sp.I):
                sampled = sample_mean(n, rate, exponent)
                integrated = product_mean(n, rate, exponent)
                exact_zero(sampled - integrated, "rational_exponential_identity")

                # On s>=0 and Re(z)>=0, the exact geometric Taylor remainder of
                # 1/(z+s) is bounded by |z|^(-n) s^(n-1).
                norm_sq = sp.expand_complex(integrated * sp.conjugate(integrated))
                z_norm_sq = sp.expand_complex(exponent * sp.conjugate(exponent))
                bound_sq = coarse_coefficient ** 2 * rate ** (2 * n) / z_norm_sq ** n
                exact_nonnegative(bound_sq - norm_sq, "exact_full_mean_bound")

                # Imaginary parts give the sample identity for exp(-a v)sin(b v).
                exact_zero(sp.im(sampled) - sp.im(integrated), "exact_sine_identity")

        for coefficient in (sp.Integer(0), sp.Rational(3, 2), sp.Integer(10**6)):
            rate = sp.Rational(1, 7)
            samples = n * rate * sum(
                (-1) ** j * sp.binomial(n - 1, j)
                * (1 / (1 + (j + 1) * rate)
                   - coefficient / (1 + ((j + 1) * rate) ** 2))
                for j in range(n)
            )
            integrated = product_mean(n, rate, 1) - coefficient * sp.im(
                product_mean(n, rate, -sp.I)
            )
            exact_zero(samples - integrated, "signed_coefficient_identity")


def check_numerical_laplace():
    # This quadrature uses the bounded interval u=exp(-t v); it does not evaluate
    # the alternating sum. In the pure imaginary cases it is an oscillatory
    # exponential integral, and its imaginary part is the sine transform.
    for n in (2, 5, 12):
        for rate_exact in (sp.Rational(1, 4), sp.Integer(1), sp.Integer(3)):
            rate = mp.mpf(str(sp.N(rate_exact, 120)))
            for exponent_exact in (sp.Integer(1), 1 - 2 * sp.I, -sp.I):
                exponent = to_mp(exponent_exact)
                integrand = lambda u: n * u ** (exponent / rate) * (1 - u) ** (n - 1)
                actual = mp.quad(integrand, [0, mp.mpf("0.001"), mp.mpf("0.01"),
                                             mp.mpf("0.1"), mp.mpf("0.5"), 1])
                expected = to_mp(product_mean(n, rate_exact, exponent_exact))
                error = require_relative_close(actual, expected, "quadrature_laplace_identity")
                if mp.im(expected) != 0:
                    sine_error = require_relative_close(mp.im(actual), mp.im(expected),
                                                        "quadrature_sine_identity")
                else:
                    sine_error = mp.mpf(0)
                laplace_records.append({
                    "N": n, "t": str(rate_exact), "z": str(exponent_exact),
                    "relative_error": dec(error),
                    "sine_relative_error": dec(sine_error),
                })


def cdf(n: int, t, v):
    if v == 0:
        return mp.mpf(0)
    return mp.exp(n * mp.log(-mp.expm1(-t * v)))


def cdf_and_survival_at_upper(n: int, beta):
    log_cdf = n * mp.log1p(-mp.exp(-beta))
    return mp.exp(log_cdf), -mp.expm1(log_cdf)


def check_tails(n: int, A_int: int, expect_half: bool):
    A = mp.mpf(A_int)
    B = A * A
    t = A ** (-mp.mpf(3) / 2)
    alpha = t * A
    beta = t * B
    c = -mp.expm1(-alpha)
    lower_mass = mp.exp(n * mp.log(c))
    upper_cdf, upper_mass = cdf_and_survival_at_upper(n, beta)
    window_mass = upper_cdf - lower_mass
    lower_mass_ratio = mp.exp(n * (mp.log(c) - mp.log(alpha)))
    upper_mass_ratio = upper_mass / (n * mp.exp(-beta))
    require_ratio_at_most_one(lower_mass_ratio, "lower_mass_bound")
    require_ratio_at_most_one(upper_mass_ratio, "upper_mass_bound")

    # Conditional quantiles scale out the tiny lower mass before integration:
    # E[(1+V)1_(V<=A)] / P(V<=A)
    # = integral_0^infty [1-t^-1 log(1-c exp(-z/N))] exp(-z) dz.
    cond = lambda z: (1 - mp.log1p(-c * mp.exp(-z / n)) / t) * mp.exp(-z)
    lower_conditional_mean = mp.quad(cond, [0, 1, 5, 20, mp.inf])
    lower_weighted_ratio = lower_mass_ratio * lower_conditional_mean / (1 + A)
    require_ratio_at_most_one(lower_weighted_ratio, "lower_weighted_tail_bound")

    # For the upper tail, remove the whole proposed bound before quadrature.
    # This remains a relative test even if exp(-sqrt(A)) is extremely tiny.
    upper_integrand = lambda w: (
        (1 + B + w / t) / (1 + B + 1 / t)
        * mp.exp(-w)
        * mp.exp((n - 1) * mp.log1p(-mp.exp(-beta - w)))
    )
    upper_weighted_ratio = mp.quad(upper_integrand, [0, 1, 5, 20, mp.inf])
    require_ratio_at_most_one(upper_weighted_ratio, "upper_weighted_tail_bound")

    # Independently compare quadrature precision for nontrivial tail ratios.
    # Ratios equal to one to working precision remain valid upper bounds.
    if n <= 256:
        with mp.workdps(145):
            A2 = mp.mpf(A_int)
            t2 = A2 ** (-mp.mpf(3) / 2)
            c2 = -mp.expm1(-t2 * A2)
            cond2 = lambda z: (1 - mp.log1p(-c2 * mp.exp(-z / n)) / t2) * mp.exp(-z)
            lower2 = mp.quad(cond2, [0, 1, 5, 20, mp.inf])
            precision_error = abs(lower_conditional_mean / lower2 - 1)
            assert precision_error <= QUAD_TOL, dec(precision_error)
            counts["tail_quadrature_precision_recheck"] += 1

    if expect_half:
        assert window_mass >= mp.mpf("0.5"), (n, A_int, dec(window_mass))
        counts["window_mass_at_least_half"] += 1
    else:
        assert window_mass < mp.mpf("0.5"), (n, A_int, dec(window_mass))
        counts["negative_fixed_A_mass_control"] += 1

    # Check the exact universal sufficient threshold used in the tests.
    sufficient = A >= 4 and mp.sqrt(A) >= mp.log(4 * n)
    if sufficient:
        assert window_mass >= mp.mpf("0.5")
        counts["explicit_N_dependent_mass_threshold"] += 1

    lower_bound = (1 + A) * alpha ** n
    upper_bound = n * (1 + B + 1 / t) * mp.exp(-beta)
    tail_records.append({
        "N": n, "A": A_int, "window_mass": dec(window_mass),
        "expected_mass_at_least_half": expect_half,
        "lower_mass_bound_ratio": dec(lower_mass_ratio),
        "upper_mass_bound_ratio": dec(upper_mass_ratio),
        "lower_weighted_bound_ratio": dec(lower_weighted_ratio),
        "upper_weighted_bound_ratio": dec(upper_weighted_ratio),
        "lower_weighted_tail": dec(lower_bound * lower_weighted_ratio),
        "upper_weighted_tail": dec(upper_bound * upper_weighted_ratio),
    })


def check_boundary_and_scale():
    for epsilon in (Fraction(1, 200), Fraction(1, 500), Fraction(1, 1000),
                    Fraction(1, 10000)):
        threshold = 14 + Fraction(48, 1) / epsilon
        n = threshold.numerator // threshold.denominator + 1
        exponent = epsilon / 12 * (7 - Fraction(n, 2))
        assert n > threshold
        assert exponent < -2
        assert 100 * epsilon < 1
        counts["exact_endpoint_exponent"] += 1
        boundary_records.append({
            "epsilon": str(epsilon), "N": n,
            "x_exponent": str(exponent), "strictly_below_minus_two": True,
        })

    # N is fixed with epsilon, not uniformly bounded. A=100 is not a valid
    # half-mass threshold for all N, which this explicit negative control checks.
    check_tails(10**6, 100, False)
    for n in (2, 3, 8, 12, 64, 256, 10**4, 10**6):
        threshold_A = max(4, (math.ceil(math.log(4 * n)) + 2) ** 2)
        check_tails(n, threshold_A, True)
    for n, A in ((2, 10**6), (12, 10**6), (256, 10**4)):
        check_tails(n, A, True)

    # Missing centering: f=1 has F(s)=1/s and mean identically 1. It has no finite
    # Taylor jet at zero, and cannot satisfy the small positive target conclusion.
    for n in (2, 5, 12):
        for rate in (sp.Rational(1, 100), sp.Rational(1, 1000)):
            exact_zero(sample_mean(n, rate, 0) - 1, "negative_noncentered_constant_control")


def main():
    check_exact_algebra()
    check_numerical_laplace()
    check_boundary_and_scale()
    output = {
        "status": "PASS",
        "scope": "Exact finite identities and relative-error numerical regression; not a general proof or Lean verification.",
        "sympy_version": sp.__version__, "mpmath_version": mp.__version__,
        "working_decimal_digits": mp.mp.dps,
        "laplace_relative_tolerance": str(REL_TOL),
        "tail_scaled_relative_tolerance": str(QUAD_TOL),
        "counts": dict(sorted(counts.items())),
        "total_asserted_checks": sum(counts.values()),
        "laplace_quadrature_cases": laplace_records,
        "tail_cases": tail_records,
        "endpoint_exponents": boundary_records,
    }
    path = HERE.parent / "artifacts" / "binomial_cutoff_results.json"
    path.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({
        "status": output["status"], "checks": output["total_asserted_checks"],
        "counts": output["counts"], "output": str(path),
    }, indent=2))


if __name__ == "__main__":
    main()
