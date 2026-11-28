#!/usr/bin/env python3
"""Independent regression checks for adaptive signed far-cutoff selection.

Run:
    python3 check_gamma_cutoff.py
    python3 check_gamma_cutoff.py --output gamma_checks.json

Requires Python 3, mpmath, and SymPy. No network or repository checkout is used.
The exact checks use rational arithmetic and symbolic integration/differentiation.
The tail checks use high-precision incomplete gamma integrals, independently of
Chernoff bounds. Small original-integral checks use numerical quadrature.

These examples are regression evidence for signs, normalizations, uniformity,
and rounding. They do not prove the general selection theorem, validate the
GRH proof, or replace a Lean implementation. The paper supplies the proof.
"""
from __future__ import annotations

import argparse
import json
import math
import platform
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp

mp.mp.dps = 85
Z = sp.Symbol("z")
X = sp.Symbol("x", positive=True)


def m(value):
    if isinstance(value, Fraction):
        return mp.mpf(value.numerator) / value.denominator
    if isinstance(value, sp.Rational):
        return mp.mpf(int(value.p)) / int(value.q)
    return mp.mpf(value)


def s(value, digits=22):
    return mp.nstr(value, digits)


def assert_le(actual, bound, description):
    assert actual <= bound * (1 + mp.mpf("1e-72")), (
        description, s(actual), s(bound)
    )


def gamma_raw_moment(n, rate, power):
    # SymPy evaluates the defining improper integral independently.
    density = rate ** (n + 1) * X**n * sp.exp(-rate * X) / sp.factorial(n)
    return sp.integrate(X**power * density, (X, 0, sp.oo))


def exact_moment_checks():
    records = []
    for rate in (sp.Rational(1, 8), sp.Rational(1, 5), sp.Rational(2, 7)):
        for n in (0, 1, 3, 8):
            for power in (0, 1, 2):
                actual = sp.simplify(gamma_raw_moment(n, rate, power))
                expected = sp.factorial(n + power) / sp.factorial(n) / rate**power
                assert sp.simplify(actual - expected) == 0
                records.append({"rate": str(rate), "n": n, "power": power,
                                "exact_integral": str(actual)})
    return {"count": len(records), "all_exact": True, "records": records}


TRANSFORMS = {
    "cos(v)": Z / (Z**2 + 1),
    "sin(v)": 1 / (Z**2 + 1),
    "v*cos(v)": (Z**2 - 1) / (Z**2 + 1)**2,
    "exp(-v/2)": 1 / (Z + sp.Rational(1, 2)),
}


def exact_closed_average(name, n, rate):
    e = (rate / (rate - sp.I)) ** (n + 1)
    if name == "cos(v)":
        return sp.simplify(sp.re(e))
    if name == "sin(v)":
        return sp.simplify(sp.im(e))
    if name == "v*cos(v)":
        return sp.simplify(sp.re((n + 1) / (rate - sp.I) * e))
    return (rate / (rate + sp.Rational(1, 2))) ** (n + 1)


def circle_majorant(name, rate):
    # The disk |z-rate| <= 2 rate lies within |z| <= 3 rate.
    # For rate <= 1/5 it avoids every pole of these four transforms.
    if name == "cos(v)":
        return 3 * rate / (1 - 9 * rate**2)
    if name == "sin(v)":
        return 1 / (1 - 9 * rate**2)
    if name == "v*cos(v)":
        return (1 + 9 * rate**2) / (1 - 9 * rate**2)**2
    return 1 / (sp.Rational(1, 2) - rate)


def exact_derivative_and_cauchy_checks():
    count = 0
    max_ratio = mp.mpf(0)
    samples = []
    derivatives = {(name, n): sp.diff(transform, Z, n)
                   for name, transform in TRANSFORMS.items() for n in range(11)}
    for rate in (sp.Rational(1, 16), sp.Rational(1, 8), sp.Rational(1, 5)):
        for name in TRANSFORMS:
            B = circle_majorant(name, rate)
            for n in range(11):
                derivative_average = sp.simplify(
                    rate ** (n + 1) * (-1)**n
                    * derivatives[name, n].subs(Z, rate) / sp.factorial(n))
                moment_average = exact_closed_average(name, n, rate)
                assert sp.simplify(derivative_average - moment_average) == 0
                bound = rate * B / 2**n
                assert bool(abs(derivative_average) <= bound)
                ratio = abs(m(derivative_average)) / m(bound)
                max_ratio = max(max_ratio, ratio)
                count += 1
                if n in (0, 5, 10) and rate == sp.Rational(1, 8):
                    samples.append({"function": name, "n": n,
                                    "exact_average": str(derivative_average),
                                    "exact_cauchy_bound": str(bound)})
    return {"count": count, "all_exact": True,
            "max_average_to_cauchy_bound_ratio": s(max_ratio), "samples": samples}


def numerical_original_integral_checks():
    # Only small shapes are integrated directly; high-order averages can have
    # severe cancellation, so the high-order checks above remain exact.
    records = []
    for rate, n in ((mp.mpf("0.125"), 1), (mp.mpf("0.2"), 3)):
        scale = rate ** (n + 1) / mp.factorial(n)
        density = lambda v: scale * v**n * mp.exp(-rate*v)
        for name in TRANSFORMS:
            if name == "cos(v)":
                integral = mp.quadosc(lambda v: density(v)*mp.cos(v), [0, mp.inf], omega=1)
                expected = mp.re((rate/(rate-mp.j))**(n+1))
            elif name == "sin(v)":
                integral = mp.quadosc(lambda v: density(v)*mp.sin(v), [0, mp.inf], omega=1)
                expected = mp.im((rate/(rate-mp.j))**(n+1))
            elif name == "v*cos(v)":
                integral = mp.quadosc(lambda v: v*density(v)*mp.cos(v), [0, mp.inf], omega=1)
                expected = mp.re((n+1)/(rate-mp.j)*(rate/(rate-mp.j))**(n+1))
            else:
                integral = mp.quad(lambda v: density(v)*mp.exp(-v/2), [0, mp.inf])
                expected = (rate/(rate+mp.mpf("0.5")))**(n+1)
            error = abs(integral-expected)
            assert error < mp.mpf("1e-65")
            records.append({"rate": s(rate), "n": n, "function": name,
                            "quadrature": s(integral), "absolute_error": s(error)})
    return {"count": len(records), "records": records}


def tail_checks():
    records = []
    max_lower_ratio = mp.mpf(0)
    max_upper_ratio = mp.mpf(0)
    for rate in (mp.mpf("0.125"), mp.mpf("0.2")):
        k_lower = rate*(mp.mpf("1.5")*mp.log(mp.mpf("1.5"))-mp.mpf("0.5"))
        k_upper = rate*(mp.mpf("0.5")-mp.mpf("1.5")*mp.log(mp.mpf(4)/3))
        assert k_lower > 0 and k_upper > 0
        for V_int in (1, 4, 10, 20, 50, 100, 250, 1000, 10000):
            V = mp.mpf(V_int)
            n = int(mp.floor(mp.mpf("1.5")*rate*V))
            shape = n+1
            factorial = mp.gamma(shape)
            lower_prob = mp.gammainc(shape, 0, rate*V)/factorial
            lower_weight = lower_prob + mp.gammainc(shape+1, 0, rate*V)/(rate*factorial)
            upper_prob = mp.gammainc(shape, 2*rate*V, mp.inf)/factorial
            upper_weight = upper_prob + mp.gammainc(shape+1, 2*rate*V, mp.inf)/(rate*factorial)
            lower_bound = (1+V)*mp.exp(-k_lower*V)
            upper_bound = (mp.mpf(4)/3)*(1+2*V+4/(3*rate))*mp.exp(-k_upper*V)
            # Also test the pre-rounding Chernoff expressions, not just their
            # looser uniform forms after n+1 is bounded by 3aV/2+1.
            lower_chernoff = (1+V)*mp.exp(rate*V/2)*(mp.mpf(2)/3)**shape
            upper_chernoff = mp.exp(-rate*V/2)*(mp.mpf(4)/3)**shape*(1+4*shape/(3*rate))
            assert_le(lower_weight, lower_chernoff, "lower weighted Chernoff")
            assert_le(lower_chernoff, lower_bound, "lower uniform simplification")
            assert_le(upper_weight, upper_chernoff, "upper weighted Chernoff")
            assert_le(upper_chernoff, upper_bound, "upper uniform simplification")
            interval_mass = 1-lower_prob-upper_prob
            if V_int >= 1000:
                assert interval_mass >= mp.mpf("0.5")
            max_lower_ratio = max(max_lower_ratio, lower_weight/lower_bound)
            max_upper_ratio = max(max_upper_ratio, upper_weight/upper_bound)
            records.append({"rate": s(rate), "V": V_int, "n": n,
                            "interval_mass": s(interval_mass),
                            "lower_weight": s(lower_weight), "lower_bound": s(lower_bound),
                            "upper_weight": s(upper_weight), "upper_bound": s(upper_bound)})
    return {"count": len(records), "max_lower_ratio": s(max_lower_ratio),
            "max_upper_ratio": s(max_upper_ratio), "records": records}


def uniform_signed_combination_checks():
    records = []
    rate = mp.mpf("0.125")
    B_cos = 3*rate/(1-9*rate**2)
    B_sin = 1/(1-9*rate**2)
    B_max = max(B_cos, B_sin)
    for V_int in (10, 50, 200, 1000, 10000):
        V = mp.mpf(V_int)
        n = int(mp.floor(mp.mpf("1.5")*rate*V))
        e = (rate/(rate-mp.j))**(n+1)
        for rho in (mp.mpf(0), mp.mpf(1), mp.mpf(5), V**6):
            average = mp.re(e)-rho*mp.im(e)
            cauchy_bound = rate*(B_cos+rho*B_sin)*mp.power(2, -n)
            uniform_bound = rate*B_max*(1+rho)*mp.power(2, -n)
            assert_le(abs(average), cauchy_bound, "signed combination Cauchy")
            assert_le(cauchy_bound, uniform_bound, "uniform 1+rho factor")
            # Explicit minimum of cos(v)-rho sin(v), on an interval of length
            # V >= 10 > 2 pi. This checks existence with rho varying as V^6.
            phase = mp.atan(rho)
            k = int(mp.ceil((V-(mp.pi-phase))/(2*mp.pi)))
            witness = mp.pi-phase+2*mp.pi*k
            assert V <= witness <= 2*V
            value = mp.cos(witness)-rho*mp.sin(witness)
            assert abs(value+mp.sqrt(1+rho**2)) < mp.mpf("1e-55")*(1+rho)
            assert value <= uniform_bound
            records.append({"V": V_int, "n": n, "rho": s(rho),
                            "average": s(average), "uniform_bound": s(uniform_bound),
                            "witness": s(witness), "signed_value": s(value)})
    v = sp.Symbol("v", real=True)
    assert sp.trigsimp(sp.cos(v)**2+sp.sin(v)**2-1) == 0
    return {"count": len(records), "records": records,
            "absolute_value_negative_control":
                "cos(v)^2+sin(v)^2=1 identically: both absolute values cannot be <1/sqrt(2), although every sufficiently long interval contains favorable points for each fixed signed combination."}


def rounding_checks():
    # Every synthetic lambda_k lies in [0,4], with lambda_1=0. Therefore
    # sum_{k<=n} lambda_k/k <= 4 sum_{k=2}^n 1/k <= 4 log n.
    # They need not be prime-power coefficients: only the exact hypothesis
    # used by the elementary rounding argument is tested.
    coefficient_sets = {
        "zero": [Fraction(0) for _ in range(131)],
        "constant_four_after_one": [Fraction(0), Fraction(0)]+[Fraction(4) for _ in range(129)],
        "periodic_rational": [Fraction(0), Fraction(0)]+[Fraction((7*k)%21, 5) for k in range(2, 131)],
    }
    cases = 0
    sign_counts = {"positive": 0, "negative": 0, "zero": 0}
    max_ratio = mp.mpf(0)
    extrema = []
    for label, coeff in coefficient_sets.items():
        for n in range(2, 129):
            partial = sum((coeff[k]/k for k in range(1, n+1)), Fraction())
            assert_le(m(partial), 4*mp.log(n), "synthetic partial-sum bound")
            A = sum(coeff[1:n+1], Fraction())
            for t in (Fraction(0), Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)):
                y = Fraction(n)+t
                S_y = sum((coeff[k]*(Fraction(1,k)-1/y) for k in range(1,n+1)), Fraction())
                S_n = sum((coeff[k]*(Fraction(1,k)-Fraction(1,n)) for k in range(1,n+1)), Fraction())
                exact_delta = (Fraction(1,n)-1/y)*A
                assert S_y-S_n == exact_delta
                assert exact_delta >= 0
                for phi in (1, 2, 5, 10):
                    v = mp.log(m(y))
                    delta = m(exact_delta)-mp.log(m(y)/n)/phi
                    bound = (4*v+2)/m(y)
                    assert_le(abs(delta), bound, "symmetric rounding error")
                    ratio = abs(delta)/bound
                    if ratio > max_ratio:
                        max_ratio = ratio
                        extrema = [{"coefficients": label, "n": n, "y": str(y), "phi": phi,
                                    "difference": s(delta), "bound": s(bound)}]
                    sign_counts["positive" if delta>0 else "negative" if delta<0 else "zero"] += 1
                    cases += 1
    assert sign_counts["positive"] and sign_counts["negative"]
    return {"count": cases, "sign_counts": sign_counts,
            "max_error_to_bound_ratio": s(max_ratio), "largest_ratio_example": extrema,
            "scope": "Synthetic nonnegative coefficients satisfying the required harmonic partial-sum bound; exact finite-sum identity, high-precision logarithmic bound."}


def pole_negative_control():
    # f(v)=1 has Laplace transform 1/z. Its Gamma average is exactly 1 for
    # every n, so the local holomorphy assumption cannot be omitted.
    residue = sp.limit(Z*(1/Z), Z, 0)
    assert residue == 1
    averages = [gamma_raw_moment(n, sp.Rational(1,8), 0) for n in (0,1,5,10)]
    assert all(x == 1 for x in averages)
    return {"function": "f(v)=1", "transform": "1/z", "residue_at_zero": "1",
            "tested_shapes_n": [0,1,5,10], "exact_averages": [str(x) for x in averages],
            "reason": "The disk centered at a with radius 2a contains the pole at zero; Cauchy's holomorphic bound is inapplicable. Exponentially small averages would be false."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("gamma_checks.json"))
    args = parser.parse_args()
    results = {
        "status": "passed",
        "purpose": "Regression evidence for the adaptive signed far-cutoff proposal; not a theorem proof or GRH verification.",
        "source_revision": "6e1b236f34f7840c014fac93343746acfa69223b",
        "precision_decimal_digits": mp.mp.dps,
        "environment": {"python": platform.python_version(), "mpmath": mp.__version__, "sympy": sp.__version__},
        "exact_gamma_moments": exact_moment_checks(),
        "exact_derivative_and_cauchy": exact_derivative_and_cauchy_checks(),
        "original_integral_quadrature": numerical_original_integral_checks(),
        "weighted_chernoff_tails": tail_checks(),
        "uniform_signed_combinations": uniform_signed_combination_checks(),
        "symmetric_integer_rounding": rounding_checks(),
        "pole_negative_control": pole_negative_control(),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(results, indent=2)+"\n", encoding="utf-8")
    summary = {key: value["count"] for key,value in results.items()
               if isinstance(value,dict) and "count" in value}
    print(json.dumps({"status": results["status"], "checks": summary,
                      "output": str(args.output.resolve())}, indent=2))


if __name__ == "__main__":
    main()
