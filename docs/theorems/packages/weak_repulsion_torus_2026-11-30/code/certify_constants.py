#!/usr/bin/env python3
"""Rigorous rational certificate for two Ohta--Kawasaki transition slopes.

This program uses only Python's standard library. Every interval endpoint is
an integer divided by 2**BITS. All operations round outwards, and every
transcendental function is evaluated by a finite series with an explicit
remainder bound. No floating point arithmetic or numerical-library accuracy
claim enters the certificate. See the accompanying manuscript for the
mathematical formulas and the derivation of all remainder bounds.

Run: python3 certify_constants.py [--output constants_certificate.json]
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json
from math import isqrt
from pathlib import Path


BITS = 768
SCALE = 1 << BITS
EWALD_CUTOFF = 4
ETA_CUTOFF = 14
ERF_TERMS = 1200
EXP_TERMS = 220
LOG_TERMS = 1000


def ceil_div(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("positive divisor required")
    return -((-a) // b)


@dataclass(frozen=True)
class I:
    """Closed interval [lo/SCALE, hi/SCALE], with exact integer endpoints."""

    lo: int
    hi: int

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError("reversed interval")

    @staticmethod
    def rat(n: int, d: int = 1) -> I:
        if d < 0:
            n, d = -n, -d
        if d == 0:
            raise ZeroDivisionError
        return I((n * SCALE) // d, ceil_div(n * SCALE, d))

    def __add__(self, other: I | int) -> I:
        other = coerce(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self) -> I:
        return I(-self.hi, -self.lo)

    def __sub__(self, other: I | int) -> I:
        return self + -coerce(other)

    def __rsub__(self, other: I | int) -> I:
        return coerce(other) + -self

    def __mul__(self, other: I | int) -> I:
        other = coerce(other)
        products = (
            self.lo * other.lo, self.lo * other.hi,
            self.hi * other.lo, self.hi * other.hi,
        )
        return I(min(products) // SCALE, ceil_div(max(products), SCALE))

    __rmul__ = __mul__

    def reciprocal(self) -> I:
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("interval contains zero")
        if self.hi < 0:
            return -(-self).reciprocal()
        return I((SCALE * SCALE) // self.hi,
                 ceil_div(SCALE * SCALE, self.lo))

    def __truediv__(self, other: I | int) -> I:
        return self * coerce(other).reciprocal()

    def __rtruediv__(self, other: I | int) -> I:
        return coerce(other) * self.reciprocal()

    def __pow__(self, n: int) -> I:
        if n < 0:
            return (self.reciprocal()) ** (-n)
        result, base = ONE, self
        while n:
            if n & 1:
                result = result * base
            base = base * base
            n >>= 1
        return result

    def sqrt(self) -> I:
        if self.lo < 0:
            raise ValueError("negative square root")
        lo = isqrt(self.lo * SCALE)
        upper_product = self.hi * SCALE
        hi = isqrt(upper_product)
        hi += hi * hi != upper_product
        return I(lo, hi)

    def inflate(self, error: I) -> I:
        if error.lo < 0:
            raise ValueError("error interval must be nonnegative")
        return I(self.lo - error.hi, self.hi + error.hi)

    def add_positive_tail(self, error: I) -> I:
        if error.lo < 0:
            raise ValueError("tail interval must be nonnegative")
        return I(self.lo, self.hi + error.hi)

    def decimal(self, places: int = 45) -> dict[str, str]:
        """Decimal enclosure, rounded outward by exact integer division."""
        den = 10 ** places
        lo = (self.lo * den) // SCALE
        hi = ceil_div(self.hi * den, SCALE)

        def show(n: int) -> str:
            sign = "-" if n < 0 else ""
            a = abs(n)
            return f"{sign}{a // den}.{a % den:0{places}d}"

        return {"lower": show(lo), "upper": show(hi)}


def coerce(x: I | int) -> I:
    return x if isinstance(x, I) else I.rat(x)


ZERO = I.rat(0)
ONE = I.rat(1)


def atan_reciprocal(d: int, terms: int) -> I:
    """Alternating series for atan(1/d), with first-omitted-term bound."""
    x = I.rat(1, d)
    x2 = x * x
    power = x
    total = ZERO
    for n in range(terms):
        term = power / (2 * n + 1)
        total = total + term if n % 2 == 0 else total - term
        power = power * x2
    return total.inflate(power / (2 * terms + 1))


def certified_pi() -> I:
    # Machin's identity: pi = 16 atan(1/5) - 4 atan(1/239).
    return 16 * atan_reciprocal(5, 220) - 4 * atan_reciprocal(239, 65)


def exp_negative(x: I) -> I:
    """Enclose exp(-x) for x >= 0 by range reduction and Taylor's theorem."""
    if x.lo < 0:
        raise ValueError("x >= 0 required")
    y = x
    squarings = 0
    while y.hi > SCALE:
        y = y / 2
        squarings += 1
    term = ONE
    total = ONE
    for n in range(1, EXP_TERMS):
        term = term * y / n
        total = total - term if n % 2 else total + term
    omitted = term * y / EXP_TERMS
    total = total.inflate(omitted)
    if total.lo < 0:
        raise AssertionError("exp interval crossed zero")
    for _ in range(squarings):
        total = total * total
    return total


def logarithm(x: I) -> I:
    """Enclose log(x), for 1 <= x, using 2 atanh((x-1)/(x+1))."""
    if x.lo < SCALE:
        raise ValueError("logarithm routine requires x >= 1")
    t = (x - 1) / (x + 1)
    t2 = t * t
    power = t
    total = ZERO
    for n in range(LOG_TERMS):
        total = total + power / (2 * n + 1)
        power = power * t2
    # The tail is positive and at most the first omitted denominator
    # times the geometric tail: 2 t^(2N+1)/((2N+1)(1-t^2)).
    remainder = 2 * power / ((2 * LOG_TERMS + 1) * (1 - t2))
    return (2 * total).add_positive_tail(remainder)


def negative_log_one_minus(y: I, terms: int = 100) -> I:
    """Enclose -log(1-y) for 0 <= y < 1 using its positive series."""
    if y.lo < 0 or y.hi >= SCALE:
        raise ValueError("0 <= y < 1 required")
    power = y
    total = ZERO
    for k in range(1, terms + 1):
        total = total + power / k
        power = power * y
    remainder = power / ((terms + 1) * (1 - y))
    return total.add_positive_tail(remainder)


def erfc_scaled_shell(pi: I, squared_norm: int) -> I:
    """Enclose erfc(sqrt(pi*s))/(4*pi*sqrt(s)).

    Write A = sum_{n>=0} (-1)^n (pi*s)^n/(n!(2n+1)).
    Then the requested expression is 1/(4*pi*sqrt(s))-A/(2*pi).
    Cancellation is harmless: arithmetic is outward rounded with 768 bits.
    """
    x = pi * squared_norm
    term = ONE
    total = ONE
    for n in range(1, ERF_TERMS):
        term = term * x / n
        contribution = term / (2 * n + 1)
        total = total - contribution if n % 2 else total + contribution
    if x.hi >= ERF_TERMS * SCALE:
        raise AssertionError("alternating tail has not started decreasing")
    omitted = term * x / (ERF_TERMS * (2 * ERF_TERMS + 1))
    total = total.inflate(omitted)
    r = I.rat(squared_norm).sqrt()
    return 1 / (4 * pi * r) - total / (2 * pi)


def robin_three(pi: I) -> tuple[I, I]:
    counts = Counter(sum(a * a for a in m)
                     for m in product(range(-EWALD_CUTOFF,
                                            EWALD_CUTOFF + 1), repeat=3)
                     if m != (0, 0, 0))
    value = -3 / (4 * pi)
    for s, multiplicity in sorted(counts.items()):
        summand = (erfc_scaled_shell(pi, s)
                   + exp_negative(pi * s) / (4 * pi * pi * s))
        value = value + multiplicity * summand
    # Infinity-norm shell j has 24j^2+2 points, and every omitted r >= j.
    # erfc(sqrt(pi)*r) <= exp(-pi*r^2)/(pi*r).
    # Both Ewald summands are at most exp(-pi*r^2)/(2*pi^2*r^2)
    # in total. Summing the Gaussian majorant yields this bound.
    m = EWALD_CUTOFF
    tail = (13 / (pi * pi)
            * exp_negative(pi * (m + 1) ** 2)
            / (1 - exp_negative(pi * (2 * m + 3))))
    return value.add_positive_tail(tail), tail


def robin_two(pi: I) -> tuple[I, I]:
    # g_2 = 1/12 - log(2*pi)/(2*pi)
    #       - (1/pi) sum_{n>=1} log(1-exp(-2*pi*n)).
    q = exp_negative(2 * pi)
    q_power = q
    positive_sum = ZERO
    for _ in range(1, ETA_CUTOFF + 1):
        positive_sum = positive_sum + negative_log_one_minus(q_power)
        q_power = q_power * q
    # q_power encloses q^(M+1).
    tail_sum = q_power / ((1 - q) * (1 - q_power))
    finite = I.rat(1, 12) - logarithm(2 * pi) / (2 * pi) + positive_sum / pi
    tail = tail_sum / pi
    return finite.add_positive_tail(tail), tail


def compute() -> dict:
    pi = certified_pi()
    g2, tail2 = robin_two(pi)
    g3, tail3 = robin_three(pi)
    v1 = 4 * pi / 81
    v2 = 1 / pi
    radius = I.rat(1, 3)
    q_ball = 8 * pi * radius ** 5 / 15 + v1 ** 2 * (g3 + radius ** 2 / 5)

    def cylinder(v: I, radius: I, log_inverse_radius: I) -> I:
        return v ** 2 * (g2 + log_inverse_radius / (2 * pi)
                        + 1 / (8 * pi) + radius ** 2 / 4)

    q_cyl_1 = cylinder(v1, I.rat(2, 9), logarithm(I.rat(9, 2)))
    q_cyl_2 = cylinder(v2, 1 / pi, logarithm(pi))
    q_slab = v2 ** 2 * (1 - v2) ** 2 / 12
    gap1 = q_cyl_1 - q_ball
    gap2 = q_cyl_2 - q_slab
    slope1 = gap1 / I.rat(3, 2)
    slope2 = -gap2 / pi

    assert gap1.lo > 0, "the ball-to-cylinder sign was not certified"
    assert gap2.lo > 0, "the cylinder-to-slab sign was not certified"
    # These deliberately broad readable rational bounds are independently
    # asserted against the exact interval enclosures.
    assert I.rat(3500156492, 10 ** 16).hi < slope1.lo
    assert slope1.hi < I.rat(3500156494, 10 ** 16).lo
    assert I.rat(-1786951668, 10 ** 16).hi < slope2.lo
    assert slope2.hi < I.rat(-1786951666, 10 ** 16).lo

    entries = {
        "pi": pi, "robin_2": g2, "robin_3": g3,
        "volume_ball_cylinder": v1, "volume_cylinder_slab": v2,
        "Q_ball_at_first_transition": q_ball,
        "Q_cylinder_at_first_transition": q_cyl_1,
        "Q_cylinder_at_second_transition": q_cyl_2,
        "Q_slab_at_second_transition": q_slab,
        "Q_cylinder_minus_ball": gap1,
        "Q_cylinder_minus_slab": gap2,
        "ball_cylinder_volume_derivative": slope1,
        "cylinder_slab_volume_derivative": slope2,
        "cylinder_window_width_derivative": slope2 - slope1,
        "robin_2_omitted_tail_bound": tail2,
        "robin_3_omitted_tail_bound": tail3,
    }
    return {
        "description": "Certified first derivatives for P(E)+epsilon Q(E) on the unit cubic torus",
        "arithmetic": "Exact integer fixed-point intervals with outward rounding; no floats",
        "bits": BITS,
        "ewald_infinity_norm_cutoff": EWALD_CUTOFF,
        "eta_product_cutoff": ETA_CUTOFF,
        "erf_series_terms": ERF_TERMS,
        "exp_series_terms": EXP_TERMS,
        "log_series_terms": LOG_TERMS,
        "normalization": "Q(E)=integral |grad u|^2, -Delta u=1_E-|E|, integral u=0",
        "intervals": {name: interval.decimal() for name, interval in entries.items()},
        "assertions": {
            "Q_cylinder_gt_ball_at_first_transition": True,
            "Q_cylinder_gt_slab_at_second_transition": True,
            "first_transition_moves_to_larger_volume": True,
            "second_transition_moves_to_smaller_volume": True,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    data = compute()
    text = json.dumps(data, indent=2) + "\n"
    if args.output is not None:
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
