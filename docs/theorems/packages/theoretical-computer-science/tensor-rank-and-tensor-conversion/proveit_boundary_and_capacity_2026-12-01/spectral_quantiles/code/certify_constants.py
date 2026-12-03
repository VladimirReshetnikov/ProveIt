#!/usr/bin/env python3
"""Outward-rounded rational certificates for the median transition constants.

Uses only Python integer arithmetic. Every stored endpoint is an integer
multiple of 10**(-60); no binary floating-point calculation is used.
The printed decimals are enclosing intervals, not statistical estimates.
"""
from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

PRECISION = 60
SCALE = 10 ** PRECISION


def floor_div(a: int, b: int) -> int:
    return a // b


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


class I:
    def __init__(self, value=0):
        value = Fraction(value)
        self.lo = floor_div(value.numerator * SCALE, value.denominator)
        self.hi = ceil_div(value.numerator * SCALE, value.denominator)

    @classmethod
    def raw(cls, lo, hi):
        assert lo <= hi
        ans = cls.__new__(cls)
        ans.lo, ans.hi = lo, hi
        return ans

    @staticmethod
    def cast(x):
        return x if isinstance(x, I) else I(x)

    def __add__(self, other):
        other = I.cast(other)
        return I.raw(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I.raw(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-I.cast(other))

    def __rsub__(self, other):
        return I.cast(other) + (-self)

    def __mul__(self, other):
        other = I.cast(other)
        endpoints = [a*b for a in (self.lo, self.hi)
                     for b in (other.lo, other.hi)]
        return I.raw(min(endpoints)//SCALE,
                     ceil_div(max(endpoints), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = I.cast(other)
        assert not (other.lo <= 0 <= other.hi)
        quotients = [Fraction(a*SCALE, b)
                     for a in (self.lo, self.hi)
                     for b in (other.lo, other.hi)]
        low, high = min(quotients), max(quotients)
        return I.raw(low.numerator//low.denominator,
                     ceil_div(high.numerator, high.denominator))

    def __rtruediv__(self, other):
        return I.cast(other) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        ans, value = I(1), self
        while n:
            if n & 1:
                ans = ans * value
            value = value * value
            n //= 2
        return ans

    def widen_positive(self, error):
        return I.raw(self.lo, self.hi + I.cast(error).hi)

    def widen_symmetric(self, error):
        e = I.cast(error).hi
        return I.raw(self.lo-e, self.hi+e)

    def decimal(self):
        def display(n):
            sign = "-" if n < 0 else ""
            n = abs(n)
            return f"{sign}{n//SCALE}.{n%SCALE:0{PRECISION}d}"
        return [display(self.lo), display(self.hi)]


TERMS = 320


def atanh(x):
    x = I.cast(x)
    assert 0 <= x.lo <= x.hi < SCALE
    power, x2, result = x, x*x, I(0)
    for j in range(TERMS):
        result += power/(2*j+1)
        power *= x2
    tail = power/((2*TERMS+1)*(1-x2))
    return result.widen_positive(tail)


def log_positive(x):
    x = I.cast(x)
    assert x.lo > 0
    if x.hi < SCALE:
        return -log_positive(1/x)
    assert x.lo >= SCALE
    return 2*atanh((x-1)/(x+1))


def alternating_odd(x, squared_denominator=False):
    """atan(x), or Ti_2(x), with an alternating-series remainder."""
    x = I.cast(x)
    assert 0 <= x.lo <= x.hi < SCALE
    power, x2, result = x, x*x, I(0)
    exponent = 2 if squared_denominator else 1
    for j in range(TERMS):
        result += ((-1)**j)*power/((2*j+1)**exponent)
        power *= x2
    return result.widen_symmetric(power/((2*TERMS+1)**exponent))


def root_series(w):
    """4 sum_{j>=0} w^(4j+1)/(4j+1)."""
    power, w4, result = w, w**4, I(0)
    for j in range(TERMS):
        result += 4*power/(4*j+1)
        power *= w4
    return result.widen_positive(4*power/((4*TERMS+1)*(1-w4)))


def j_upper(w):
    power, w2, result = I(1), w*w, I(0)
    for j in range(TERMS):
        result += power/((2*j+1)**2)
        power *= w2
    return result.widen_positive(power/((2*TERMS+1)**2*(1-w2)))


def certify():
    pi = 16*alternating_odd(I(Fraction(1,5))) \
         - 4*alternating_odd(I(Fraction(1,239)))
    lower, upper = I("0.734095513758912"), I("0.734095513758914")
    assert (root_series(lower)-pi).hi < 0
    assert (root_series(upper)-pi).lo > 0
    # Bisect with certified signs. Monotonicity of the positive series
    # proves that every interval continues to contain the unique root.
    lo, hi = lower.lo, upper.hi
    steps = 0
    while hi-lo > 10**20:
        mid = (lo+hi)//2
        sign = root_series(I.raw(mid,mid))-pi
        if sign.hi < 0:
            lo = mid
        elif sign.lo > 0:
            hi = mid
        else:
            break
        steps += 1
    w = I.raw(lo,hi)
    h = atanh(w)
    c = 4*h/(pi*w)
    a = c*c*w*w
    L = h/w
    JL = -alternating_odd(w, True)/w + pi*log_positive(w)/(2*w)
    JU = j_upper(w)
    J1 = (log_positive(c)*L+JL)/c
    J2 = (log_positive(c)*L+JU)/c
    U = (1/(2*w*w*(1+w*w))+h/(2*w**3))/c**3
    V = (1/(2*w*w*(1-w*w))-h/(2*w**3))/c**3
    kappa = (J1/U+J2/V)/2
    kappa_c = (1/((c*c-a)*V)-1/((c*c+a)*U))/2
    c1 = kappa/kappa_c
    v0 = 4*U*V/(U+V)
    constants = dict(pi=pi, w=w, c_star=c, a_star=a, d_star=2*a,
                     U=U, V=V, J1=J1, J2=J2, kappa=kappa,
                     kappa_c=kappa_c, c1=c1, v0=v0)
    assert kappa.lo > 0 and kappa_c.lo > 0
    assert I("1.98086").hi < kappa.lo < kappa.hi < I("1.98087").lo
    assert I("1.07883").hi < c1.lo < c1.hi < I("1.07884").lo
    return {
        "method": "outward-rounded fixed-point rational interval arithmetic",
        "precision_decimal_places": PRECISION,
        "terms_in_each_power_series": TERMS,
        "certified_bisection_steps": steps,
        "floating_point_operations": 0,
        "root_equation": "4*sum(w^(4j+1)/(4j+1), j>=0)=pi",
        "intervals": {key: value.decimal() for key,value in constants.items()},
        "positive_drift_certified": True,
        "root_uniqueness": "strictly increasing from 0 to infinity on (0,1)",
    }


if __name__ == "__main__":
    result = certify()
    destination = Path(__file__).resolve().parents[1]/"data"/"constant_certificate.json"
    destination.parent.mkdir(parents=True,exist_ok=True)
    destination.write_text(json.dumps(result,indent=2)+"\n")
    for name, interval in result["intervals"].items():
        print(f"{name}: [{interval[0][:28]}, {interval[1][:28]}] (full bounds in JSON)")
    print(f"Certified positive drift; wrote {destination.name}.")
