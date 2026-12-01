"""Exact rational certificates for the six-level variance constant.

Only Python's standard library is needed.  These finite calculations support
the written proof; they are not a formal verification of the whole theorem.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal, localcontext
import json
from pathlib import Path


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __post_init__(self):
        assert self.lo <= self.hi

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Interval) else Interval(F(x), F(x))

    def __add__(self, other):
        other = self.coerce(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        other = self.coerce(other)
        products = [a*b for a in (self.lo, self.hi)
                    for b in (other.lo, other.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0
        return Interval(1/self.hi, 1/self.lo)

    def __truediv__(self, other):
        return self * self.coerce(other).reciprocal()

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        result = self.coerce(1)
        for _ in range(n):
            result = result*self
        return result


def h(r):
    return 54*r**5 + 81*r**4 - 360*r**3 - 682*r**2 - 198*r + 81


def decimal(x, digits=55):
    with localcontext() as ctx:
        ctx.prec = digits
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def interval_record(x):
    return {"lower_rational": str(x.lo), "upper_rational": str(x.hi),
            "lower_decimal": decimal(x.lo), "upper_decimal": decimal(x.hi)}


def verify_algebraic_equation():
    """Prove the equation for c6^2 by exact reduction modulo h(r)."""
    modulus = [F(v) for v in (81, -198, -682, -360, 81, 54)]

    def reduce_poly(p):
        p = [F(v) for v in p]
        while len(p) > 5:
            leading = p[-1]/modulus[-1]
            offset = len(p)-6
            for j, coefficient in enumerate(modulus):
                p[offset+j] -= leading*coefficient
            assert p[-1] == 0
            p.pop()
        return p + [F(0)]*(5-len(p))

    def multiply(p, q):
        values = [F(0)]*(len(p)+len(q)-1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                values[i+j] += a*b
        return reduce_poly(values)

    def power(p, n):
        result = reduce_poly([1])
        for _ in range(n):
            result = multiply(result, p)
        return result

    numerator = reduce_poly([0, 648**2])
    for factor, exponent in (([1,-1],2), ([1,1],4), ([5,3],2)):
        numerator = multiply(numerator, power(factor, exponent))
    denominator = power([9,14,9],4)
    # c6^2 = numerator/denominator.  Clear denominators in P(c6^2).
    coefficients = [37192366944,2683245609,28579716,-247698,-396,1]
    remainder = [F(0)]*5
    for i, coefficient in enumerate(coefficients):
        term = multiply(power(numerator,i),power(denominator,5-i))
        remainder = [a+coefficient*b for a,b in zip(remainder,term)]
    assert remainder == [F(0)]*5
    return {"method":"Exact rational polynomial reduction modulo h(r)",
            "cleared_denominator_remainder":[str(v) for v in remainder]}


def exact_certificate():
    # On [0,1/2], h'(r) <= 270/16 + 324/8 - 198 < 0.
    derivative_upper = F(270,16)+F(324,8)-198
    assert derivative_upper < 0
    lo, hi = F(1,9), F(1,2)
    assert h(lo)>0>h(hi)
    for _ in range(150):
        mid=(lo+hi)/2
        if h(mid)>0:
            lo=mid
        else:
            hi=mid
    r=Interval(lo,hi)
    scale=10**45
    xl=isqrt((lo*scale**2).numerator//(lo*scale**2).denominator)
    xh=isqrt((hi*scale**2).numerator//(hi*scale**2).denominator)+1
    x=Interval(F(xl,scale),F(xh,scale))
    assert x.lo*x.lo <= lo and x.hi*x.hi >= hi
    t=(-2*x)/(3*(1+r))
    c=648*x*(1+r)**2*(1-r)*(3*r+5)/(9*r*r+14*r+9)**2
    assert F(1275543721515039,10**14) < c.lo
    assert c.hi < F(1275543721515040,10**14)
    # Independent direct derivative evaluation, with interval overlap.
    direct=24*(x*(1-3*t*t)+3*t*x*x-t)/(1-t*t)**2
    assert max(c.lo,direct.lo) <= min(c.hi,direct.hi)
    # Check the algebraic identity exactly, then its interval consistency.
    algebraic_identity = verify_algebraic_equation()
    w=c*c
    resultant=w**5-396*w**4-247698*w**3+28579716*w**2+2683245609*w+37192366944
    assert resultant.lo <= 0 <= resultant.hi
    return {
        "status":"passed",
        "root_polynomial_coefficients_descending":[54,81,-360,-682,-198,81],
        "root_interval":"(1/9, 1/2)",
        "derivative_upper_bound_on_0_to_half":str(derivative_upper),
        "r":interval_record(r), "x":interval_record(x),
        "cubic_contact_t":interval_record(t), "c6":interval_record(c),
        "c6_squared_polynomial_coefficients_descending":
            [1,-396,-247698,28579716,2683245609,37192366944],
        "c6_squared_polynomial_certificate":algebraic_identity,
        "scope":"Exact root isolation and rational interval evaluation, not a proof-assistant check."
    }


if __name__ == "__main__":
    record=exact_certificate()
    destination=Path(__file__).resolve().parents[1]/"data"/"algebra_certificate.json"
    destination.parent.mkdir(parents=True,exist_ok=True)
    destination.write_text(json.dumps(record,indent=2)+"\n")
    print("Exact certificate: passed")
    print("c6 in",record["c6"]["lower_decimal"],record["c6"]["upper_decimal"])
