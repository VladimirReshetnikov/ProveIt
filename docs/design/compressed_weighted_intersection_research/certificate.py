"""Rational interval certificate for the parameter choice in Corollary 31.

No floating point is used for the assertions. Logarithms are bounded by
2*atanh(t) power series with an explicit geometric tail.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING


@dataclass(frozen=True)
class I:
    lo: F
    hi: F

    def __add__(self, o):
        o = lift(o)
        return I(self.lo + o.lo, self.hi + o.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-lift(o))

    def __rsub__(self, o):
        return lift(o) + (-self)

    def __mul__(self, o):
        o = lift(o)
        p = [a*b for a in (self.lo, self.hi) for b in (o.lo, o.hi)]
        return I(min(p), max(p))
    __rmul__ = __mul__

    def __truediv__(self, o):
        o = lift(o)
        assert o.hi < 0 or o.lo > 0
        return self * I(1/o.hi, 1/o.lo)

    def __rtruediv__(self, o):
        return lift(o) / self


def lift(x):
    return x if isinstance(x, I) else I(F(x), F(x))


def log_unit(x: F, m=40) -> I:
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    s = 2*sum((t**(2*j+1)/F(2*j+1) for j in range(m)), F(0))
    tail = 2*t**(2*m+1)/(F(2*m+1)*(1-t*t))
    return I(s, s+tail)


LN2 = log_unit(F(2))


def log(x: F) -> I:
    assert x > 0
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    return log_unit(x) + k*LN2


def entropy(x: F) -> I:
    assert 0 < x < 1
    return -x*log(x)-(1-x)*log(1-x)


def interval_print(name: str, x: I) -> None:
    # The displayed endpoints are rounded outwards to 12 decimal places.
    scale = 10**12
    lo = x.lo.numerator*scale//x.lo.denominator
    hi = -((-x.hi.numerator*scale)//x.hi.denominator)
    print(f'{name}: [{Decimal(lo)/scale:.12f}, {Decimal(hi)/scale:.12f}]')


c, theta = F(107, 5), F(57, 500)
L4 = log(F(4))
gamma = theta*log((c-1)/9)/L4
q = (entropy(theta)+theta*log(F(9)))/L4
R = L4/(c*log(F(10))-c*entropy(1/c)/2-(c-1)*log(F(3))+gamma*L4)
assert gamma.lo > F(672,10000)
assert q.hi < F(437,1000)
assert R.lo > F(1,18)
print(f'c = {c}; theta = {theta}; 40 rational series terms')
interval_print('gamma', gamma)
interval_print('q', q)
interval_print('R_c(gamma)', R)
print('PASS: gamma > 0.0672; q < 0.437; R_c(gamma) > 1/18.')
print('Safe time exponents: P = N^2/D^0.0672; U = N^2/D^0.5042; Q = D^0.437 (polylogs omitted).')
