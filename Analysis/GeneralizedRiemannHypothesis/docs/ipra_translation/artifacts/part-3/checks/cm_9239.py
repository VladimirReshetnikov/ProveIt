"""Rigorous 9239 CM intervals, using rounded integer endpoints in units of 2^-704."""
from dataclasses import dataclass
from math import gcd, isqrt
from fractions import Fraction

BITS = 704
DEN = 1 << BITS


def ceiling(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, y):
        y = as_interval(y)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-as_interval(y))

    def __rsub__(self, y):
        return as_interval(y) - self

    def __mul__(self, y):
        y = as_interval(y)
        ends = (self.lo * y.lo, self.lo * y.hi, self.hi * y.lo, self.hi * y.hi)
        return Interval(min(ends) // DEN, ceiling(max(ends), DEN))

    __rmul__ = __mul__

    def inverse(self):
        assert self.lo > 0
        return Interval(DEN*DEN // self.hi, ceiling(DEN*DEN, self.lo))

    def __truediv__(self, y):
        if isinstance(y, int) and y > 0:
            return Interval(self.lo // y, ceiling(self.hi, y))
        return self * as_interval(y).inverse()

    def __rtruediv__(self, y):
        return as_interval(y) * self.inverse()

    def __pow__(self, n):
        assert n >= 0
        base, answer = self, as_interval(1)
        while n:
            if n % 2:
                answer *= base
            n //= 2
            base *= base
        return answer

    def sqrt(self):
        assert self.lo >= 0
        return Interval(isqrt(self.lo*DEN), isqrt(self.hi*DEN)+1)


def as_interval(x):
    if isinstance(x, Interval):
        return x
    assert isinstance(x, int)
    return Interval(x*DEN, x*DEN)


def radius(numerator, denominator):
    bound = ceiling(numerator * DEN, denominator)
    return Interval(-bound, bound)


def atan_inverse(m):
    # Alternating arctangent with the first omitted term as an error bound.
    total = as_interval(0)
    j, power = 0, m
    while True:
        denominator = (2*j+1)*power
        if denominator >= DEN:
            return total + radius(1, denominator)
        total += as_interval((-1)**j)/denominator
        power *= m*m
        j += 1


PI = 16*atan_inverse(5)-4*atan_inverse(239)


def exponential(x):
    x = as_interval(x)
    halves = 0
    while max(abs(x.lo),abs(x.hi))*2 > DEN:
        x = x/2
        halves += 1
    total, term = as_interval(1), as_interval(1)
    # |x|<=1/2, so the tail after degree j is <= 2/(j+1)!.
    j, fact = 0, 1
    while True:
        j += 1
        term = term*x/j
        total += term
        fact *= j
        if (j+1)*fact >= 2*DEN:
            total += radius(2,(j+1)*fact)
            break
    for _ in range(halves):
        total *= total
    return total


def cosine(x):
    # Evaluate at x/8, then use cos(2x)=2cos²(x)-1 three times.
    x = as_interval(x)/8
    assert max(abs(x.lo),abs(x.hi))*2 <= DEN
    x2 = x*x
    term = total = as_interval(1)
    j, fact = 0, 1
    while True:
        j += 1
        factor = (2*j)*(2*j-1)
        term = -term*x2/factor
        total += term
        fact *= factor
        if (2*j+1)*fact >= DEN:
            total += radius(1, (2*j+1)*fact)
            break
    for _ in range(3):
        total = 2*total*total-1
    return total


def log_near_one(x):
    z = (x-1)/(x+1)
    assert max(abs(z.lo),abs(z.hi))*2 <= DEN
    z2 = z*z
    power = z
    total = as_interval(0)
    # 2 sum z^(2i+1)/(2i+1), with |z| <= 1/2.
    for i in range(BITS//2+1):
        total += 2*power/(2*i+1)
        power *= z2
    return total + radius(4,2**(2*(BITS//2+1)+1))


LOG_TWO = log_near_one(as_interval(2))


def logarithm(x):
    x = as_interval(x)
    assert x.lo > 0
    shift = 0
    while x.lo >= 2*DEN:
        x /= 2
        shift += 1
    while x.hi < DEN:
        x *= 2
        shift -= 1
    return log_near_one(x) + shift*LOG_TWO


def reduced_forms(d):
    forms = []
    for a in range(1,isqrt(d//3)+1):
        for b in range(-a,a+1):
            c,rem = divmod(d+b*b,4*a)
            if rem or a > c:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            assert gcd(gcd(a,b),c) == 1
            forms.append((a,b,c))
    return forms


def common_area(forms, root_d, cutoff=22):
    # log W = 2 log(2 pi)+log y-pi*y/3
    #         -4 sum sigma_1(l) r^l cos(2*pi*l*x)/l.
    divisor_sums = [sum(k for k in range(1,l+1) if l%k == 0)
                    for l in range(cutoff+1)]
    total = as_interval(0)
    for a,b,_ in forms:
        y = root_d/(2*a)
        r = exponential(-2*PI*y)
        assert r.lo >= 0 and 100*r.hi <= DEN
        cos1 = cosine(PI*b/a)
        prev, current = as_interval(1), cos1
        power = r
        t = logarithm(y)-PI*y/3
        for l in range(1,cutoff+1):
            t -= 4*divisor_sums[l]*power*current/l
            prev, current = current, 2*cos1*current-prev
            power *= r
        # sigma_1(l)/l <= l. Bound the geometric first moment outside the cutoff.
        total += t + radius(8*(cutoff+2),100**(cutoff+1))
    return 4*PI*PI*exponential(total/len(forms))


def principal_model(root_d, area):
    y = root_d/2
    r = exponential(-PI*y)
    # b = Im(theta3)/Re(theta3) at tau=(1+i*sqrt(d))/2.
    lower = 2*r/(1+2*r**4/(1-r))
    upper = 2*r/(1-r**8)
    b = Interval(lower.lo,upper.hi)
    b2 = b*b
    Delta = -1024*b2*(1-b2)**2/(1+b2)**4
    # abs(q)=r². Omitted product in log|Delta(O)| has absolute value at
    # most 24*r²/(1-r²)²; ensure it is less than this explicit bound.
    q_abs = r*r
    tail = 24*q_abs/((1-q_abs)**2)
    assert tail.hi * 2**390 < DEN
    scale12 = (2*PI)**12*q_abs/(-Delta)
    period_squared = exponential((logarithm(scale12)+radius(1,2**390))/6)
    normalized_area = y*period_squared
    return Delta, normalized_area, area/normalized_area


def decimal(x, digits=22):
    s = 10**digits
    def render(i):
        u,v = divmod(abs(i),s)
        return ('-' if i < 0 else '') + f'{u}.{v:0{digits}d}'
    return '[' + render(x.lo*s//DEN) + ', ' + render(ceiling(x.hi*s,DEN)) + ']'


def main():
    d, Q = 9239, 18480
    assert (d-Q//2+1)%Q == 0 and 0 < d < Q and d%8 == 7
    assert all(d%p for p in range(2,isqrt(d)+1))
    forms = reduced_forms(d)
    assert len(forms) == 139
    assert all(139%p for p in range(2,isqrt(139)+1))
    root_d = as_interval(d).sqrt()
    area = common_area(forms, root_d)
    Delta, normalized_area, unit_squared = principal_model(root_d,area)
    # Rational parameters of the all-character line-one collar, at height 2.
    M = Q*d
    U = 64*(M+1)*24**3
    alpha = Fraction(1, (2**72)*(M**4))
    t0 = alpha/(4*U)
    c0 = t0**2/(8*U)
    x = (c0/(4*U))**4
    kappa = min(alpha/2,U*x)
    delta = min(Fraction(1,8),kappa/(4*U))
    eta = Fraction(1,2**2243)
    assert delta >= eta and kappa/2 >= Fraction(1,2**2195)
    print('all-character collar at M=170736720: delta >= 2^-2243, kappa/2 >= 2^-2195')
    print('d=9239 prime; Q=18480; reduced primitive forms:',len(forms))
    print('common scaled area:',decimal(area))
    print('principal discriminant times 10^128:',decimal(Delta*10**128))
    print('principal normalized area:',decimal(normalized_area))
    print('principal absolute value of unit squared:',decimal(unit_squared))


if __name__ == '__main__':
    main()
