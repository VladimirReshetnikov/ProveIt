"""Integer elimination for the Landen cycles, with exact isolation at d=23."""
from fractions import Fraction as Q
from math import factorial


# Polynomials are coefficient lists in ascending order.
def plus(a, b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def evaluate(f, x):
    total = 0
    for a in reversed(f):
        total = x*total + a
    return total


def norm_step(f):
    """Res_Z(Z^2-(48Y+Y^2)Z-4096Y, f(Z)), as a polynomial in Y."""
    trace, negative_norm = [0, 48, 1], [0, 4096]
    a, b = [0], [0]
    for coefficient in reversed(f):
        a, b = plus([coefficient], times(negative_norm, b)), plus(a, times(trace, b))
    out = plus(plus(times(a, a), times(trace, times(a, b))),
               times([0, -4096], times(b, b)))
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def product(*factors):
    result = [1]
    for f in factors:
        result = times(result, f)
    return result


def exp_interval(x):
    sums = sum(x**k / factorial(k) for k in range(41))
    first_tail = x**41 / factorial(41)
    return sums, sums + first_tail / (1-x/42)


def value_interval(f, interval):
    lo = hi = Q(0)
    u, v = interval
    for a in reversed(f):
        products = (lo*u, lo*v, hi*u, hi*v)
        lo, hi = a + min(products), a + max(products)
    return lo, hi


def test_cycles():
    q7 = [4096, 47, 1]
    q31 = [68719476736, -352321536, 161768841216, -2724855073, 39494346, -21, 1]
    q23 = [68719476736, 2785017856, 14351421440, 412493295, 3503765, 166, 1]
    d7, d31, d23 = [1, 1], [1, 9642, 165, 1], [1, 853, -22, 1]
    for h, diagonal in ((1, product([0, -1], q7)),
                        (3, product([0, -1], q7, q23, q31))):
        # Distinct points exceed the proven one-variable degree bound.
        for x in range(1, 2**(h+1)+2):
            f = [-x, 1]
            for _ in range(h):
                f = norm_step(f)
            assert evaluate(f, x) == evaluate(diagonal, x)
    # The two Y-successors of an orbit coordinate are its true successor
    # and the normalized discriminant. Equality here is coefficientwise.
    for coord, delta in ((q7, d7), (q23, d23), (q31, d31)):
        assert norm_step(coord) == product([coord[0]], coord, delta, delta)
    # Check a rational box for exp(-pi*sqrt(23)/2) using
    # 3.14 < pi < 3.142 and 4.79 < sqrt(23) < 4.80.
    assert Q(479,100)**2 < 23 < Q(480,100)**2
    assert exp_interval(Q(314,100)*Q(479,100)/2)[0] > 1700
    assert exp_interval(Q(3142,1000)*Q(480,100)/2)[1] < 2000
    l, u = Q(1,2000), Q(1,1700)
    # t=Im(theta_3)/Re(theta_3) for tau=(1+i*sqrt(23))/2.
    a = 2*l/(1+2*u**4/(1-u))
    b = 2*u/(1-u**8)
    delta_min = -1024*b*b*(1-a*a)**2/(1+a*a)**4
    delta_max = -1024*a*a*(1-b*b)**2/(1+b*b)**4
    box = (-Q(1,600), -Q(1,1200))
    assert box[0] < delta_min <= delta_max < box[1]
    for f in (q7, q23, q31, d7, d31):
        lower, upper = value_interval(f, box)
        assert upper < 0 or lower > 0
    assert evaluate(d23, box[0]) < 0 < evaluate(d23, box[1])
    assert value_interval([853, -44, 3], box)[0] > 0
    # j=(D+16)^3/D. Verify the eliminated j-polynomial modulo d23.
    top = product(*([[16, 1]]*3))
    x = [0, 1]
    f = plus(plus(product(top, top, top), product([3491750], top, top, x)),
             plus(product([-5151296875], top, x, x),
                  product([12771880859375], x, x, x)))
    while len(f) >= len(d23):
        factor = f[-1]
        shift = len(f) - len(d23)
        for i, coefficient in enumerate(d23):
            f[shift+i] -= factor*coefficient
        assert f.pop() == 0
    assert not any(f)
    print("Landen cycles of lengths 1 and 3: exact diagonal and discriminant factors.")
    print("d=7: Delta=-1, a1^4=63, j=-3375.")
    print("d=23: Delta^3-22*Delta^2+853*Delta+1=0, -1/600<Delta<-1/1200.")
    print("The cubic for j has coefficients 1, 3491750, -5151296875, 12771880859375.")


if __name__ == "__main__":
    test_cycles()
