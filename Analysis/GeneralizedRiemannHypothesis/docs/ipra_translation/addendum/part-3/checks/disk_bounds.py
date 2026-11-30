"""Exact finite witness maps and small replays for Sections 2 and 3.

The functions that enumerate theoretical witnesses have impractical bounds.
The default run uses symbolic exponents for those bounds and small finite
polynomials for the scale-selection and unmodified panel tests.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import ceil, gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / 'upstream'))
from disk_certificate import (Disk, bad_disk, decode, encode, c, dominance_ratio,
                              sub, scale, mul, add, l1, valid_character, evaluate)


def ell(x):
    """Least nonnegative k with 2**k >= positive x, using integer comparisons."""
    x = Q(x)
    assert x > 0
    k = max(0, x.numerator.bit_length() - x.denominator.bit_length())
    return k + (x.denominator << k < x.numerator)


@dataclass(frozen=True)
class DiskBounds:
    order: int
    coefficient_exponent: int
    radius_exponent: int
    radius_stride: int
    precision_exponent: int
    magnitude: int
    derivative: int
    coordinate: int


def disk_bounds(q, height, tau):
    radius = Q(1, 16)
    coordinate = height + 8
    magnitude = 16 * (q + 1) * coordinate ** 2
    order = 8 * ell(64 * (magnitude + 1))
    e = 4 + ell(order + 1) + 6 * order
    u = max(2, ell(2 * radius / tau), e + ell(magnitude) + 6)
    stride = 6 + ell(order + 1)
    v = e + order * (u + 2 * order * stride)
    derivative = 1 + 8 * q * coordinate + 8 * q * coordinate ** 2
    return DiskBounds(order, e, u, stride, v, magnitude, derivative, coordinate)


def admissible_tables(q):
    units = [i for i in range(q) if gcd(i, q) == 1]
    for phases in product(range(len(units)), repeat=len(units)):
        t = [-1] * q
        for i, phase in zip(units, phases):
            t[i] = phase
        if valid_character(q, t):
            yield tuple(t)


def grid(a, b, resolution):
    panels = max(1, ceil((b - a) * resolution))
    for i in range(panels + 1):
        yield a + (b - a) * Q(i, panels)


def codes_at_center(q, table, center, cap):
    J, v = cap.order, cap.precision_exponent
    scale_unit = 1 << v
    k = 1 + ceil(64 * (Q(cap.derivative, 16) + 2*J*(cap.magnitude+1)) * scale_unit)
    N = q * (1 + 1024*q*cap.coordinate**2*scale_unit)**2
    denominator = 1 << (v + 8)
    bound = denominator * (cap.magnitude + 1)
    for i in range(1, 2*J, 2):
        r = Q(1, 1 << (4 + cap.radius_exponent + i*cap.radius_stride))
        for order in range(1, J+1):
            for x in range(-bound, bound+1):
                for y in range(-bound, bound+1):
                    if x or y:
                        coefficient = (Q(x, denominator), Q(y, denominator))
                        yield encode(Disk(q, table, center, r, coefficient, order, k, N, v+8))


def primes(n):
    flags = bytearray([1]) * (n+1)
    for i in range(2, n+1):
        if flags[i]:
            yield i
            for j in range(i*i, n+1, i):
                flags[j] = 0


def arithmetic_failure(m, n):
    """The bounded finite-field reading of the packet, as proved on paper."""
    assert m >= 1 and n >= 100
    low = high = 1
    for p in primes(2*n):
        power = p
        while power <= 2*n:
            factor = pow(p, gcd(m, power-1))
            high *= factor
            if power <= n:
                low *= factor
            power *= p
    gap = (high.bit_length()-1) - 2*(low.bit_length()-1)
    allowance = 4000*(m+1)**4*(2*n).bit_length()**2
    return gap*gap > n*allowance*allowance


def forward_witness(m, n):
    """Return zero on a passing input, else search the bounded certificate list."""
    if m > n or not arithmetic_failure(m, n):
        return 0
    tau = Q(1, 16*(2*n).bit_length())
    for q in range(1, m+1):
        if m % q:
            continue
        for table in admissible_tables(q):
            for y in (n, 2*n):
                h = isqrt(y-1)+1
                height = h + 18 + 10**6*(q+20)**2*(y+h+1)**3
                cap = disk_bounds(q, height, tau)
                resolution = (1024*(cap.derivative+1)) << cap.precision_exponent
                for x in grid(Q(1,2)+tau, Q(2), resolution):
                    for t in grid(-height, height, resolution):
                        for code in codes_at_center(q, table, (x,t), cap):
                            if bad_disk(code):
                                return code
    return 0


def reverse_log_bound(q, a, height):
    """Return an integer B for which Y=2**B is at least the paper cutoff.

    We compute the logarithm of the cap without materializing 2**B.
    """
    a = min(Q(3,4), Q(a))
    assert a > Q(1,2)
    S = 2*height+20
    U = 64*(q+1)*S**3
    alpha = Q(1, (1 << 72)*q**4)
    t0 = alpha/(4*U)
    c0 = t0*t0/(8*U)
    x = (c0/(4*U))**4
    kappa = min(alpha/2, U*x)
    delta = min(Q(1,8), kappa/(4*U))
    p = (kappa/2)**q
    eps = (a-Q(1,2))/2
    w = min(Q(1,64), eps/8)
    C = 10**6*(q+1)**4
    cap = S*C*(1/eps+2/eps**2+2/eps**3)
    error = (20*q+cap)*U**q
    A = ceil((q+2*cap)/delta)
    z = 4*A + 6 + ell(1/(delta*p))
    for _ in range(1 + ceil(2/w)):
        z = 2*z + ell(error) + 5
    return max(7, 2*(ell(32*q*S*U**q) + z))


def reverse_witness(code):
    """Return zero if the code rejects; bounded search at the indicated degree otherwise."""
    if not bad_disk(code):
        return 0
    d = decode(code)
    height = 2+ceil(abs(d.center[1])+d.radius)
    B = reverse_log_bound(d.modulus, d.center[0]-d.radius, height)
    for n in range(100, (1 << B)+1):
        if arithmetic_failure(d.modulus, n):
            return n
    return 0


def choose_scale(coefficients, s0, stride):
    """On an exact real polynomial, certify the winning term at an interior scale."""
    J = len(coefficients)-1
    assert any(coefficients[1:]) and 0 < s0 <= 1 and stride > 1
    previous = None
    for i in range(0, 2*J+1, 2):
        scale_at_end = s0 / stride**i
        winner = max(range(1,J+1), key=lambda j: abs(coefficients[j])*scale_at_end**j)
        if winner == previous:
            s = scale_at_end*stride
            V = abs(coefficients[winner])*s**winner
            assert all(stride*abs(coefficients[j])*s**j <= V
                       for j in range(1,J+1) if j != winner)
            return s, winner, V
        previous = winner
    raise AssertionError("monotonicity or pigeonhole principle failed")


def exercise():
    for J in range(1,6):
        for tail in product((Q(0), Q(1,256), Q(-1,4), Q(1)), repeat=J):
            if any(tail):
                choose_scale((Q(0),)+tail, Q(1), 4)
    # f(w)=(w-h)(w+h). The certified disk contains both nearby roots.
    for shift in (Q(1,1024), Q(1,1<<40)):
        s, m, V = choose_scale((-shift**2, Q(0), Q(1)), Q(1), 4)
        origin = c(1)
        A = c(s**m)
        def sample(z):
            w = sub(z, origin)
            return sub(mul(w,w), c(shift**2)), Q(0)
        result = dominance_ratio(origin, s, A, m, 512, 4*s, sample)
        assert m == 2 and result is not None and result < Q(1,2)
    # Three different even-scale winners before stabilization.
    s, m, _ = choose_scale((0,Q(1,1<<20),Q(1,1<<8),Q(1)), Q(1), 16)
    assert m == 1
    # The same evaluator as bad_disk certifies a nonzero principal value at one.
    sample, E = evaluate(1, (0,), c(1), 32, Q(1,1024))
    assert l1(sub(sample,c(1))) <= E and E < Q(1,4)
    assert max(map(abs,sample))-E > Q(1,2)
    assert forward_witness(1,100) == reverse_witness(0) == 0
    for m in range(1,12):
        for n in (100,101,120,200):
            assert not arithmetic_failure(m,n)
    n = y = 100
    h = isqrt(y-1)+1
    H = h+18+10**6*21**2*(y+h+1)**3
    caps = disk_bounds(1,H,Q(1,16*(2*n).bit_length()))
    B = reverse_log_bound(3,Q(3,4),3)
    print("PASS scale separation (1359 nonzero coefficient lists), close-root panels, literal point evaluator, and small arithmetic tests.")
    print(f"Degree 1, n=y=100: H={H}, J={caps.order}, v={caps.precision_exponent}; certified box margin exponent v+7={caps.precision_exponent+7}.")
    print(f"Reverse example q=3, left edge 3/4, H=3: cutoff 2**B, B has {B.bit_length()} binary digits.")


if __name__ == '__main__':
    exercise()
