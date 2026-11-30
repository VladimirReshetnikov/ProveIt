"""Rational monomial-dominance certificates for the Dirichlet GRH endpoint.

Run with: python3 disk_certificate.py
The unchanged evaluator from the first input report is the sibling module.
Only finite arithmetic is used for acceptance. This is executable reference
code, not an object-language proof in iPRA.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

from attachment_evaluator import (
    ONE, add, c, evaluate, l1, linf, m_bound, mul, scale, sub, valid_character,
)


@dataclass(frozen=True)
class Disk:
    modulus: int
    character: tuple
    center: tuple
    radius: Q
    coefficient: tuple
    order: int
    panels_per_quadrant: int
    cutoff: int
    precision_bits: int


def pair_power(base, exponent):
    value = ONE
    for _ in range(exponent):
        value = mul(value, base)
    return value


def circle_grid(count):
    """Positive circle with each quadrant parametrized by a rational map."""
    for rotation in (ONE, c(0, 1), c(-1), c(0, -1)):
        for j in range(count):
            t = Q(j, count)
            point = ((1-t*t)/(1+t*t), 2*t/(1+t*t))
            yield mul(rotation, point)


def box_derivative_bound(q, center, r):
    # F' bound from the attachment, valid on the entire circumscribed square.
    bound = max(m_bound(add(center, c(x*r, y*r)))
                for x in (-1, 1) for y in (-1, 1))
    return 1 + 8*q*bound + 8*q*bound*bound


def dominance_ratio(center, radius, coefficient, order, count, derivative, sample):
    """Return a rigorous rational kappa < 1, or None on failed separation.

    Requires a bound 'derivative' for |F'| on the circle, and sample(s)
    returning (y,E) with |y-F(s)| <= E. bad_disk supplies both for Dirichlet L.
    """
    radius = Q(radius)
    low = linf(coefficient)
    if radius <= 0 or low == 0 or order < 1 or count < 1 or derivative < 0:
        return None
    variation = 2*(radius*derivative + order*l1(coefficient))/count
    maximum = Q(0)
    for w in circle_grid(count):
        s = add(center, scale(w, radius))
        y, error = sample(s)
        if error < 0:
            return None
        main_term = mul(coefficient, pair_power(w, order))
        upper = l1(sub(y, main_term)) + error + variation
        if upper >= low:
            return None
        maximum = max(maximum, upper)
    return maximum/low


def moment_factor(j):
    """Rational probability law on the unit circle with zero j-th moment."""
    if j < 1:
        raise ValueError("moment index must be positive")
    denominator = j*j+1
    u = c(Q(j*j-1, denominator), Q(2*j, denominator))
    a = pair_power(u, j)[0]
    if a > 0:
        raise ArithmeticError("sign lemma violated")
    p = Q(1)/(2*(1-a))
    candidates = ((ONE, 1-2*p), (u, p), ((u[0], -u[1]), p))
    return [(node, mass) for node, mass in candidates if mass]


def rational_quadrature(degree):
    """Yield rational unit nodes and positive weights integrating powers <= D.

    Tensor-product construction; at most 3**D outputs counting repeats.
    """
    if degree < 0:
        raise ValueError("degree must be nonnegative")
    factors = [moment_factor(j) for j in range(1, degree+1)]
    for selection in product(*factors):
        node = ONE
        mass = Q(1)
        for z, p in selection:
            node = mul(node, z)
            mass *= p
        yield node, mass


def inverse_residual_bound(center, radius, coefficients, count, derivative, magnitude, sample):
    """Upper bound on |1-F(c+rw)P(w)| around the circle for a polynomial P.

    The rational derivative and magnitude bounds apply to F on the circle.
    sample has the same contract as in dominance_ratio. This second checker
    can be fed an arbitrary candidate inverse polynomial.
    """
    if not coefficients or count < 1 or radius <= 0 or derivative < 0 or magnitude < 0:
        return None
    size = sum((l1(v) for v in coefficients), Q(0))
    slope = sum((j*l1(v) for j, v in enumerate(coefficients)), Q(0))
    variation = 2*(radius*derivative*size + magnitude*slope)/count
    maximum = Q(0)
    for w in circle_grid(count):
        polynomial = c(0)
        for coefficient in reversed(coefficients):
            polynomial = add(coefficient, mul(w, polynomial))
        y, error = sample(add(center, scale(w, radius)))
        if error < 0:
            return None
        residual = sub(ONE, mul(y, polynomial))
        maximum = max(maximum, l1(residual) + size*error + variation)
    return maximum


def ceil_rational(q):
    return -((-q.numerator)//q.denominator)


def inverse_budget(q, center, radius, kappa):
    """PR majorants conditional on zero-freeness, from the Harnack argument.

    Returns (U,V,lambda,eta,d), where eta is the uniform inverse error budget
    and d is a safe truncation degree. V and d can be large.
    """
    kappa = Q(kappa)
    radius = Q(radius)
    clearance = center[0]-radius-Q(1, 2)
    if q < 1 or radius <= 0 or clearance <= 0 or not 0 <= kappa < 1:
        raise ValueError("requires a valid disk and a ratio below one")
    anchor_re = max(Q(2), center[0])
    outer = anchor_re-Q(1, 2)-clearance/4
    inner = anchor_re-Q(1, 2)-3*clearance/4
    scale_bound = ceil_rational(3+anchor_re+abs(center[1])+2*outer)
    u = 2+scale_bound+4*q*scale_bound**2
    v = (4*u)**ceil_rational((outer+inner)/(outer-inner))
    ratio = radius/(radius+clearance/4)
    eta = (1-kappa)**2/((1+kappa)**2*2*u)
    degree = ceil_rational(2*v/(eta*(1-ratio)**2))
    return u, v, ratio, eta, degree


def signed_code(n):
    return 2*n if n >= 0 else -2*n-1


def signed_decode(n):
    return n//2 if n % 2 == 0 else -(n//2)-1


def pack(words):
    """Leading sentinel bit 1, followed by Elias gamma words for each n+1."""
    fields = ["1"]
    for n in words:
        if n < 0:
            raise ValueError("a code word must be nonnegative")
        bits = format(n+1, "b")
        fields.extend(("0"*(len(bits)-1), bits))
    return int("".join(fields), 2)


def unpack(code):
    if type(code) is not int or code < 1:
        return None
    bits = format(code, "b")
    pos = 1
    out = []
    while pos < len(bits):
        start = pos
        while pos < len(bits) and bits[pos] == "0":
            pos += 1
        stop = pos + (pos-start) + 1
        if stop > len(bits):
            return None
        out.append(int(bits[pos:stop], 2)-1)
        pos = stop
    return out


def encode(disk):
    words = [disk.modulus] + [signed_code(a) for a in disk.character]
    rational_values = (*disk.center, disk.radius, *disk.coefficient)
    for value in rational_values:
        value = Q(value)
        words.extend((signed_code(value.numerator), value.denominator-1))
    words.extend((disk.order, disk.panels_per_quadrant, disk.cutoff,
                  disk.precision_bits))
    return pack(words)


def decode(code):
    words = unpack(code)
    if not words:
        return None
    q = words[0]
    if q < 1 or len(words) != 15 + q:
        return None
    table = tuple(signed_decode(v) for v in words[1:q+1])
    rational_words = words[q+1:q+11]
    values = [Q(signed_decode(rational_words[i]), rational_words[i+1]+1)
              for i in range(0, 10, 2)]
    return Disk(q, table, tuple(values[:2]), values[2], tuple(values[3:]),
                *words[-4:])


def bad_disk(code):
    """An explicit Boolean on a single natural number. Malformed codes reject."""
    d = decode(code)
    if d is None or d.order < 1 or d.panels_per_quadrant < 1:
        return False
    if d.radius <= 0 or d.center[0] - d.radius <= Q(1, 2):
        return False
    if d.cutoff < 1 or d.cutoff % d.modulus or not valid_character(d.modulus, d.character):
        return False
    if linf(d.coefficient) == 0:
        return False
    error = Q(1, 1 << d.precision_bits)
    derivative = box_derivative_bound(d.modulus, d.center, d.radius)
    def value(s):
        return evaluate(d.modulus, d.character, s, d.cutoff, error)
    return dominance_ratio(d.center, d.radius, d.coefficient, d.order,
                           d.panels_per_quadrant, derivative, value) is not None


def self_test():
    from dataclasses import replace

    # Circle points and coding are exact. Truncated gamma codes reject.
    points = list(circle_grid(5))
    assert len(points) == len(set(points)) == 20
    assert all(x*x+y*y == 1 for x, y in points)
    for words in ([], [0], [1, 0, 2, 157], [2**100]):
        assert unpack(pack(words)) == words
    for malformed in (0, 2, 4, 8):
        assert unpack(malformed) is None
    print("PASS circle parametrization and natural-number framing")


    # Exhaust all weighted rational nodes for degrees 0..5; also check the
    # small three-atom factors through order 64 without exhaustive expansion.
    for degree in range(6):
        nodes = list(rational_quadrature(degree))
        assert len(nodes) <= 3**degree
        assert sum(p for w, p in nodes) == 1
        assert all(p > 0 and w[0]**2+w[1]**2 == 1 for w, p in nodes)
        for j in range(1, degree+1):
            total = c(0)
            for w, weight in nodes:
                total = add(total, scale(pair_power(w, j), weight))
            assert total == c(0)
    for j in range(1, 65):
        moment = c(0)
        for w, weight in moment_factor(j):
            moment = add(moment, scale(pair_power(w, j), weight))
        assert moment == c(0)
    print("PASS exact positive rational quadrature and 64 moment factors")

    # Model analytic examples exercise non-real B and a multiple zero.
    center = c(3, -1)
    r = Q(1, 2)
    b = c(Q(2, 3), Q(-3, 4))
    for m in (1, 2, 3):
        def model(z):
            w = scale(sub(z, center), 1/r)
            return mul(b, pair_power(w, m)), Q(0)
        derivative = m*l1(b)/r
        kappa = dominance_ratio(center, r, b, m, 80, derivative, model)
        assert kappa is not None and 0 < kappa < 1
        assert dominance_ratio(center, r, b, m, 1, derivative, model) is None
        assert dominance_ratio(center, r, b, m, 80, 0, lambda s: (ONE, Q(0))) is None
    print("PASS simple, double and triple toy zeros, inadequate mesh, constant function")

    # Noncentral zero with rational offset. F(c+rw)=b*(w-delta)^2.
    offset = c(Q(1, 64), Q(-1, 128))
    def shifted(z):
        w = scale(sub(z, center), 1/r)
        return mul(b, pair_power(sub(w, offset), 2)), Q(0)
    kappa = dominance_ratio(center, r, b, 2, 100,
                            2*l1(b)*(1+l1(offset))/r, shifted)
    assert kappa is not None and kappa < 1
    print("PASS displaced double zero")


    # For F(c+rw)=2+w/4 the P below is the four-term inverse geometric series.
    coeffs = [c(Q(1, 2)*Q(-1, 8)**j) for j in range(4)]
    def linear(z):
        return add(c(2), scale(sub(z, center), 1/(4*r))), Q(0)
    residual = inverse_residual_bound(center, r, coeffs, 128, 1/(4*r),
                                      Q(3), linear)
    assert Q(1, 8)**4 <= residual < Q(1, 16)
    u, v, ratio, eta, degree = inverse_budget(1, c(2), Q(1, 4), Q(1, 2))
    assert u > 1 and v >= u and ratio < 1 and eta > 0
    assert Q(v)/((degree+1)*(1-ratio)**2) < eta/2
    assert u*eta < Q(1, 9)
    print("PASS approximate inverse residual and Harnack degree arithmetic")

    # True Dirichlet boundary. Coarse input is deliberately inconclusive.
    d = Disk(1, (0,), c(1), Q(1, 4), ONE, 1, 4, 1, 4)
    assert decode(encode(d)) == d and not bad_disk(encode(d))
    for invalid in (replace(d, radius=Q(1, 2)), replace(d, character=(1,)),
                    replace(d, order=0), replace(d, cutoff=0)):
        assert not bad_disk(encode(invalid))
    assert not any(bad_disk(n) for n in range(1000))
    print("PASS principal Dirichlet example, boundary and malformed cases")


if __name__ == "__main__":
    self_test()
