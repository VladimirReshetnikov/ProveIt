"""Midpoint normalization of CM theta ratios at a good fibre, using F_31(i).

Field elements are integers a + 31*b encoding a + bi with i^2 = -1.
The checks only concern a reduction of the algebraic rational functions.
"""
from itertools import product

P = 31
SIZE = P * P
O = None
T = 7
A = (-35) % P
B = (-98) % P


def add(x, y):
    return (x % P + y % P) % P + P * ((x // P + y // P) % P)


def neg(x):
    return (-x) % P + P * (-(x // P) % P)


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    a, b = x % P, x // P
    c, d = y % P, y // P
    return (a*c - b*d) % P + P * ((a*d + b*c) % P)


def frob(x):
    return x % P + P * (-(x // P) % P)


def inv(x):
    denominator = mul(x, frob(x))
    assert 0 < denominator < P
    return mul(frob(x), pow(denominator, -1, P))


def point_sum(left, right):
    if left is O:
        return right
    if right is O:
        return left
    x, y = left
    z, w = right
    if x == z:
        if add(y, w) == 0:
            return O
        slope = mul(add(mul(3, mul(x, x)), A), inv(add(y, y)))
    else:
        slope = mul(sub(w, y), inv(sub(z, x)))
    xnew = sub(sub(mul(slope, slope), x), z)
    return xnew, sub(mul(slope, sub(x, xnew)), y)


def double(point):
    return point_sum(point, point)


def point_frob(point):
    return O if point is O else tuple(map(frob, point))


def point_neg(point):
    return O if point is O else (point[0], neg(point[1]))


def enumerate_points():
    roots = {}
    for y in range(SIZE):
        roots.setdefault(mul(y, y), []).append(y)
    points = [O]
    for x in range(SIZE):
        rhs = add(mul(x, add(mul(x, x), A)), B)
        points.extend((x, y) for y in roots.get(rhs, ()))
    return points


def pe(x, e):
    """P_e(X) = (X-e)^2 - (3e^2+A)."""
    return sub(mul(sub(x, e), sub(x, e)), add(mul(3, mul(e, e)), A))


def shape(point, label):
    """An unnormalized rational function with divisor [2]^*([T-U]-[T]).

    A None return at a displayed denominator zero or at infinity skips
    that point; a zero numerator with nonzero denominator is evaluated.
    """
    if label is O:
        return 1
    if point is O:
        return None
    x, y = point
    denominator = pe(x, T)
    if denominator == 0:
        return None
    target = point_sum((T, 0), label)  # label=U=-U
    numerator = mul(2, y) if target is O else pe(x, target[0])
    return mul(numerator, inv(denominator))


def normalization(w):
    w2 = double(w)
    label = double(w2)
    if label is O:
        return O, P-1 if w2 == (T, 0) else 1
    midpoint = shape(w, label)
    assert midpoint is not None and midpoint != 0
    return label, inv(midpoint)


def main():
    points = enumerate_points()
    torsion = [p for p in points if double(double(double(p))) is O]
    assert len(points) == 1024 and len(torsion) == 64
    data = {w: normalization(w) for w in torsion}
    ranks = {w: i for i, w in enumerate(points)}
    table = {}
    for w, (label, scalar) in data.items():
        values = []
        for point in points:
            value = shape(point, label)
            values.append(None if value is None else mul(value, scalar))
        table[w] = values
        if label is not O:
            assert values[ranks[w]] == 1
    count = 0
    for w in torsion:
        for i, point in enumerate(points):
            original = table[w][i]
            conjugate = table[point_frob(w)][ranks[point_frob(point)]]
            assert conjugate == (None if original is None else frob(original))
            count += original is not None
    assert any(point_frob(w) != w for w in torsion)
    # The two-torsion label alone loses its scalar for all three nonzero labels.
    by_label = {}
    for w, (label, scalar) in data.items():
        by_label.setdefault(label, set()).add(scalar)
    assert len(by_label) == 4 and all(len(v) >= 2 for v in by_label.values())
    negative = [(w, z) for w in torsion for z in torsion
                if data[w][0] == data[z][0] and data[w][1] != data[z][1]
                and data[w][0] is not O]
    assert negative
    # Independent cocycle test. Translation in the pulled-back coordinate is
    # u/m = -2W. Exact constancy across evaluation points tests the divisors.
    generators = []
    for w in torsion:
        u = double(double(w))
        if u is not O and all(double(double(v)) != u for v in generators):
            generators.append(w)
    phases = set()
    for w, z in product(generators, repeat=2):
        shift = point_neg(double(w))
        total = point_sum(w, z)
        ratios = set()
        for i, q in enumerate(points):
            left = table[w][i]
            right = table[z][ranks[point_sum(q, shift)]]
            denominator = table[total][i]
            if None not in (left, right, denominator) and denominator != 0:
                ratios.add(mul(mul(left, right), inv(denominator)))
        assert len(ratios) == 1
        phase = ratios.pop()
        square = mul(phase, phase)
        fourth = mul(square, square)
        assert mul(fourth, fourth) == 1
        phases.add(phase)
    assert len(phases) >= 2
    print(f"F_31(i): {len(points)} curve points, {len(torsion)} labels in E[8].")
    print(f"Midpoint normalization verified for 48 nonperiod labels, signs for 16 period labels.")
    print(f"Frobenius covariance at {count} defined (label, point) pairs.")
    print(f"Nonzero two-torsion labels each have multiple normalizations; "
          f"{len(negative)} ordered wrong-label controls.")
    print(f"Nine cocycle tests gave constant eighth roots, with {len(phases)} distinct values.")


if __name__ == "__main__":
    main()
