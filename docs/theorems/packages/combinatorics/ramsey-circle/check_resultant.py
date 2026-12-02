#!/usr/bin/env python3
"""Check the degree-two transfer identities symbolically (Python 3 and SymPy)."""
from sympy import Matrix, Rational, expand, symbols


def minors(p, q):
    """The leading-middle, leading-constant, and middle-constant minors."""
    return (p[0] * q[1] - p[1] * q[0],
            p[0] * q[2] - p[2] * q[0],
            p[1] * q[2] - p[2] * q[1])


def resultant(p, q):
    lm, lc, mc = minors(p, q)
    return lc**2 - lm * mc


def evaluate(p, z):
    return p[0] * z**2 + p[1] * z + p[2]


def pencil(p, q, u, v):
    return tuple(v * a - u * b for a, b in zip(p, q))


def symbolic_checks():
    p = symbols("p0:3")
    q = symbols("q0:3")
    sylvester = Matrix([[*p, 0], [0, *p], [*q, 0], [0, *q]])
    assert expand(sylvester.det() - resultant(p, q)) == 0

    u, v, w, h = symbols("u v w h")
    bracket = u * h - v * w
    left = pencil(p, q, u, v)
    right = pencil(p, q, w, h)
    # Each minor picks up the bracket. The resultant, quadratic in
    # the three minors, therefore picks up its square.
    for initial, transformed in zip(minors(p, q), minors(left, right)):
        assert expand(transformed - bracket * initial) == 0

    s = symbols("s")
    for i in ("L", "R"):
        numer = symbols(f"{i}A {i}B {i}C")
        denom = (*symbols(f"{i}D {i}E"), 1)
        poly = pencil(numer, denom, evaluate(numer, s), evaluate(denom, s))
        assert expand(poly[2] + poly[1] * s + poly[0] * s**2) == 0
    # Generic coefficient triples of two independently chosen quadratics
    # with this common root, in the same order as the Sylvester matrix.
    a, b, c, d = symbols("a b c d")
    common_left = (a, b, -a*s**2 - b*s)
    common_right = (c, d, -c*s**2 - d*s)
    assert expand(resultant(common_left, common_right)) == 0
    # A common projective root [1:0] means the leading coefficients vanish.
    assert resultant((0, a, b), (0, c, d)) == 0
    print("Binary resultant, diagonal specialization, and common-root identities: PASS")


def interpolation_check():
    numer, denom = (3, 2, -4), (2, 1, 1)
    assert resultant(numer, denom) != 0
    seeds = (-3, -1, 0, 2, 5)
    ys = [Rational(evaluate(numer, t), evaluate(denom, t)) for t in seeds]
    system = Matrix([[t**2, t, 1, -y * t**2, -y * t]
                     for t, y in zip(seeds, ys)])
    assert system.inv() * Matrix(ys) == Matrix([*numer, *denom[:2]])
    print("Five exact evaluations recover the normalized degree-two map: PASS")


if __name__ == "__main__":
    symbolic_checks()
    interpolation_check()
