#!/usr/bin/env python3
"""Exact checks for the primary-projector conjugator and the compact radius."""
from itertools import product
from random import Random
from sympy import Matrix, Poly, Rational, diag, eye, invert, symbols, zeros

t = symbols('t')
rng = Random(23297)


def evaluate(poly, matrix):
    value = zeros(matrix.rows)
    for coefficient in poly.all_coeffs():
        value = value * matrix + coefficient * eye(matrix.rows)
    return value


def block(a, z, b):
    return a.row_join(z).col_join(zeros(b.rows, a.cols).row_join(b))


def jordan(size, root):
    out = root * eye(size)
    for j in range(size - 1):
        out[j, j + 1] = 1
    return out


def rational_checks():
    pairs = [(jordan(r, 1), jordan(s, 1 + 2**e))
             for r, s, e in product((1, 2, 3), (1, 2), (0, 2, 5))]
    # Two quadratic factors coincide modulo 3. Several blocks have a repeated root.
    pairs += [(Matrix([[0, -1], [1, 0]]), Matrix([[0, -4], [1, 0]])),
              (diag(jordan(2, 1), jordan(1, 3)), jordan(2, 5))]
    cases = 0
    for a, b in pairs:
        A, B = Poly(a.charpoly(t).as_expr(), t), Poly(b.charpoly(t).as_expr(), t)
        e = B * invert(B, A)
        r, s = a.rows, b.rows
        for _ in range(6):
            z = Matrix(r, s, lambda i, j: Rational(rng.randint(-5, 5), 2**rng.randrange(3)))
            c = Matrix(r, s, lambda i, j: rng.randint(-2, 2))
            y = block(a, z, b)
            n = block(eye(r), c, eye(s))
            yy = y * n
            p, pp = evaluate(e, y), evaluate(e, yy)
            d = pp - p
            D = d[:r, r:]
            assert p*p == p and pp*pp == pp
            assert p[:r, :r] == eye(r) and p[r:, :] == zeros(s, s+r)
            assert d == block(zeros(r), D, zeros(s))
            assert d*d == zeros(r+s)
            assert (eye(r+s)+d)*yy == y*(eye(r+s)+d)
            assert a*D-D*b == a*c
            # Block translation is invariant along the entire upper-radical orbit.
            assert evaluate(e, block(a, a*c, b)) - evaluate(e, block(a, zeros(r,s), b)) == d
            cases += 1
    return cases


def radius_checks():
    # y=[[a,z],[0,b]], a=1, b=1+p^s. Integral z has a compactly supported
    # zero-mean residue character combination. Nonintegral z gives zero.
    # Conjugating by n_(j/p^s) shifts z by +/-j. H/N_small is Z/p^2 here.
    count_avg = count_graph = 0
    for p, s in product((2, 3, 5, 7), (1, 2, 3)):
        def f(z):
            if z.denominator % p == 0:
                return 0
            return p-1 if z.numerator % p == 0 else -1
        for j in range(p**2):
            for z in (Rational(j, 1), Rational(j, p)):
                assert sum(f(z+i) for i in range(p)) == 0
                assert sum(f(z-u) for u in range(p**2)) == 0
                count_avg += 1
        # The integral radical cannot give the required cancellation at z=0.
        assert sum(f(Rational((p**s)*u, 1)) for u in range(p)) == p*(p-1)
        # Graph L is mapped by x to L/(1+xL). Check numerator and unit denominator.
        m = s+1
        for q, u in product(range(-p, p+1), repeat=2):
            L, x = Rational(p**m*q), Rational(u, p**s)
            divisor = 1+x*L
            assert divisor.p != 0 and divisor.p % p != 0 and divisor.q % p != 0
            new = L/divisor
            assert (new/(1-x*new)) == L and new.q % p != 0 and new.p % (p**m) == 0
            count_graph += 1
        # At the boundary m=s the graph chart can fail to be preserved.
        assert 1 + Rational(-1,p**s)*p**s == 0
    return count_avg, count_graph


if __name__ == '__main__':
    print(f"Projector conjugation verified in {rational_checks()} exact rational block examples.")
    avg, graph = radius_checks()
    print(f"Cuspidal sums and compact-radical averages verified at {avg} test arguments.")
    print(f"Graph action and inverse verified in {graph} integral and fractional cases.")
    print("The insufficient integral averaging subgroup and the sharp chart boundary were tested at all 12 parameter pairs.")
