#!/usr/bin/env python3
"""Reference identities for the explicit commutative local algebra.

Uses schoolbook matrix multiplication. This is a correctness demonstrator,
not an implementation of the accepted fast matrix-multiplication input.
Only Python's standard library is required.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import product
import argparse
import json
from pathlib import Path
import random


def mat_add(A, B, p):
    return tuple(tuple((a + b) % p for a, b in zip(ra, rb)) for ra, rb in zip(A, B))


def mat_scale(a, A, p):
    return tuple(tuple(a * x % p for x in row) for row in A)


def mat_mul(A, B, p):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(len(B))) % p
                       for j in range(len(B[0]))) for i in range(len(A)))


def zero(m, n):
    return tuple(tuple(0 for _ in range(n)) for _ in range(m))


class LocalAlgebra:
    def __init__(self, rows, inner, cols, prime):
        self.rows, self.inner, self.cols, self.p = rows, inner, cols, prime
        self.dim = 1 + rows * inner + inner * cols + rows * cols
        self.zero = (0, zero(rows, inner), zero(inner, cols), zero(rows, cols))
        self.one = (1, *self.zero[1:])

    def add(self, A, B):
        return ((A[0] + B[0]) % self.p,
                *(mat_add(a, b, self.p) for a, b in zip(A[1:], B[1:])))

    def scale(self, c, A):
        return (c * A[0] % self.p,
                *(mat_scale(c, a, self.p) for a in A[1:]))

    def mul(self, A, B):
        a, X, Y, Z = A
        b, XX, YY, ZZ = B
        p = self.p
        return (a * b % p,
                mat_add(mat_scale(a, XX, p), mat_scale(b, X, p), p),
                mat_add(mat_scale(a, YY, p), mat_scale(b, Y, p), p),
                mat_add(mat_add(mat_scale(a, ZZ, p), mat_scale(b, Z, p), p),
                        mat_add(mat_mul(X, YY, p), mat_mul(XX, Y, p), p), p))

    def easy_mul(self, A, B):
        # The comparison algebra has the same coordinates but a square-zero radical.
        return (A[0] * B[0] % self.p,
                *(mat_add(mat_scale(A[0], b, self.p), mat_scale(B[0], a, self.p), self.p)
                  for a, b in zip(A[1:], B[1:])))

    def easy_poly_eval(self, coeffs, A):
        out = self.zero
        for c in reversed(coeffs):
            out = self.add(self.easy_mul(out, A), self.scale(c, self.one))
        return out

    def inverse(self, A):
        a, X, Y, Z = A
        if a == 0:
            raise ZeroDivisionError('The scalar part must be nonzero.')
        v = pow(a, -1, self.p)
        return (v, mat_scale(-v*v, X, self.p), mat_scale(-v*v, Y, self.p),
                mat_add(mat_scale(-v*v, Z, self.p),
                        mat_scale(2*v*v*v, mat_mul(X, Y, self.p), self.p), self.p))

    def rand(self, rng, scalar=None):
        def rm(m, n):
            return tuple(tuple(rng.randrange(self.p) for _ in range(n)) for _ in range(m))
        return (rng.randrange(self.p) if scalar is None else scalar,
                rm(self.rows, self.inner), rm(self.inner, self.cols), rm(self.rows, self.cols))

    def poly_eval(self, coeffs, A):
        out = self.zero
        for c in reversed(coeffs):
            out = self.add(self.mul(out, A), self.scale(c, self.one))
        return out

    def first_jet_eval(self, coeffs, A):
        a = A[0]
        value = derivative = 0
        for c in reversed(coeffs):
            value, derivative = (a*value+c) % self.p, (a*derivative+value) % self.p
        return self.add(self.scale(value, self.one), self.scale(derivative, (0, *A[1:])))

    def chart(self, A, inverse=False):
        # On the unit slice a=1; this returns its radical/additive coordinates.
        X, Y, Z = A[1:]
        return (X, Y, mat_add(Z, mat_scale(1 if inverse else -1, mat_mul(X, Y, self.p), self.p), self.p))


def omega(a, b, c):
    x, y, z = sorted(map(Fraction, (a, b, c)), reverse=True)
    penalty = max(Fraction(0), (x+y)*z-x*y)
    return x + y + penalty*penalty/(4*x*y*z)


def verify(seed=20261202):
    rng = random.Random(seed)
    counts = {}
    def check(name, statement):
        assert statement, name
        counts[name] = counts.get(name, 0) + 1

    for prime in (2, 3, 5, 7):
        for shape in ((1, 1, 1), (2, 2, 2), (2, 3, 1), (1, 2, 3)):
            alg = LocalAlgebra(*shape, prime)
            for _ in range(125):
                A, B, C = (alg.rand(rng) for _ in range(3))
                check('associativity', alg.mul(alg.mul(A, B), C) == alg.mul(A, alg.mul(B, C)))
                check('commutativity', alg.mul(A, B) == alg.mul(B, A))
                check('distributivity', alg.mul(A, alg.add(B, C)) == alg.add(alg.mul(A, B), alg.mul(A, C)))
                check('unit', alg.mul(A, alg.one) == A)
                rA, rB, rC = ((0, *a[1:]) for a in (A, B, C))
                check('radical_cube_zero', alg.mul(alg.mul(rA, rB), rC) == alg.zero)
                expected_square = (0, alg.zero[1], alg.zero[2], mat_scale(2, mat_mul(A[1], A[2], prime), prime))
                check('radical_square_formula', alg.mul(rA, rA) == expected_square)
                left = (0, A[1], alg.zero[2], alg.zero[3])
                right = (0, alg.zero[1], B[2], alg.zero[3])
                check('matrix_product_restriction', alg.mul(left, right)[3] == mat_mul(A[1], B[2], prime))
                unit = (rng.randrange(1, prime), *A[1:])
                check('inverse', alg.mul(unit, alg.inverse(unit)) == alg.one)
                g, h = (1, *A[1:]), (1, *B[1:])
                chart_g, chart_h = alg.chart(g), alg.chart(h)
                check('chart_homomorphism', alg.chart(alg.mul(g, h)) == tuple(mat_add(x, y, prime) for x, y in zip(chart_g, chart_h)))
                check('chart_inverse', alg.chart((1, *chart_g), inverse=True) == g[1:])
                if prime == 2:
                    check('characteristic_two_square_zero', alg.mul(rA, rA) == alg.zero)
                    check('characteristic_two_involution', alg.chart((1, *chart_g)) == g[1:])
                    check('characteristic_two_self_inverse', alg.mul(g, g) == alg.one)
                    coeffs = [rng.randrange(prime) for _ in range(rng.randrange(1, 13))]
                    check('characteristic_two_functional_calculus', alg.poly_eval(coeffs, A) == alg.first_jet_eval(coeffs, A))
                    check('identical_unary_calculus_in_easy_and_hard_algebras', alg.poly_eval(coeffs, A) == alg.easy_poly_eval(coeffs, A))
                    fast_inverse = (unit[0], *unit[1:])  # GF(2): unit scalar necessarily one.
                    check('characteristic_two_inverse_formula', alg.inverse(unit) == fast_inverse)

    # Exhaustive associativity for the 16-element, four-dimensional algebra over GF(2).
    tiny = LocalAlgebra(1, 1, 1, 2)
    elems = [(a, ((x,),), ((y,),), ((z,),)) for a, x, y, z in product(range(2), repeat=4)]
    for A, B, C in product(elems, repeat=3):
        check('exhaustive_GF2_associativity', tiny.mul(tiny.mul(A, B), C) == tiny.mul(A, tiny.mul(B, C)))

    exponents = []
    for rho in (Fraction(1, 2), Fraction(3, 5), Fraction(2, 3), Fraction(3, 4), Fraction(4, 5), Fraction(1)):
        value = omega(1, 1, rho)/2
        formula = 1 + (2*rho-1)**2/(8*rho)
        check('rectangular_exponent_identity', value == formula)
        exponents.append({'rho': str(rho), 'dimension_exponent': str(value), 'decimal': float(value)})
    return {'status': 'PASS', 'seed': seed, 'checks': counts, 'total_checks': sum(counts.values()),
            'exponents': exponents,
            'scope': 'Finite-field identity checks only. Lower bounds are proved symbolically in the paper; this program uses schoolbook matrix multiplication.'}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path)
    args = ap.parse_args()
    result = verify()
    text = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
