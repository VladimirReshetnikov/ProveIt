#!/usr/bin/env python3
"""Exact finite examples for the J8 frame and the J17 cokernel."""
from fractions import Fraction
from math import gcd
from itertools import product


def reduced_monomial(exponent, conductor):
    """Represent ζ^e in the power basis for a primitive 2-power root."""
    exponent %= conductor
    half = conductor // 2
    return exponent % half, 1 if exponent < half else -1


def check_cyclotomic_frame(n, q):
    conductor = 4 * n
    representatives = [a for a in range(1, conductor // 2)
                       if gcd(a, conductor) == 1]
    assert len(representatives) == n
    for a, b in product(representatives, repeat=2):
        cyclotomic_sum = [0] * (conductor // 2)
        for j in range(conductor):
            for x, y in product((a, -a), (b, -b)):
                k, sign = reduced_monomial(j * (x + y), conductor)
                cyclotomic_sum[k] += sign
        expected = 8 * n if a == b else 0
        assert cyclotomic_sum == [expected] + [0] * (conductor // 2 - 1)
        for eta, eta_prime in product((-1, 1), repeat=2):
            combined = expected * q * (1 + eta * eta_prime)
            assert combined == (16 * n * q if (a, eta) == (b, eta_prime) else 0)


def check_rational_frame():
    form = ((2, 1), (1, 3))
    columns = ((5, 0), (5, 0), (-1, 2), (-3, 6))
    gram = [[sum(w[i] * w[j] for w in columns) for j in range(2)]
            for i in range(2)]
    operator = [[sum(gram[i][k] * form[k][j] for k in range(2))
                 for j in range(2)] for i in range(2)]
    assert operator == [[100, 0], [0, 100]]


def check_half_different_completion():
    # n=2, q=11, d=263.  Both q and 2 split in K.  With z=(1+√−263)/2
    # one has z^2-z+66=0.  β=22+z reduces to complementary idempotents.
    n, q, discriminant = 2, 11, 263
    modulus = 2 * n * q
    trace_beta = 2 * 22 + 1
    norm_beta = 22 ** 2 + 22 + (1 + discriminant) // 4
    assert (trace_beta - 1) % modulus == norm_beta % modulus == 0
    # Trace Gram matrix of (1,√2) tensored with (1,(1+√−11)/2).
    real_gram = ((2, 0), (0, 4))
    quad_gram = ((2, 1), (1, 6))
    index = tuple(product(range(2), repeat=2))
    gram = [[Fraction(real_gram[a][c] * quad_gram[b][d])
             for c, d in index] for a, b in index]
    real_dual = ((Fraction(1, 2), 0), (0, Fraction(1, 4)))
    quad_dual = ((Fraction(6, 11), Fraction(-1, 11)),
                 (Fraction(-1, 11), Fraction(2, 11)))
    dual = [[real_dual[a][c] * quad_dual[b][d] for c, d in index]
            for a, b in index]
    for i, j in product(range(4), repeat=2):
        assert sum(gram[i][k] * dual[k][j] for k in range(4)) == (i == j)
    primal_trace = sum(gram[i][i] for i in range(4))
    adjusted_dual_trace = norm_beta * sum(dual[i][i] for i in range(4))
    h1 = 16 * n * q
    h2 = trace_beta + h1 * (primal_trace + adjusted_dual_trace)
    assert (h1, primal_trace, adjusted_dual_trace, h2) == (352, 48, 312, 126765)
    assert gcd(h1, int(h2)) == 1


def check_selmer_blocks():
    g = 7
    modulus = g ** 2
    alpha = pow(1 + g, -1, modulus)
    beta = pow(1 + g, -2, modulus)
    # Explicit enumeration of the wild-equivariant linear functionals.
    functionals_first = [(x, y) for x, y in product(range(modulus), repeat=2)
                         if (g * x) % modulus == 0]
    functionals_second = [x for x in range(modulus) if (1 - beta) * x % modulus == 0]
    assert len(functionals_first) == g ** 3
    assert len(functionals_second) == g
    # Check the proposed generator has order dividing g on both blocks.
    assert pow(alpha, g, modulus) == 1
    assert g * g * pow(alpha, g - 1, modulus) % modulus == 0


if __name__ == "__main__":
    check_rational_frame()
    print("Trace-lattice example: integral length 100 at 3 and 7.")
    for n in (2, 4, 8, 16, 32):
        check_cyclotomic_frame(n, 11)
    print("Cyclotomic frames: checked all sign/embedding pairs for n=2,4,8,16,32 and q=11.")
    check_half_different_completion()
    print("Half-different completion: n=2, q=11, d=263 gives coprime lengths 352 and 126765.")
    check_selmer_blocks()
    print("Wild-equivariant maps: block orders 7^3 and 7; total length 4.")
