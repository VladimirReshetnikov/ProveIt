#!/usr/bin/env python3
"""Universal polynomial majorizations used in the two witness clocks.

A term (a,e) denotes a*K**e, with a >= 0. After dividing by K**D,
each term decreases with integer K whenever e <= D. An exact comparison
at the first admissible K therefore certifies every subsequent K.
The analytic coverage results and the elementary logarithm steps are
stated and justified in witness.tex.
"""
from fractions import Fraction


def bound(label, start, degree, *terms):
    if not all(a >= 0 and 0 <= e <= degree for a, e in terms):
        raise ValueError("Invalid monotonicity certificate: " + label)
    full = sum(Fraction(a) * start**e for a, e in terms)
    if full > start**degree:
        raise ValueError("Endpoint inequality failed: " + label)


def checks():
    k = 2048
    # q <= K, Y+1 <= 5K, q+20 <= 2K. For the log rows use ceil(log2 K) <= K/4.
    bound("box height", k, 9, (18,0), (2,1), (500_000_000,5))
    bound("S", k, 10, (1,9), (8,0))
    bound("M", k, 22, (32,21))
    bound("D", k, 22, (1,0), (8,11), (8,21))
    bound("J", k, 2, (56,0), (44,1))
    bound("e", k, 3, (5,0), (Fraction(1,2),1), (6,2))
    bound("b", k, 1, (7,0), (Fraction(1,2),1))
    bound("u from e and M", k, 4, (1,3), (Fraction(11,2),1), (6,0))
    bound("v", k, 7, (1,3), (1,6), (2,5))
    # Both rectangular mesh counts <= 1 + 2 H * 1024 * (D+1) * 2^v.
    # Bound ceil(log_2 count) by v+13+31 ceil(log2 K).
    bound("mesh count bits", k, 8, (1,7), (13,0), (31,1))
    # Including sign coding, center numerators are bounded by 2*(H+2)*32L*count.
    bound("encoded center fields, bit length upper bound", k, 9, (1,8), (10,1), (10,0))
    bound("radius denominator, bit length upper bound", k, 9, (5,0), (1,4), (2,3))
    bound("coefficient fields, bit length upper bound", k, 9, (1,7), (22,1), (13,0))
    # 1+ceil(1024*q*S^2*2^v) <= 2048*q*S^2*2^v for the source's positive integers.
    bound("N, bit length upper bound", k, 9, (2,7), (43,1), (24,0))
    bound("k, bit length upper bound", k, 9, (1,7), (24,1), (12,0))
    bound("gamma bit stream", k, 11, (1,0), (2,10), (30,9), (3,1), (45,0))

    k = 1024
    bound("S", k, 2, (8,1))
    bound("U", k, 6, (65536,4))
    bound("alpha inverse", k, 12, (2**72,4))
    bound("t0 inverse", k, 19, (4,18))
    bound("c0 inverse", k, 45, (8,44))
    bound("x inverse", k, 208, (4**4,204))
    bound("delta inverse", k, 215, (4,214))
    bound("w inverse", k, 3, (32,2))
    bound("Nstar", k, 4, (2,3), (2,0))
    # C <= 16*10^6*K^4 and eps^{-1} <= 4K^2.
    bound("Bstar", k, 16, (512_000_000,7), (4_096_000_000,9), (16_384_000_000,11))
    bound("Astar", k, 233, (1,0), (1,216), (2,231))
    bound("ell(E_star)+5", k, 4, (10,0), (16,1), (6,2))
    bound("z0", k, 237, (4,233), (8,0), (215,1), (209,2))
    bound("ceil(log2(K^237+K^4))", k, 4, (1,0), (237,1))
    # Given z_N <= 2^(2K^4), log2(Y) <= 2*z_N + 2*(11+2K+6K^2).
    # The latter polynomial term is <= 2^(2K^4), and 3*2^(2K^4) <= 2^(K^6).
    bound("twice the log prefactor", k, 4, (22,0), (4,1), (12,2))
    bound("outer exponent after squaring", k, 6, (2,4), (2,0))
    print("Universal polynomial bounds for both witness clocks passed at K >= 2048 and K >= 1024.")


if __name__ == "__main__":
    checks()
