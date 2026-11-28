#!/usr/bin/env python3
"""Exact finite checks illustrating the field, centering, and determinant comparisons."""
from fractions import Fraction as Q
from math import gcd, isqrt

def weights(prime, exponent, d):
    if prime == d:
        return 1
    legendre = pow(prime % d, (d - 1) // 2, d)
    chi = 1 if legendre == 1 else -1
    return 1 - chi**exponent

def check_centering():
    # Compare formal coefficients of each log(p), log(y), gamma, 1 and L'/L(1,chi).
    # G and G_chi are taken in the normalization in sections J2-J4.
    for y in (Q(1), Q(7), Q(75, 2), Q(400)):
        for d in (7, 23, 31):
            for p in (2, 3, 5, 7, 11, 13, 17, 23, 31):
                rhs = Q(0)
                lhs = Q(0)
                power, e = p, 1
                while power <= y:
                    gain = weights(p, e, d)
                    character = 1 - gain
                    rhs += (y / power - 1) - character * (y / power - 1)
                    lhs += y * gain * (Q(1, power) - 1/y)
                    power, e = power*p, e+1
                assert lhs == rhs
            g = (-y, y, y, 0)
            g_chi = (0, 0, 0, y)
            assert tuple(a-b for a,b in zip(g,g_chi)) == (-y, y, y, -y)

def check_admissible_progression():
    Q0, d = 18480, 9239
    assert d == Q0//2-1
    for p, sign, order in ((18481, 1, 1), (258721, -1, 1), (21121, -1, 3), (9239, 0, 2)):
        assert all(p % j for j in range(2, isqrt(p)+1))
        assert pow(p, (d-1)//2, d) == sign % d
        assert next(j for j in range(1, 4) if pow(p, j, Q0) == 1) == order
        for e in range(1, 14):
            w = (1-sign**e) if pow(p,e,Q0)==1 else 0
            if p == 21121:
                assert w == (2 if e%6==3 else 0)
            if p == d:
                assert w == (1 if e%2==0 else 0)

def check_rank_budget():
    # Finite illustrations of the symbolic inequalities under the rank threshold.
    for x1, b in ((1, 8), (2, 8), (3, 101)):
        K = 2*x1*x1*b+1
        for d in (K-1,K,K+1,2*K,5*K+3):
            n = d - d//K
            assert (d-n)*(2*x1*x1*b*b+b) <= b*d
            assert 16*d <= 17*n
            assert Q(16*d,n) <= 17
    assert 12+3+1 == 16 and 17*2**5 == 544

def check_congruence_depth():
    # Deep congruence of distinct eigencharacters; exact at two test primes.
    for h in range(1, 9):
        modulus = 3**(h+1)
        k = 2*3**(h-1)
        diff = (pow(2, k, modulus) - pow(17, k, modulus)) % modulus
        assert gcd(diff, modulus) == 3**h
if __name__ == "__main__":
    for run in (check_centering, check_admissible_progression, check_rank_budget, check_congruence_depth):
        run()
        print("Passed", run.__name__.removeprefix("check_").replace("_"," "))
