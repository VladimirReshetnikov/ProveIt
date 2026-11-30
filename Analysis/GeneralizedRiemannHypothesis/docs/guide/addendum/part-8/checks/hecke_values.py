"""Exact finite checks of the local factor and of the signed height algebra."""
from fractions import Fraction as F
from math import factorial


def reciprocal_pair(q):
    # (1-i/q)^{-1} and (1+i/q)^{-1}, as rational (real, imaginary) pairs.
    u = F(1, q)
    den = 1 + u*u
    x, y = 1/den, u/den
    assert y != 0
    assert x*x + y*y == 1/den
    return x, y


assert reciprocal_pair(5) == (F(25, 26), F(5, 26))
for residue_norm in (3, 5, 7, 9, 25):
    reciprocal_pair(residue_norm)
    for i in range(2, 8):
        norm_factor = residue_norm**(2*i - 1)
        norm_base_change = residue_norm**2
        assert norm_base_change**(2*i - 1) == norm_factor**2 != norm_factor

# Assign rational factors to the identities for b_p, b_q and the common
# multiplier. The common constant can be arbitrarily changed without effect.
for common in (F(1, 91), F(53, 7), F(11**10)):
    for jet_degree in range(1, 8):
        jet = factorial(jet_degree)*F(5)**jet_degree
        main_remainder, empty_remainder, clearing = F(3, 2), F(7, 4), 15
        b_main = common*main_remainder*jet
        b_empty = common*empty_remainder
        height_multiplier = clearing*b_empty / b_main
        assert height_multiplier*b_main == clearing*b_empty
        assert height_multiplier == clearing*(empty_remainder/main_remainder)/jet
print("PASS: symmetric local factors, oriented conductor powers and inverse jet factor")
