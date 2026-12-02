#!/usr/bin/env python3
"""
Numerical checks for Section 4 of the paper (irrational hyperbolic volumes).

Checks, in double precision:
  * Catalan's constant G = L(2, chi_{-4}) from the Hurwitz zeta function;
  * 8 * Lobachevsky(pi/4) = 4 G  (volume of the regular ideal octahedron);
  * zeta_{Q(i)}(2) = zeta(2) L(2, chi_{-4}) = pi^2 G / 6, by a direct lattice sum;
  * Humbert's formula: covol PSL_2(Z[i]) = |D|^{3/2} zeta_K(2) / (4 pi^2) = G / 3;
  * the index-12 and index-24 covers: 4 G (Whitehead link) and 8 G (Borromean rings);
  * Borel's formula over k = Q(i):  covol = (G/3) * prod (N p - 1), tabulated
    for a few ramification sets.

Requires numpy and scipy only.
"""
from fractions import Fraction
import numpy as np
from scipy.special import zeta
from scipy.integrate import quad

G = (zeta(2, 0.25) - zeta(2, 0.75)) / 16.0
G_ref = 0.915965594177219015054603514932384110774
print(f"Catalan's constant  G = {G:.15f}   (reference {G_ref:.15f}, diff {abs(G - G_ref):.1e})")

lob = lambda th: -quad(lambda t: np.log(abs(2 * np.sin(t))), 0, th, limit=200)[0]
v_oct = 8 * lob(np.pi / 4)
print(f"8 * Lobachevsky(pi/4)   = {v_oct:.12f}")
print(f"4 * G                   = {4 * G:.12f}   diff {abs(v_oct - 4 * G):.1e}")

# zeta_K(2) for K = Q(i): (1/4) * sum over nonzero Gaussian integers of N^{-2}
R = 3000
a = np.arange(-R, R + 1)
n2 = a[:, None] ** 2 + a[None, :] ** 2
n2 = n2[n2 > 0].astype(float)
inside = n2[n2 <= R * R]
partial = 0.25 * np.sum(inside ** -2.0)
tail = 0.25 * np.pi / (R * R)          # (1/4) * integral_{r>R} 2 pi r r^{-4} dr
zK = partial + tail
print(f"zeta_K(2), lattice sum  = {zK:.9f}")
print(f"pi^2 G / 6              = {np.pi ** 2 * G / 6:.9f}   diff {abs(zK - np.pi ** 2 * G / 6):.1e}")

humbert = 4 ** 1.5 * (np.pi ** 2 * G / 6) / (4 * np.pi ** 2)
print(f"Humbert covolume of PSL_2(Z[i]) = {humbert:.12f}   G/3 = {G / 3:.12f}")
print(f"index 12 in PGL_2(Z[i]), i.e. 12 * G/3 = {12 * G / 3:.10f}  (Whitehead link complement: 3.6638623767...)")
print(f"index 24 in PGL_2(Z[i]), i.e. 24 * G/3 = {24 * G / 3:.10f}  (Borromean rings complement: 7.3277247534...)")

print()
print("Borel's formula over Q(i): covol P rho(O^1) = (G/3) * prod_{p | Delta(A)} (N p - 1)")
primes = {"(1+i)": 2, "(2+i)": 5, "(2-i)": 5, "(3)": 9, "(3+2i)": 13, "(3-2i)": 13}
sets = [(), ("(1+i)", "(2+i)"), ("(2+i)", "(2-i)"), ("(1+i)", "(3)"), ("(2+i)", "(3)"),
        ("(1+i)", "(2+i)", "(2-i)", "(3)")]
for S in sets:
    q = Fraction(1, 3)
    for p in S:
        q *= primes[p] - 1
    kind = "non-cocompact (matrix algebra)" if not S else "cocompact (division algebra)"
    print(f"  Ram_f(A) = {{{', '.join(S)}}}: covolume = {q} * G = {float(q) * G:.10f}   {kind}")
