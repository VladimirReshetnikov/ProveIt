#!/usr/bin/env python3
"""
Numerical evaluation of the analytic lower bound of Theorem 1.2.

For a squarefree d = n^2 + r with r | 4n, discriminant D >= 10^10, the paper
proves under the Riemann hypothesis for L(s, chi_D)

    h(d) >= sqrt(D) / ( 4 log(2 sqrt(d) + 3) * B(D) ),
    B(D) = (12 e^gamma / pi^2) (loglog D - log 2 + 1/2 + 1/loglog D + 14 loglog D / log D),

where 1/L(1, chi_D) <= B(D) is Theorem 1.5 of Lamzouri-Li-Soundararajan.
This script evaluates the bound (with d replaced by D, which only weakens it)
at D = 10^10 and checks on a grid that it increases with D.
"""
from math import log, sqrt, pi, exp

EULER_GAMMA = 0.5772156649015329
C = 12 * exp(EULER_GAMMA) / pi ** 2


def B(D):
    L, LL = log(D), log(log(D))
    return C * (LL - log(2) + 0.5 + 1 / LL + 14 * LL / L)


def lower(D):
    return sqrt(D) / (4 * log(2 * sqrt(D) + 3) * B(D))


print(f"12 e^gamma / pi^2 = {C:.6f}")
D0 = 1e10
print(f"B(10^10) = {B(D0):.4f}   (so L(1, chi_D) >= {1 / B(D0):.5f})")
print(f"lower bound for h at D = 10^10: {lower(D0):.3f}")
prev = lower(D0)
ok = True
x = 10.0
while x <= 300:
    x += 0.001
    cur = lower(10 ** x)
    ok &= cur > prev
    prev = cur
print(f"bound increasing on the grid 10^10 .. 10^300 (step 0.001 in log10 D): {ok}")
for e in (10, 11, 12, 15, 20, 30):
    print(f"  D = 10^{e}:  h >= {lower(10.0 ** e):.1f}")
print()
print("quantities used in the monotonicity proof (Section 3), at D = 10^10:")
l0 = log(D0)
print(f"  ell = log D = {l0:.4f},  b(ell) = {B(D0) / C:.4f},  log ell - 0.2 = {log(l0) - 0.2:.4f},"
      f"  1/ell = {1 / l0:.4f},  log(2 sqrt D + 3) = {log(2 * sqrt(D0) + 3):.4f}")
