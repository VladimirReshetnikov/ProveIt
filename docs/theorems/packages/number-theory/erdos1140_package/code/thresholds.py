#!/usr/bin/env python3
"""Thresholds for the problem  n - a x^2  (Lemma 3 of the paper).

For X >= 100 put  n = a (X+2)^2 / 4,  so that  X = 2 sqrt(n/a) - 2  and  log(4 a n) = 2 log(a (X+2)).
The split-prime inequality follows from

   sqrt(X)/log^2 X  >  (1/(2 pi) + 3/log X) * 2 log(a (X+2)) / log X
                       + 1/(4 pi) + (1/(2 pi) + 12/log X)/log X + (2 omega(a) + 4)/(sqrt(X) log X).   (*)

For X > e^4 the left side increases with X and every term on the right decreases, so (*) holds for
all X >= X0(a) once it holds at X0(a).  The script finds the least integer X0(a) >= 100 satisfying (*)
with a relative margin 1e-9 and prints  N0(a) = floor(a (X0+2)^2 / 4) + 1.
usage: thresholds.py [amax]
"""
import math, sys
def omega(a):
    c, p = 0, 2
    while p * p <= a:
        if a % p == 0:
            c += 1
            while a % p == 0: a //= p
        p += 1
    return c + (a > 1)
def holds(a, X):
    lx = math.log(X)
    lhs = math.sqrt(X) / lx**2
    rhs = ((1/(2*math.pi) + 3/lx) * (2*math.log(a*(X+2))/lx) + 1/(4*math.pi)
           + (1/(2*math.pi) + 12/lx)/lx + (2*omega(a) + 4)/(math.sqrt(X)*lx))
    return lhs > rhs * (1 + 1e-9)
def threshold(a):
    X = 100
    while not holds(a, X): X += 1
    return X, a * (X + 2)**2 // 4 + 1
if __name__ == "__main__":
    amax = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for a in range(1, amax + 1):
        X0, N0 = threshold(a)
        print(a, X0, N0)
