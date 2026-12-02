#!/usr/bin/env python3
"""Threshold for the three-positive-squares theorem (Lemma 4 of the paper).

For X > e^4 the inequality

  sqrt(X)/log^2 X > (1/(2 pi) + 3/log X) * 2 log(2 (X+1)) / log X + 1/(4 pi)
                    + (1/(2 pi) + 12/log X)/log X + (2 log(X+1)/log 3 + 4)/(sqrt(X) log X)      (*)

has an increasing left side and a decreasing right side.  The script prints the least integer
X0 >= 100 for which (*) holds (with relative margin 1e-9) and N0 = (X0 + 1)^2.
"""
import math
def holds(X):
    lx = math.log(X)
    lhs = math.sqrt(X) / lx**2
    rhs = ((1/(2*math.pi) + 3/lx) * 2*math.log(2*(X+1))/lx + 1/(4*math.pi)
           + (1/(2*math.pi) + 12/lx)/lx + (2*math.log(X+1)/math.log(3) + 4)/(math.sqrt(X)*lx))
    return lhs > rhs * (1 + 1e-9), lhs, rhs
X = 100
while not holds(X)[0]: X += 1
print("X0 =", X, " lhs = %.6f rhs = %.6f" % holds(X)[1:], " N0 =", (X + 1)**2)
