#!/usr/bin/env python3
"""Exact checks for the stationary position on two ordered sets of real nodes.
Requires Python 3.10+. All numerical operations below are rational.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod
from random import Random

counts = Counter()


def check(condition, group):
    if not condition:
        raise ValueError(f"failed {group}")
    counts[group] += 1


def sign(i):
    return (-1) ** i


def pairing(x, y, denominators):
    return sum((sign(i) * x[i] * y[i] / abs(w)
                for i, w in enumerate(denominators)), Q(0))


def exercise(a, b, d):
    L, s = len(a), len(b)
    M = s + d
    if L != s + 2*d + 1 or any(x <= y for x,y in zip(a, a[1:])):
        raise ValueError("invalid left nodes or rank")
    if any(x >= y for x,y in zip(b, b[1:])) or any(x >= y for x in a for y in b):
        raise ValueError("invalid right nodes or order")
    nodes = a + b
    if any(abs(x-y) < 1 for x,y in combinations(nodes, 2)):
        raise ValueError("nodes must be unit-separated for the stated bounds")
    D = max([Q(1)] + list(map(abs,a)) + [abs(x-y) for x in a for y in b])
    derivative = [prod((x-y for y in nodes if y != x), start=Q(1)) for x in nodes]
    left_derivative = derivative[:L]
    right_derivative = derivative[L:]
    # Check the entire Gram matrix in the monomial basis, equivalent by bilinearity
    # to all degree-bounded polynomials for these nodes.
    for n in range(2*M+1):
        raw = sum((t**n / w for t,w in zip(nodes,derivative)), Q(0))
        check(raw == (n == 2*M), "all moment degrees")
    for h in range(M+1):
        for k in range(M+1):
            A = sum((sign(i)*t**(h+k)/abs(w)
                     for i,(t,w) in enumerate(zip(a,left_derivative))), Q(0))
            B = sum((sign(j)*t**(h+k)/abs(w)
                     for j,(t,w) in enumerate(zip(b,right_derivative))), Q(0))
            check(A - B == sign(s) * (h == k == M), "signed polynomial Gram")

    # Square root scales remain symbolic. Off-diagonal Gram entries vanish
    # already before scaling. For diagonal entries we use the rational square.
    def q(t):
        return prod((t-y for y in b), start=Q(1))

    def erased(j,t):
        return prod((t-y for k,y in enumerate(b) if k != j), start=Q(1))

    flag = [[x**h * q(x) for x in a] for h in range(d+1)]
    columns = [[erased(j,x) for x in a] for j in range(s)]
    scale_squared = [abs(prod((t-x for x in a), start=Q(1))/erased(j,t))
                     for j,t in enumerate(b)]
    for h, v in enumerate(flag):
        for k, w in enumerate(flag):
            check(pairing(v,w,left_derivative) == sign(s)*(h==k==d), "flag Gram")
        for w in columns:
            check(pairing(v,w,left_derivative)==0, "mixed Gram")
        if h < d:
            check([x*z for x,z in zip(a,v)]==flag[h+1], "shift")

    for j, col in enumerate(columns):
        weighted_col = [x*z for x,z in zip(a,col)]
        for k, col_k in enumerate(columns):
            check(pairing(col, col_k, left_derivative)*scale_squared[j]
                  == sign(j)*(j==k), "isometry")
            check(pairing(weighted_col,col_k,left_derivative)*scale_squared[j]
                  == b[j]*sign(j)*(j==k), "compression")
        for i,x in enumerate(a):
            pprime = prod((x-y for h,y in enumerate(a) if h != i), start=Q(1))
            qprime = erased(j,b[j])
            mixed_sq = abs(scale_squared[j]*col[i]**2/left_derivative[i])
            cancelled = abs(erased(j,x) * prod((b[j]-y for h,y in enumerate(a)
                                              if h != i), start=Q(1)) / (pprime*qprime))
            check(mixed_sq==cancelled and mixed_sq <= D**(L+s-2), "mixed size")
    for h in range(2*d+1):
        for i,x in enumerate(a):
            entry_sq = abs((x**h*q(x))**2/left_derivative[i])
            check(entry_sq <= D**(2*h+s), "power size")

    # The certificate for the extended Krylov powers allows each power above d
    # when the *sum* of the two exponents is at most 2d.
    for h in range(2*d+1):
        for k in range(2*d+1-h):
            xh = [x**h*q(x) for x in a]
            xk = [x**k*q(x) for x in a]
            check(pairing(xh,xk,left_derivative) == sign(s)*(h+k==2*d), "extended Gram")
    if s == 1:
        exercise_witt(a, b[0], d, q, columns[0], left_derivative, D)
    counts["configurations"] += 1


def exercise_witt(a, beta, d, q, source_column, denominators, D):
    # w_i and z_j are stored before the common diagonal normalization U.
    N = 2*d
    n = d + 1
    L = len(a)
    w = [[x**i*q(x) for x in a] for i in range(N+1)]
    # Reversed p polynomial, then division by (1-beta*u) at the origin.
    pstar = [Q(1)]
    for x in a:
        ext = pstar + [Q(0)]
        for k, old in enumerate(pstar):
            ext[k+1] -= x*old
        pstar = ext
    c = [pstar[0]]
    for h in range(1, N+1):
        c.append(pstar[h] + beta*c[-1])
    check(all(abs(v) <= 2**L * D**h for h,v in enumerate(c)), "reciprocal size")
    z = [[-sum(c[h]*w[N-j-h][r] for h in range(N-j+1)) for r in range(L)]
         for j in range(d)]
    # Independent finite construction from coefficient-j Lagrange interpolation.
    p = list(reversed(pstar))
    for j in range(d):
        def tail(t):
            return sum(p[h]*t**(h-j-1) for h in range(j+1, L+1))
        check(all(z[j][i] == -(tail(x)-tail(beta)) for i,x in enumerate(a)),
              "Lagrange coefficient columns")
        for k in range(N-j+1):
            coeff = sum(p[h]*beta**(h-j-k-2) for h in range(j+k+2,L+1))
            check(coeff == c[N-j-k], "finite divided-difference coefficient")

    y = [[z[j][r] + sum(c[N-j-k]*w[k][r] for k in range(d))/2 for r in range(L)]
         for j in range(d)]
    for i, x in enumerate(a):
        pprime = abs(prod((x-v for v in a if x!=v),start=Q(1)))
        check(pprime >= factorial(i)*factorial(L-i-1) >= factorial(n-1)*factorial(n),
              "factorial denominator")
    check(Q(4**n,factorial(n-1))<=44, "uniform factorial budget")
    for j in range(d):
        for i in range(N+1):
            check(pairing(w[i],z[j],denominators)==(i==j), "complete coefficient duality")
        check(pairing(y[j], source_column,denominators)==0,"full Witt Gram")
        for k in range(d):
            check(pairing(z[j],z[k],denominators)==-c[N-j-k], "dual Hankel coefficients")
            check(pairing(y[j],y[k],denominators)==0, "full Witt Gram")
        for k in range(d+1):
            check(pairing(y[j],w[k],denominators)==(j==k), "full Witt Gram")
        for r in range(L):
            bound_sq = (N+1)**2 * 44**2 * D**(2*N+1)
            check(abs(y[j][r]**2/denominators[r]) <= bound_sq, "Witt column size")
    counts["Bessel completions"] += 1


def main():
    # Exhaust all ordered choices on small asymmetric integer grids.
    for d,s in [(0,0),(0,1),(0,2),(1,0),(1,1),(2,0),(1,2)]:
        L = s+2*d+1
        for left in combinations(range(-6,0),L):
            for right in combinations(range(4),s):
                exercise(tuple(map(Q,reversed(left))), tuple(map(Q,right)), d)
    # Reproducible larger nonuniform grids; affine rational shifts preserve gaps.
    rnd = Random(9783)
    for d,s in [(0,6),(1,4),(2,1),(3,3),(4,0),(4,5),(5,1),(6,1)]:
        for trial in range(4):
            shift = Q(trial-2,3)
            left = sorted(rnd.sample(range(-80,-1),s+2*d+1), reverse=True)
            right = sorted(rnd.sample(range(1,60),s))
            exercise(tuple(Q(x)+shift for x in left), tuple(Q(x)+shift for x in right), d)
    for k in sorted(counts):
        print(f"{k}: {counts[k]}")
    print("PASS")


if __name__ == "__main__":
    main()
