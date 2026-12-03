#!/usr/bin/env python3
"""Exact finite checks of the odd-cycle lift. Python 3 standard library only.

These checks validate algebraic identities and the finite construction, not the
imported arithmetic lower bounds or the asymptotic assertions.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
import random


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(A, B):
    """Integer or rational matrix multiplication, skipping zero entries."""
    C = [[0] * len(B[0]) for _ in A]
    for i, row in enumerate(A):
        for k, a in enumerate(row):
            if a:
                for j, b in enumerate(B[k]):
                    if b:
                        C[i][j] += a * b
    return C


def powers(A, t):
    out = [eye(len(A))]
    for _ in range(t):
        out.append(mm(out[-1], A))
    return out


def diag(A):
    return [A[i][i] for i in range(len(A))]


def trace(A):
    return sum(diag(A))


def cycle(X):
    d = len(X)
    sizes = [len(x) for x in X]
    off = [0]
    for s in sizes:
        off.append(off[-1] + s)
    M = off[-1]
    A = [[0] * M for _ in range(M)]
    for h, x in enumerate(X):
        i0, j0 = off[h], off[(h + 1) % d]
        for i, row in enumerate(x):
            for j, a in enumerate(row):
                A[i0+i][j0+j] = A[j0+j][i0+i] = a
    return A


def chain_product(X):
    z = X[0]
    for x in X[1:]:
        z = mm(z, x)
    return z[0][0]


def kernel_numerator(A, q, N, K, z=1):
    """Return integer numerators of P(z), common denominator, and residual.

    mu = 1/(8*N**K), lambda = mu/(8*q), P(z)=P0+z*lambda*U*A*U^T.
    A has integer entries; the pair contrasts supply the factor 1/2.
    """
    M = len(A)
    assert 2*M <= N and K >= 1
    V = 8*N**K
    den = 16*q*V*N
    B = [[0]*N for _ in range(N)]
    for i in range(2*M):
        for j in range(2*M):
            B[i][j] = N*(-1)**((i % 2)+(j % 2))*A[i//2][j//2]
    base = [[16*q*(V-1+N*int(i==j)) for j in range(N)] for i in range(N)]
    P = [[base[i][j]+z*B[i][j] for j in range(N)] for i in range(N)]
    return P, den, B


def coeff_interpolated(values, k):
    """Coefficient [z^k] from exact evaluations at z=0,1,...,degree."""
    # Newton forward differences: f(z)=sum Delta^j f(0)*binom(z,j).
    level = list(map(F, values))
    poly = [F(1)]
    total = F(0)
    for j in range(len(values)):
        if k < len(poly):
            total += level[0]*poly[k]
        level = [b-a for a,b in zip(level,level[1:])]
        if j+1 == len(values):
            break
        nxt = [F(0)]*(len(poly)+1)
        for a, v in enumerate(poly):
            nxt[a] -= j*v/F(j+1)
            nxt[a+1] += v/F(j+1)
        poly = nxt
    return total


def check_case(d, q, padding, K, seed, ones=False, interpolate=True):
    rng = random.Random(seed)
    sizes = [1]+[q]*(d-1)+[1]
    X = [[[1 if ones else rng.choice([-1,0,1]) for _ in range(sizes[i+1])]
          for _ in range(sizes[i])] for i in range(d)]
    Z = chain_product(X)
    Y = X[:-1]+[[[-v for v in row] for row in X[-1]]]
    A, C = cycle(X), cycle(Y)
    M = len(A)
    N = 2*M+padding
    mu = F(1,8*N**K)
    lam = mu/(8*q)
    ap, cp = powers(A,d+2), powers(C,d)
    for j in range(d):
        assert diag(ap[j]) == diag(cp[j])
        if j % 2:
            assert diag(ap[j]) == [0]*M
    assert ap[d][0][0] == 2*Z
    assert trace(ap[d]) == 2*d*Z
    assert diag(cp[d]) == [-v for v in diag(ap[d])]
    assert max(sum(map(abs,row)) for row in A) <= 2*q
    P, den, B = kernel_numerator(A,q,N,K)
    Pm, denm, _ = kernel_numerator(C,q,N,K)
    assert den == denm
    for mat in (P,Pm):
        assert all(sum(row)==den for row in mat)
        assert all(mat[i][j]==mat[j][i] for i in range(N) for j in range(N))
        assert all(F(mat[i][i],den)==F(1,N)+mu*(1-F(1,N)) for i in range(N))
        assert all(F(3,4*N)<F(v,den)<F(5,4*N) for row in mat for v in row)
    # Integer matrix of the centered perturbation has a certifying row-norm bound.
    assert F(max(sum(map(abs,row)) for row in B),den) <= mu/4
    pp, pm = powers(P,d+2), powers(Pm,d)
    for j in range(d):
        assert diag(pp[j]) == diag(pm[j])
    assert F(pp[d][0][0]-pm[d][0][0],den**d) == 2*lam**d*Z
    assert F(trace(pp[d])-trace(pm[d]),N*den**d) == F(4*d,N)*lam**d*Z
    for j in range(1,d+3):
        # Verify the full spectral expansion on the first diagonal and trace.
        first = F(1,N)+(1-F(1,N))*mu**j
        avg = F(1,N)+(1-F(1,N))*mu**j
        for k in range(1,j+1):
            fac = comb(j,k)*mu**(j-k)*lam**k
            first += fac*F(ap[k][0][0],2)
            avg += fac*F(trace(ap[k]),N)
        assert F(pp[j][0][0],den**j)==first
        assert F(trace(pp[j]),N*den**j)==avg
    if interpolate:
        t=d+2
        rvals,svals=[],[]
        # Interpolation may use z outside the promise; the polynomial identity
        # itself holds globally and this does not claim stochasticity there.
        for z in range(t+1):
            Pz, Dz, _=kernel_numerator(A,q,N,K,z)
            Qz=powers(Pz,t)[t]
            rvals.append(F(Qz[0][0],Dz**t))
            svals.append(F(trace(Qz),N*Dz**t))
        assert coeff_interpolated(rvals,d)==comb(t,d)*mu**(t-d)*lam**d*Z
        assert coeff_interpolated(svals,d)==comb(t,d)*mu**(t-d)*lam**d*F(2*d,N)*Z
    print(f"PASS d={d}, q={q}, N={N}, mu=1/(8*N^{K}), Z={Z}, "
          f"interpolation={interpolate}")


def exhaustive_binary_triangle():
    # q=2 gives 8 variables. Exhaust every Boolean assignment to three blocks.
    n=0
    for vals in product((0,1),repeat=8):
        X=[[list(vals[:2])],[list(vals[2:4]),list(vals[4:6])],[[vals[6]],[vals[7]]]]
        A=cycle(X)
        z=chain_product(X)
        A3=powers(A,3)[3]
        assert A3[0][0]==2*z and trace(A3)==6*z
        n+=1
    print(f"PASS exhaustive Boolean triangle: {n} assignments")


if __name__=='__main__':
    exhaustive_binary_triangle()
    cases=[(3,2,0,1,1,True,True), (3,3,1,2,4,False,True),
           (5,2,1,1,11,True,True), (5,3,2,3,17,False,True),
           (7,2,3,2,19,False,True), (7,3,0,1,23,True,False),
           (5,2,0,6,42,False,True)]
    for c in cases:
        check_case(*c)
    print('All exact finite checks passed. No imported asymptotic theorem was tested.')
