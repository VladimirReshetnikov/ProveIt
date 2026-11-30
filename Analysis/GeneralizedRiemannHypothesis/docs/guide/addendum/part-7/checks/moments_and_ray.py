"""Exact finite checks for the moment argument, the local signs and the degree index."""
from fractions import Fraction as F
from itertools import permutations
from math import gcd

def tr(A):
    return sum(A[i][i] for i in range(len(A)))

def transpose(A):
    return list(zip(*A))

def mul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]

def hs2(A):
    return sum(x*x for row in A for x in row)

def mean(items):
    return [[sum(cell, F(0))/len(items) for cell in zip(*rows)] for rows in zip(*items)]

def perm_matrix(perm):
    return [[int(i == j) for j in perm] for i in range(len(perm))]

def test_moments():
    # A nonisometric P and a rational, nondiagonal source projection.
    P = [[1, 2], [2, 0], [1, -1]]
    Q = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
    E = [[F(int(i == j))-F(1, 3) for j in range(3)] for i in range(3)]
    group = [perm_matrix(p) for p in permutations(range(3))]
    mats, restricted, overlaps = [], [], []
    for g in group:
        X = mul(g, P)
        mats.append(mul(X, transpose(X)))
        Y = mul(mul(E, X), Q)
        restricted.append(mul(Y, transpose(Y)))
        overlaps.append(hs2(mul(transpose(P), X)))
    B, A = mean(mats), mean(restricted)
    assert hs2(B) == sum(overlaps, F(0))/len(group)
    assert hs2(A) <= hs2(B)
    assert tr(A) == hs2(mul(mul(E, P), Q))
    dim, src = 2, 2
    V = [[F(dim, src)*A[i][j]-E[i][j] for j in range(3)] for i in range(3)]
    nu = hs2(V)/dim
    # Projection onto the line (1,-1,0).
    z = [1,-1,0]
    D = [[F(x*y, 2) for y in z] for x in z]
    sub_energy = [tr(mul(D, Xi)) for Xi in restricted]
    u = F(1, 2)
    assert max(sub_energy) >= tr(mul(D, A))
    assert (tr(mul(D,A))/src-u)**2 <= nu*u
    assert F(5,1000)+F(1,1000**4) < F(1,100)
    assert F(100,99)*F(6,5) == F(40,33)
    coeff = F(212,33)*F(2001,2000)
    assert coeff < F(13,2)
    print(f"Frame test: tr(B^2)={hs2(B)}, restricted tr(A^2)={hs2(A)}, mean missing-line energy={tr(mul(D,A))}.")
    print(f"Determinant coefficient before final rounding: {coeff} < 13/2.")

def test_ray():
    for p, expected in [(79,-1), (41,1)]:
        symbols = tuple(pow(d % p,(p-1)//2,p) for d in (2,-11,-263))
        assert symbols == (1,p-1,p-1)
        f,h,ell = 2,3,5
        assert pow(p,f*h,ell) == 1
        sign = pow(p,h*(f//2),ell)
        assert (sign-expected) % ell == 0
        print(f"p={p}, Legendre signs=(+,-,-), residue degree=2, four fixed primes, sign={expected:+}.")
    for ell in (5,7,11,13):
        for h in range(3,ell,2):
            for p in range(2,4*ell):
                for f in (2,4,6,8):
                    if gcd(p,ell)==1 and pow(p,f*h,ell)==1:
                        assert pow(p,(f//2)*h,ell) in (1,ell-1)

def test_invariants():
    # The involution interchanges the standard two coordinate vectors.
    # The fixed and complementary saturated lines span an index-two lattice.
    D,s,group_order,index = 2,1,2,2
    assert index <= group_order**min(s,D-s)
    assert (1*1-1*(-1)) == index
    print("Swap involution: orthogonal fixed and anti-fixed integral lines have index two.")

if __name__=='__main__':
    test_moments()
    test_ray()
    test_invariants()
