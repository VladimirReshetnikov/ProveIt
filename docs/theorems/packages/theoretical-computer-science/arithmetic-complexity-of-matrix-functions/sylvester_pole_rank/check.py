#!/usr/bin/env python3
"""Exact-rational regression tests for the manuscript. Requires SymPy.

The implementation intentionally uses direct matrix inverses and schoolbook
polynomial arithmetic at small sizes. It checks identities, not operation counts.
"""
from itertools import permutations
from math import comb
from random import Random
import sympy as sp

Q = sp.Rational
T = sp.Symbol("t")
RNG = Random(20261203)


def path(n, delta=Q(1, 10)):
    return sp.eye(n) + sp.Matrix(n, n, lambda i, j: delta if abs(i-j)==1 else 0)


def coord(n):
    return sp.eye(n)[:, n-1]


def randmat(n, m):
    return sp.Matrix(n, m, lambda i, j: Q(RNG.randint(-5, 5), 7))


def random_correlation(n):
    A = sp.eye(n)
    for i in range(n):
        for j in range(i):
            A[i,j] = A[j,i] = Q(RNG.randint(-4,4), 20*n)
    return A


def gram(D, shifts, weights):
    c = D.rows
    W = sp.zeros(c)
    for b, w in zip(shifts, weights):
        r = (D+b*sp.eye(c)).inv()*coord(c)
        W += w/(1+b)**2 * r*r.T
    return W


def symmetric_direction(n, i, j, block):
    H = sp.zeros(n)
    p, q = block.shape
    H[i:i+p, j:j+q] = block
    H[j:j+q, i:i+p] = block.T
    return H


def mixed_identity(a, b, c, shifts, weights):
    n = a+b+c
    D = path(c)
    base = sp.diag(sp.eye(a), sp.eye(b), D)
    u = coord(n)
    P, Qm, Z = randmat(a,b), randmat(b,c), randmat(a,c)
    HP = symmetric_direction(n,0,a,P)
    HQ = symmetric_direction(n,a,a+b,Qm)
    HZ = symmetric_direction(n,0,a+b,Z)
    actual = sp.S.Zero
    for bj, wj in zip(shifts, weights):
        R = (base+bj*sp.eye(n)).inv()
        r = R*u
        for H1,H2,H3 in permutations((HP,HQ,HZ)):
            actual -= wj * (r.T*H1*R*H2*R*H3*r)[0]
    W = gram(D, shifts, weights)
    expected = -2*sp.trace(Z.T*P*Qm*W)
    assert actual == expected, (a,b,c,actual,expected)
    return W.rank()


def barycentric_weights(D, shifts, target_rank):
    c, m = D.rows, len(shifts)
    d = m-2*c+target_rank
    assert d >= 0
    out = []
    for j,b in enumerate(shifts):
        der = sp.prod(b-x for i,x in enumerate(shifts) if i != j)
        L = (D+b*sp.eye(c)).det()
        w = (1+b)**(d+2)*L**2/der
        assert w != 0
        out.append(w)
    return out


def moments(C,u,count):
    vecs, mu = [], []
    v = u
    for _ in range(count):
        vecs.append(v)
        mu.append((u.T*v)[0])
        v = C*v
    return vecs, mu


def cyclic(C,u):
    n = C.rows
    vecs, mu = moments(C,u,2*n)
    # Same leading-Hankel criterion as the proof; small instances use direct det.
    r = 0
    for d in range(1,n+1):
        H = sp.Matrix(d,d,lambda i,j: mu[i+j])
        if H.det() == 0:
            break
        r = d
    H = sp.Matrix(r,r,lambda i,j: mu[i+j])
    cs = -H.inv()*sp.Matrix(mu[r:2*r])
    p = sp.Poly(T**r+sum(cs[i]*T**i for i in range(r)),T,domain=sp.QQ)
    K = sp.Matrix.hstack(*vecs[:r])
    assert vecs[r]+K*cs == sp.zeros(n,1)
    return p,K,mu


def rational_function(p,mu):
    r = p.degree()
    den = sp.Poly((-1)**r*p.as_expr().subs(T,-T),T,domain=sp.QQ)
    expr = sum(den.nth(j)*(-1)**i*mu[i]*T**(j-i-1)
               for i in range(r) for j in range(i+1,r+1))
    num = sp.Poly(expr,T,domain=sp.QQ)
    assert num.degree() < r
    return num,den


def sylvester_scalar(A,B,u,v):
    pA,KA,muA = cyclic(A,u)
    pB,KB,muB = cyclic(B,v)
    num,den = rational_function(pA,muA)
    q = (num*sp.invert(den,pB)).rem(pB)
    val = sum(q.nth(i)*muB[i] for i in range(pB.degree()))
    return val,(pA,KA,pB,KB)


def full_cyclic_solution(pA,KA,pB,KB):
    r,s = pA.degree(),pB.degree()
    inv = sp.invert(sp.Poly(pA.as_expr().subs(T,-T),T,domain=sp.QQ),pB)
    Z = sp.zeros(r,s)
    for i in range(r):
        # row x^i of (p_A(x)-p_A(-y))/(x+y)
        row = sp.Poly(sum(pA.nth(k)*(-T)**(k-1-i) for k in range(i+1,r+1)),T,domain=sp.QQ)
        row = (-row*inv).rem(pB)
        for j in range(s):
            Z[i,j] = row.nth(j)
    return KA*Z*KB.T


def direct_sylvester(A,B,u,v):
    n,m = A.rows,B.rows
    op = sp.kronecker_product(sp.eye(m),A)+sp.kronecker_product(B.T,sp.eye(n))
    rhs = sp.kronecker_product(v,u)
    x = op.inv()*rhs
    return sp.Matrix(n,m,lambda i,j:x[j*n+i])


def approx(A,B,u,v,L):
    _,ma = moments(A-sp.eye(A.rows),u,L+1)
    _,mb = moments(B-sp.eye(B.rows),v,L+1)
    return sum(Q((-1)**k,2**(k+1))*sum(comb(k,i)*ma[i]*mb[k-i] for i in range(k+1))
               for k in range(L+1))


def main():
    print("Exact-rational checks | SymPy", sp.__version__)
    positive_count=0
    for a,b,c in [(1,1,1),(2,3,2),(3,2,3),(2,2,4),(2,3,5)]:
        for m in sorted(set([1,max(1,c-1),c,c+2])):
            shifts=[Q(9+j,7) for j in range(m)]
            weights=[Q(j+1,m*(m+1)//2) for j in range(m)]
            assert mixed_identity(a,b,c,shifts,weights) == min(c,m)
            positive_count += 1
    print(f"PASS: {positive_count} mixed-jet and positive pole-rank cases")

    signed_count=0
    signed_mixed_count=0
    for c in range(1,7):
        D=path(c)
        for m in range(1,2*c+3):
            shifts=[Q(11+j,9) for j in range(m)]
            if m<c:
                weights=[Q((-1)**j*(j+1),3) for j in range(m)]
                assert gram(D,shifts,weights).rank()==m
                signed_count+=1
            else:
                for rank in range(max(0,2*c-m),c+1):
                    weights=barycentric_weights(D,shifts,rank)
                    assert gram(D,shifts,weights).rank()==rank, (c,m,rank)
                    signed_count+=1
                    if c<=3 and m in (c,c+1,2*c):
                        assert mixed_identity(2,2,c,shifts,weights)==rank
                        signed_mixed_count+=1
    print(f"PASS: {signed_count} signed-residue rank cases, including zero-rank cancellations")
    print(f"PASS: {signed_mixed_count} signed mixed-jet cases")

    matrices=[(sp.eye(3),path(4)),(path(3),sp.eye(4)),(sp.eye(2),sp.eye(2)),
              (sp.diag(sp.eye(2),path(2)),sp.diag(path(2),sp.eye(2))),
              (path(4),path(3,Q(1,15)))]
    matrices += [(random_correlation(n),random_correlation(m)) for n,m in [(2,3),(3,3),(4,2),(4,4),(5,3)]]
    approximation_count=0
    for A,B in matrices:
        u,v=coord(A.rows),coord(B.rows)
        val,data=sylvester_scalar(A,B,u,v)
        direct=direct_sylvester(A,B,u,v)
        assert val==(u.T*direct*v)[0]
        pA,KA,pB,KB=data
        full=full_cyclic_solution(pA,KA,pB,KB)
        assert full==direct
        assert A*full+full*B==u*v.T
        num,den=rational_function(pA,cyclic(A,u)[2])
        for t in [Q(1,2),Q(7,5),Q(8,3)]:
            assert num.eval(t)/den.eval(t)==(u.T*(A+t*sp.eye(A.rows)).inv()*u)[0]
        # Every test matrix is at distance <= 1/2 from I (row-sum bound).
        eta=Q(1,2)
        for C in (A,B):
            assert max(sum(abs((C-sp.eye(C.rows))[i,j]) for j in range(C.rows)) for i in range(C.rows)) <= eta
        for L in [0,1,3,8]:
            assert abs(val-approx(A,B,u,v,L))<=eta**(L+1)/(2*(1-eta))
            approximation_count+=1
    print(f"PASS: {len(matrices)} scalar and dense Sylvester solves, including noncyclic cases")
    print(f"PASS: {3*len(matrices)} scalar rational-function evaluations")
    print(f"PASS: {approximation_count} rigorous geometric-series error checks")
    assert 1+Q(3,4)+1/(4*Q(3,4)) == Q(25,12)
    print("PASS: sample exponent arithmetic")
    print("All exact checks passed. Finite tests do not establish the general complexity theorem.")

if __name__=='__main__':
    main()
