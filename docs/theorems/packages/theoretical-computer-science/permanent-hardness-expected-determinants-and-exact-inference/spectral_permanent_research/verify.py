#!/usr/bin/env python3
"""Exact local identities and small high-precision end-to-end tests.
Requires sympy and mpmath. These are sanity checks, not the asymptotic proof.
"""
from itertools import permutations
from math import factorial
import sympy as sp
import mpmath as mp


def exact_gadget():
    u = sp.Matrix([1, 2, 3]) / sp.sqrt(14)
    v = sp.Matrix([33, 3, -13]) / sp.sqrt(1267)
    w = sp.Matrix([-5, 16, -9]) / sp.sqrt(362)
    W = sp.Matrix.hstack(u, v, w)
    assert sp.simplify(W.T * W) == sp.eye(3)
    x = sp.symbols('x0:3')
    L = [sum(W[i,j]*x[i] for i in range(3)) for j in range(3)]
    def squarefree(expr):
        return sp.simplify(sp.Poly(expr, *x).coeff_monomial(x[0]*x[1]*x[2]))
    c = -sp.Rational(7560,1267)/sp.sqrt(362)
    assert squarefree(L[0]**2*L[2]) == 0
    assert sp.simplify(squarefree(L[1]**2*L[2])-2*c) == 0
    s,a,b=sp.symbols('s a b')
    assert sp.expand(((s+a)/sp.sqrt(2))*((-s+a)/sp.sqrt(2))*b) == (a*a*b-s*s*b)/2
    print('Exact gadget: orthogonality, cancellation, nonzero constant verified.')
    print('c =', c)
    # Exact symbolic one-signal-pair test, using general, not necessarily orthogonal, U.
    x0,x1,x2,x3=sp.symbols('u00 u01 u10 u11')
    U=sp.Matrix([[x0,x1],[x2,x3]])
    D=sp.diag(U,sp.eye(2))
    R=sp.diag(1,sp.Matrix([[1,-1,0],[1,1,0],[0,0,sp.sqrt(2)]])/sp.sqrt(2))
    O=sp.diag(1,W)*D*R
    val=sum(sp.prod(O[i,p[i]] for i in range(4)) for p in permutations(range(4)))
    assert sp.simplify(val-c*x0)==0
    print('Exact symbolic 4-by-4 filter identity for arbitrary 2-by-2 U verified.')


def per(A):
    # Ryser formula, O(n^2 2^n) arithmetic. Used only on small matrices.
    n=A.rows
    acc=mp.mpf('0')
    for mask in range(1,1<<n):
        cols=[j for j in range(n) if mask>>j&1]
        term=mp.fprod(mp.fsum(A[i,j] for j in cols) for i in range(n))
        acc += (-1)**(n-len(cols))*term
    return acc


def block_diag(*matrices):
    ans=mp.zeros(sum(A.rows for A in matrices),sum(A.cols for A in matrices))
    r=c=0
    for A in matrices:
        for i in range(A.rows):
            for j in range(A.cols): ans[r+i,c+j]=A[i,j]
        r+=A.rows;c+=A.cols
    return ans


def get_filter(n,U):
    d=4*n
    R=W= None
    R=mp.eye(d); W=mp.eye(d)
    W0=mp.matrix([[1/mp.sqrt(14),33/mp.sqrt(1267),-5/mp.sqrt(362)],
                  [2/mp.sqrt(14),3/mp.sqrt(1267),16/mp.sqrt(362)],
                  [3/mp.sqrt(14),-13/mp.sqrt(1267),-9/mp.sqrt(362)]])
    R0=mp.matrix([[1/mp.sqrt(2),-1/mp.sqrt(2),0],
                  [1/mp.sqrt(2),1/mp.sqrt(2),0],[0,0,1]])
    for k in range(n):
        ids=[n+k,2*n+2*k,2*n+2*k+1]
        for i in range(3):
            for j in range(3):
                R[ids[i],ids[j]]=R0[i,j]; W[ids[i],ids[j]]=W0[i,j]
    return W*block_diag(U,mp.eye(2*n))*R


def cayley(X,t):
    n=X.rows
    K=mp.zeros(2*n); J=mp.zeros(2*n)
    for i in range(n):
        J[i,n+i]=J[n+i,i]=1
        for j in range(n): K[i,n+j]=X[i,j]; K[n+j,i]=-X[i,j]
    I=mp.eye(2*n)
    return (I+t*K)*(I-t*K)**-1*J


def end_to_end():
    mp.mp.dps=90
    c=-mp.mpf(7560)/(1267*mp.sqrt(362))
    for data in [[[2]],[[1,2],[3,5]],[[0,1],[1,0]]]:
        X=mp.matrix(data);n=X.rows
        t=mp.mpf('0.03125')
        U=cayley(X,t); O=get_filter(n,U)
        err=max(abs(z) for z in O.T*O-mp.eye(4*n))
        assert err<mp.mpf('1e-80')
        left=per(O);right=c**n*per(U[:n,:n])
        assert abs(left-right)<mp.mpf('1e-78')
        S=mp.zeros(8*n)
        S[:4*n,4*n:]=O;S[4*n:,:4*n]=O.T
        assert max(abs(z) for z in S*S-mp.eye(8*n))<mp.mpf('1e-80')
        if n==1:
            assert abs(per(S)-left**2)<mp.mpf('1e-78')
        # High-precision check of leading coefficient after tiny-t substitution.
        t=mp.mpf('1e-8'); O=get_filter(n,cayley(X,t))
        recovered=per(O)/(c**n*(2*t)**n)
        assert abs(recovered-per(X))<mp.mpf('1e-11')
        print(f'n={n}, permanent(X)={mp.nstr(per(X),10)}, filter error={mp.nstr(abs(left-right),4)}, leading-coefficient error={mp.nstr(abs(recovered-per(X)),4)}')
    # Spectral interpolation at m+1 rational points, using direct permanent for m=4.
    n=1; m=4; O=get_filter(n,cayley(mp.matrix([[2]]),mp.mpf('0.125')))
    S=mp.zeros(2*m);S[:m,m:]=O;S[m:,:m]=O.T
    z=[mp.mpf(i+1)/(m+2) for i in range(m+1)]
    reconstructed=mp.mpf('0')
    for i in range(m+1):
        weight=1/mp.fprod(z[i]**2-z[j]**2 for j in range(m+1) if j!=i)
        reconstructed+=weight*per(mp.eye(2*m)+z[i]*S)
    assert abs(reconstructed-per(O)**2)<mp.mpf('1e-77')
    print('Positive-definite spectral interpolation identity checked at m=4.')

if __name__=='__main__':
    exact_gadget()
    end_to_end()
    print('All checks passed.')
