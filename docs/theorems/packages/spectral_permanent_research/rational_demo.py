#!/usr/bin/env python3
"""Demonstrate the single rational oracle call with exact arithmetic for n=1,2.
The simulated oracle is deliberately exponential (Ryser); no claim of a fast
permanent implementation is made. Filter approximation uses numerical rounding
at excess precision; orthogonality and final integer recovery are checked exactly.
"""
from fractions import Fraction
from itertools import product
from math import factorial, isqrt
import mpmath as mp
import sympy as sp


def rational_orthogonal_near(H, bits):
    d=H.rows; I=mp.eye(d)
    for signs in product((1,-1),repeat=d):
        D=mp.diag(signs)
        if abs(mp.det(I+D*H))>mp.mpf('0.0001'):
            break
    else: raise RuntimeError('No suitable sign matrix')
    A=D*H
    K=(A-I)*(A+I)**-1
    scale=1<<bits
    Kq=sp.zeros(d)
    for i in range(d):
        for j in range(i+1,d):
            Kq[i,j]=sp.Rational(int(mp.nint(K[i,j]*scale)),scale)
            Kq[j,i]=-Kq[i,j]
    Iq=sp.eye(d)
    Q=sp.diag(*signs)*(Iq+Kq)*(Iq-Kq).inv()
    assert Q.T*Q==Iq
    return Q


def permanent(A):
    n=A.rows
    B=[[Fraction(int(A[i,j].p),int(A[i,j].q)) for j in range(n)] for i in range(n)]
    acc=Fraction(0)
    for mask in range(1,1<<n):
        cols=[j for j in range(n) if mask>>j&1]
        term=Fraction(1)
        for i in range(n): term*=sum(B[i][j] for j in cols)
        acc+=(-1)**(n-len(cols))*term
    return acc


def demo(data):
    X=sp.Matrix(data); n=X.rows; m=4*n; N=8*n
    t=sp.Rational(1,1<<(10*(n+1)**2))
    c2=sp.Rational(7560**2,1267**2*362)
    kappa=c2**n*(2*t)**(2*n)
    delta=kappa/(16*factorial(N)*N)
    bits=int(delta.q).bit_length()+20
    mp.mp.dps=int(bits*0.31)+80
    R=mp.matrix([[1/mp.sqrt(2),-1/mp.sqrt(2),0],[1/mp.sqrt(2),1/mp.sqrt(2),0],[0,0,1]])
    W=mp.matrix([[1/mp.sqrt(14),33/mp.sqrt(1267),-5/mp.sqrt(362)],
                 [2/mp.sqrt(14),3/mp.sqrt(1267),16/mp.sqrt(362)],
                 [3/mp.sqrt(14),-13/mp.sqrt(1267),-9/mp.sqrt(362)]])
    Rq=rational_orthogonal_near(R,bits); Wq=rational_orthogonal_near(W,bits)
    K=sp.BlockMatrix([[sp.zeros(n),X],[-X.T,sp.zeros(n)]]).as_explicit()
    J=sp.BlockMatrix([[sp.zeros(n),sp.eye(n)],[sp.eye(n),sp.zeros(n)]]).as_explicit()
    I=sp.eye(2*n)
    U=(I+t*K)*(I-t*K).inv()*J
    re=sp.eye(m);we=sp.eye(m)
    for k in range(n):
        ids=[n+k,2*n+2*k,2*n+2*k+1]
        for i in range(3):
            for j in range(3): re[ids[i],ids[j]]=Rq[i,j];we[ids[i],ids[j]]=Wq[i,j]
    Q=we*sp.diag(U,sp.eye(2*n))*re
    S=sp.BlockMatrix([[sp.zeros(m),Q],[Q.T,sp.zeros(m)]]).as_explicit()
    assert S.T==S and S*S==sp.eye(N) and S.trace()==0
    # Simulate one exact oracle call, using the proved block identity for speed.
    # For n=1 also compute the full permanent directly to cross-check the identity.
    val=permanent(Q)**2
    if n==1: assert permanent(S)==val
    ratio=val/Fraction(int(kappa.p),int(kappa.q))
    k=round(ratio); result=isqrt(k)
    assert result*result==k and result==permanent(X)
    assert abs(ratio-k)<Fraction(3,16)
    maxbits=max(max(abs(int(v.p)).bit_length(),int(v.q).bit_length()) for v in S)
    print(f'n={n}, order={N}, recovered={result}, max entry bits={maxbits}, exact orthogonality verified')

if __name__=='__main__':
    for data in ([[0]],[[1]],[[1,1],[1,1]],[[1,0],[1,1]]): demo(data)
    print('All rational reduction tests passed.')
