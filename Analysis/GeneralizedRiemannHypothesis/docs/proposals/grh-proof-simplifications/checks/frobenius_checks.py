#!/usr/bin/env python3
"""Exact finite checks. Requires Python 3.9+ and SymPy. No Lean dependency."""
from fractions import Fraction as F
from itertools import product
from math import floor
from sympy import Matrix, symbols, Poly, eye

def u(s,d,b,i,N,P,ell,rho):
    return F(rho[b]*P**(d+(s-d-i)%N), P**(N+ell))

def weight(j,b,c,i,N,P,ell,rho,correct=True):
    q=P**N
    if j==i:
        return (F(rho[b])-(F(rho[c],q) if correct else 0))/P**ell
    return F(P**((j-i)%N)*(rho[b]-rho[c]), q*P**ell)

def check_edges():
    count=0
    for N,P in product((2,4,6),(2,3,5,23)):
        for ell in range(N+1):
            for s,i,d in product(range(N),range(N),range(ell+1)):
                for b,c in product(range(3),repeat=2):
                    rho=(-1,1,0)
                    assert P**d*weight((s-d)%N,b,c,i,N,P,ell,rho)==u(s,d+1,b,i,N,P,ell,rho)-u(s,d,c,i,N,P,ell,rho)
                    count+=1
    return count

def symbolic():
    # N=2, ell=1, k=2, n=1 over O=Z[sqrt(2)], w=sqrt(2).
    # This small example tests the general support bound before imposing the size inequality.
    N=P=k=2; ell=1; rho=(-1,1)
    variables=symbols('x:8')
    X=[Matrix(2,2,variables[4*j:4*j+4]) for j in range(N)]
    h=Matrix([[1,1],[0,1]])
    def factor(s,d):
        A=h.inv()*X[(s-d)%N]*h
        return h*A.applyfunc(lambda z:z**(P**d))*h.inv()
    def m(s,b):
        deep=(s%2==0 and b>=1) or (s%2==1 and b<1)
        return ell+int(deep)
    def entry(s,b,c):
        A=eye(2)
        for d in range(m(s,b)):
            A=factor(s,d)*A
        return (A if s%2==0 else A.adjugate().T)[b,c]
    count=0
    for beta,gamma in product(product(range(k),repeat=N),repeat=2):
        poly=Poly(entry(0,beta[0],gamma[0])*entry(1,beta[1],gamma[1]),*variables)
        for i in range(N):
            E=sum((-1)**s*(u(s,m(s,beta[s]),beta[s],i,N,P,ell,rho)-u(s,0,gamma[s],i,N,P,ell,rho)) for s in range(N))
            for nu,z in poly.terms():
                v=0
                while z%2==0:
                    v+=1
                    z//=2
                w=sum(a*weight(j,b,c,i,N,P,ell,rho) for a,(j,b,c) in zip(nu,product(range(N),range(k),range(k))))
                assert abs(w-E)<=2*(1+F(1,P**N))*v
                count+=1
    return count

def check_budgets():
    count=0
    for N,P in product((2,4,6),(2,3,5,23)):
        for ell,k,n,c in product(range(N+1),range(2,7),range(1,6),range(1,15)):
            M=N*n*k*(ell+1)
            if N*n*k*(ell+2)>P**ell:
                continue
            q=P**N
            bound=F(1)+F(N*n,P**ell)+F(M,q)+2*(1+F(1,q))*floor((c-1)/2)
            assert bound<=3*k*c
            count+=1
    return count

if __name__=='__main__':
    print('Exact edge identities:',check_edges())
    print('Nonzero conjugated matrix coefficient tests:',symbolic())
    print('Admissible numerical budgets:',check_budgets())
