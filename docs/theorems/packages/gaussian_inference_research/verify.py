#!/usr/bin/env python3
"""Exact rational checks of the two reductions, plus optional numerical Hessian checks.
No network or external input is needed. The finite tests supplement, not replace,
the proofs in paper.tex. Run: python3 verify.py > checks.json
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod, factorial
import random, json


def permanent(A):
    n = len(A)
    return sum((prod(A[i][j] for i, j in enumerate(p)) for p in permutations(range(n))), Q(0))


def parity_expansion(A):
    """Expand over all maps, discard odd Gaussian moments, sum surviving terms.
    In a surviving term each variable occurs twice, so the squared norm is 1/8.
    """
    n = len(A)
    out = Q(0)
    for p in product(range(n), repeat=n):
        multiplicities = [1 + p.count(j) for j in range(n)]
        if any(r % 2 for r in multiplicities):
            continue
        assert all(r == 2 for r in multiplicities)
        out += prod(A[i][j] for i, j in enumerate(p)) * Q(1, 8*n)**n
    return out


def double_fact(k):
    return prod(range(1, 2*k, 2))


def gate(k):
    r = [Q(1, (j+1)**2) for j in range(k+1)]
    q = [(j+1)**2-1 for j in range(k+1)]
    w = [1 / prod(rj-ri for i, ri in enumerate(r) if i != j) for j, rj in enumerate(r)]
    c = [(j+1)*wj for j, wj in enumerate(w)]
    C = 2*(k+1)**2*sum(map(abs, c))
    return r, q, c, C


def gate_even_moment(k, ell):
    r, q, c, C = gate(k)
    return double_fact(ell) * sum(cj * rj**ell / (j+1) for j, (rj,cj) in enumerate(zip(r,c))) / C


def parameters(n, k, beta):
    delta = beta / (256*(2*n)**2)
    b = 1+beta/2
    lam = delta * Q(1, 8*n)**n
    _, _, c, C = gate(k)
    R0 = 1 + delta*sum(c)/C
    return b, delta, lam, C, R0


def check_decoding(A, k, beta):
    n = len(A)
    P = permanent(A)
    b, delta, lam, C, R0 = parameters(n,k,beta)
    Z = 1 + delta*parity_expansion(A)
    M = 1 + delta/(C*Z)
    norm = Z/R0
    Mhat = 1 + delta*parity_expansion(A)/C
    assert (R0*norm-1)/lam == P
    assert ((delta/C)/(M-1)-1)/lam == P
    assert C*(Mhat-1)/lam == P
    assert 1-delta <= Z <= 1+delta
    e1 = lam/(4*R0)
    e2 = (delta/C)*lam/16
    e3 = lam/(4*C)
    for sign in [-1,1]:
        estimate1 = (R0*(norm+sign*e1)-1)/lam
        estimate2 = ((delta/C)/(M+sign*e2-1)-1)/lam
        estimate3 = C*(Mhat+sign*e3-1)/lam
        assert abs(estimate1-P) <= Q(1,4)
        assert abs(estimate2-P) <= Q(1,4)
        assert abs(estimate3-P) <= Q(1,4)
        if P.denominator == 1:
            assert round(estimate1) == round(estimate2) == round(estimate3) == P
    # Exact scalar estimates used in curvature proof.
    assert 18*delta*(2*n)**2+36*delta**2*(2*n)**2 < beta/4
    assert 22*delta*(2*n)**2+36*delta**2*(2*n)**2 < beta/4
    assert b*(1-beta/4) >= 1 and b*(1+beta/4) <= 1+beta
    assert 3*delta/(1-delta) <= 4*delta


def exact_checks():
    rng = random.Random(20261201)
    mats=0; moments=0; reductions=0
    for n in (1,2,3):
        for entries in product((0,1),repeat=n*n):
            A = [entries[i*n:(i+1)*n] for i in range(n)]
            assert parity_expansion(A) == permanent(A)*Q(1,8*n)**n
            mats+=1
    for n in range(1,6):
        for _ in range(12):
            A = [[Q(rng.randint(-4,4),4) for j in range(n)] for i in range(n)]
            assert parity_expansion(A) == permanent(A)*Q(1,8*n)**n
            mats+=1
            for k in (1,2,4):
                for beta in (Q(1),Q(1,10),Q(1,2**n)):
                    check_decoding(A,k,beta); reductions+=1
    for k in range(1,21):
        r,q,c,C = gate(k)
        assert sum(map(abs,c))/C <= 1
        assert sum(abs(cj)*2*qj for cj,qj in zip(c,q))/C <= 1
        for ell in range(k+1):
            got=gate_even_moment(k,ell)
            assert got == (0 if ell<k else Q(double_fact(k))/C)
            moments+=1
    assert gate(1)[2]==[Q(4,3),Q(-8,3)] and gate(1)[3]==32
    return dict(parity_matrix_checks=mats,exact_moment_filter_checks=moments,exact_decoding_and_precision_checks=reductions,status='passed')


def numeric_checks():
    """Analytic differentiation and numerical eigenspectra, not a proof of uniformity."""
    try:
        import numpy as np
    except ImportError:
        return {'status':'skipped (NumPy not installed)'}
    rng=np.random.default_rng(1234567)
    count=0; worst_violation=0.; max_curvature_perturbation=0.
    for n in [1,2,3,5,10]:
        for k in [1,2,5,10]:
            _,q,c,C=gate(k); q=np.array(q,float); c=np.array([float(z/C) for z in c])
            for beta in [Q(1),Q(1,1000)]:
                b,delta,_,_,_=parameters(n,k,beta); b=float(b); delta=float(delta); beta=float(beta)
                for x in [np.zeros(n+1), *[rng.normal(size=n+1)*s for s in (.01,.2,1,2,20) for _ in range(4)]]:
                    A=rng.uniform(-1,1,size=(n,n)); z=x[:n]; y=x[n]
                    exp=np.exp(-.75*z*z); phi=z*exp; dp=(1-1.5*z*z)*exp; ddp=(-4.5*z+2.25*z**3)*exp
                    h0=np.sum(c*np.exp(-q*y*y/2)); h1=np.sum(c*(-q*y)*np.exp(-q*y*y/2)); h2=np.sum(c*(q*q*y*y-q)*np.exp(-q*y*y/2))
                    # Product derivative recursion, valid even if factors vanish.
                    H=1.; dH=np.zeros(n); ddH=np.zeros((n,n))
                    for w in np.vstack([A/n,np.eye(n)]):
                        f=w@phi; g=w*dp; hf=np.diag(w*ddp)
                        ddH=ddH*f+np.outer(dH,g)+np.outer(g,dH)+H*hf
                        dH=dH*f+H*g; H*=f
                    for mode in ('additive','multiplicative'):
                        if mode=='additive':
                            R=1+delta*(H+h0); grad=delta*np.r_[dH,h1]
                            hess=np.zeros((n+1,n+1)); hess[:n,:n]=delta*ddH; hess[n,n]=delta*h2
                        else:
                            R=1+delta*H*h0; grad=delta*np.r_[h0*dH,H*h1]
                            hess=np.zeros((n+1,n+1)); hess[:n,:n]=delta*h0*ddH; hess[:n,n]=hess[n,:n]=delta*h1*dH; hess[n,n]=delta*H*h2
                        logh=hess/R-np.outer(grad,grad)/R**2
                        eig=np.linalg.eigvalsh(b*(np.eye(n+1)-logh))
                        violation=max(1-eig[0],eig[-1]-(1+beta),0.)
                        worst_violation=max(worst_violation,violation)
                        max_curvature_perturbation=max(max_curvature_perturbation,float(np.max(np.abs(np.linalg.eigvalsh(logh))))/beta)
                        assert R>0 and violation<1e-12
                        count+=1
    return dict(status='passed',pointwise_hessian_cases=count,worst_spectral_violation=worst_violation,max_log_hessian_norm_over_beta=max_curvature_perturbation)

if __name__=='__main__':
    print(json.dumps({'exact':exact_checks(),'numerical':numeric_checks(),'scope':'Finite consistency checks, not formal proof or upstream theorem verification.'},indent=2))
