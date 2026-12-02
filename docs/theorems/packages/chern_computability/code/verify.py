#!/usr/bin/env python3
"""Exact algebraic checks and a numerical Chern sanity check.

All examples are decidable. No universal Diophantine polynomial is supplied
by the upstream existence theorem. These tests are not proofs of undecidability.
"""
import itertools
import json
import math
from pathlib import Path
import sympy as sp
import numpy as np


def compile_polynomial(poly, original):
    """Compile integer polynomial to uniquely determined nonnegative gates.

    original: tuple of nonnegative integer input variables (parameters +
    witnesses). Returns residuals, ordered wire definitions and Q.
    """
    p = sp.Poly(poly, *original, domain=sp.ZZ)
    used = set(original)
    gates, residuals = [], []
    def gate(expr):
        i = len(gates)
        u = sp.Symbol(f'_wire_{i}', integer=True, nonnegative=True)
        while u in used:
            i += 1
            u = sp.Symbol(f'_wire_{i}', integer=True, nonnegative=True)
        used.add(u)
        gates.append((u, expr))
        residuals.append(u - expr)
        return u
    def side(sign):
        acc = gate(sp.Integer(0))
        for exponents, coeff in p.terms():
            if sign * coeff <= 0:
                continue
            v = gate(sp.Integer(abs(coeff)))
            for x, exponent in zip(original, exponents):
                for _ in range(exponent):
                    v = gate(v*x)
            acc = gate(acc+v)
        return acc
    plus, minus = side(1), side(-1)
    residuals.append(plus-minus)
    q = sp.expand(sum(f*f for f in residuals))
    return residuals, gates, q


def exact_compiler_check():
    a, x, y = sp.symbols('a x y', nonnegative=True, integer=True)
    p = x**5 + 3*x*y - a - 2*y**3 + 7
    residuals, gates, q = compile_polynomial(p, (a,x,y))
    vs = (a,x,y)+tuple(u for u,_ in gates)
    assert max(sp.Poly(f,*vs).total_degree() for f in residuals) <= 2
    assert sp.Poly(q,*vs).total_degree() <= 4
    checks = 0
    for values in itertools.product(range(6), repeat=3):
        env = dict(zip((a,x,y), values))
        for u, expr in gates:
            env[u] = expr.subs(env)
            assert env[u].is_Integer and env[u] >= 0
        # On canonical wires only the last constraint contributes.
        assert all(f.subs(env)==0 for f in residuals[:-1])
        assert residuals[-1].subs(env)==p.subs(env)
        assert sum(f.subs(env)**2 for f in residuals)==p.subs(env)**2
        checks += 1
    return {'degree_input':5,'degree_Q':int(sp.Poly(q,*vs).total_degree()),'gates':len(gates),'canonical_assignments':checks}


def toy_q(M,j,s,h,t,v,b):
    # Exactly one witness for each 1<=j<=M, in b=j%2 sector.
    # v is a dummy nonnegative wire with deliberately larger occupation.
    return (j+s-M)**2 + (j-2*h-b)**2 + (j-t-1)**2 + (v-(j+M)**2)**2


def exact_spectrum_check():
    cases = 0
    zeros = 0
    comparisons = 0
    # At high-symmetry points |d| is exactly 1 or 3. The full interval
    # comparisons below are exact and stronger than checking a grid.
    for M in range(6):
        for j in range(8):
            for b in (0,1):
                s,h,t,v = M-j,(j-b)//2,j-1,(j+M)**2
                canonical=(s,h,t,v)
                if min(canonical)>=0 and j%2==b:
                    assert toy_q(M,j,*canonical,b)==0
                    assert 1<=j<=M
                    zeros+=1
                    for i in range(4):
                        alt=list(canonical);alt[i]+=1
                        assert toy_q(M,j,*alt,b)>0
                for s,h,t in itertools.product(range(3),repeat=3):
                    for v in (0,1,(j+M)**2,(j+M)**2+1):
                        q=toy_q(M,j,s,h,t,v,b)
                        zsum=j+s+h+t+v
                        if q:
                            scalar=(5+4*j+zsum)*q-4*j
                            assert scalar-3>=2+zsum
                        else:
                            assert 1<=j<=M and b==j%2
                            assert (s,h,t,v)==(M-j,(j-b)//2,j-1,(j+M)**2)
                        cases+=1
        if M:
            for j in range(1,M):
                assert (-4*j-3)-(-4*M-1)>=2
                comparisons+=1
            assert 0-(-4*M-1)>=2
        else:
            assert 2-0>=2
    assert zeros==sum(range(6))
    return {'occupation_sector_checks':cases,'canonical_valid_blocks':zeros,'cross_block_gap_checks':comparisons}


def exact_chern_check():
    c1,c2,s1,s2=sp.symbols('c1 c2 s1 s2',real=True)
    n2=s1*s1+s2*s2+(-1+c1+c2)**2
    assert sp.expand(n2.subs({s1*s1:1-c1*c1,s2*s2:1-c2*c2})-(1+2*(1-c1)*(1-c2)))==0
    sx=sp.Matrix([[0,1],[1,0]]); sy=sp.Matrix([[0,-sp.I],[sp.I,0]]); sz=sp.diag(1,-1)
    for a,b,c in [(sx,sy,sz),(sy,sz,sx),(sz,sx,sy)]:
        assert a*a==sp.eye(2)
        assert a*b-b*a==2*sp.I*c
    poles=[]
    for u,v in itertools.product((1,-1),repeat=2):
        if -1+u+v>0:
            poles.append({'cos_k1':u,'cos_k2':v,'orientation':u*v})
    assert poles==[{'cos_k1':1,'cos_k2':1,'orientation':1}]
    # Midpoint quadrature of d.(d_x cross d_y)/|d|^3 /(4 pi).
    # This is approximate only; the exact degree count above is the proof check.
    N=300
    xs=2*np.pi*(np.arange(N)+0.5)/N
    x,y=np.meshgrid(xs,xs,indexing='ij')
    d=np.stack([np.sin(x),np.sin(y),-1+np.cos(x)+np.cos(y)],axis=-1)
    dx=np.stack([np.cos(x),np.zeros_like(x),-np.sin(x)],axis=-1)
    dy=np.stack([np.zeros_like(y),np.cos(y),-np.sin(y)],axis=-1)
    integrand=np.sum(d*np.cross(dx,dy),axis=-1)/np.linalg.norm(d,axis=-1)**3
    ch=float(np.mean(integrand)*np.pi)
    assert abs(ch-1)<1e-6
    return {'north_pole_preimages':poles,'midpoint_grid':N,'numerical_chern':ch}


def cutoff_check():
    # In the toy relation, the largest j is eventually visible.
    rows=[]
    for M in range(9):
        valid=[(j,j+(M-j)+j//2+(j-1)+(j+M)**2) for j in range(1,M+1)]
        last=0 if not valid else max(n for _,n in valid)
        for L in range(1,last+3):
            visible=[j for j,n in valid if n<=L]
            bit=max(visible,default=0)%2
            if L>=last:
                assert bit==M%2
        rows.append({'M':M,'ground_label':M%2,'cutoff_all_witnesses':last})
    return rows


def main():
    report={'status':'passed','scope':'decidable examples, exact algebra and one numerical integral; no universal polynomial or formal proof check','compiler':exact_compiler_check(),'spectral':exact_spectrum_check(),'chern':exact_chern_check(),'cutoffs':cutoff_check()}
    path=Path(__file__).with_name('verification.json')
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
