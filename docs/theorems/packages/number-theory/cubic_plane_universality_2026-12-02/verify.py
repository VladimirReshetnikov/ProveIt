#!/usr/bin/env python3
"""Finite exact checks. No claim to certify the full theorem by computation."""
import random
import sympy as sp
from construct import (cubic_family,check_incidence_identity,is_smooth,
                       quadratic_presentation,pad,local_gadget)


def main():
    print('SymPy',sp.__version__)
    a,b=sp.symbols('a b')
    for q in [(a*b,), (a*a-2*b*b,)]:
        s,t,coords,base,_=cubic_family((a,b),q)
        F=base+t[0]*(a*a+b*b+t[0]*t[0])
        assert check_incidence_identity(F,s,t,(a,b),q)
        assert is_smooth(F,coords), F
        print('Smooth cubic over Q, all four geometric charts:',F)
    print('Both exact incidence ideals checked.')

    # A fully padded, geometrically smooth six-variable cubic.
    z=sp.symbols('z0:1')
    v,Q=pad(z,())
    s,t,coords,base,_=cubic_family(v,Q)
    z0,y0=v
    F=base+t[0]*(t[0]**2+y0*y0+z0*z0)+t[1]*(t[1]**2+y0*y0+2*z0*z0)
    assert check_incidence_identity(F,s,t,v,Q)
    assert is_smooth(F,coords)
    print('Fully padded P^0 example: smooth cubic over Q in P^5, all six charts checked.')
    print(' ',F)

    # Nontrivial padded example; test rank on its unique projective point.
    u,w=sp.symbols('u w')
    z,q,alpha=quadratic_presentation((u,w),(u,))
    v,Q=pad(z,q)
    pt={zi:sp.prod(c**e for c,e in zip((0,1),mu)) for zi,mu in zip(z,alpha)}
    pt.update({yi:0 for yi in v[len(z):]})
    assert all(f.subs(pt)==0 for f in Q)
    jac=sp.Matrix(Q).jacobian(v).subs(pt)
    assert jac.rank()>=len(z)
    print('Padded Veronese example: m0=%d, Jacobian rank=%d'%(len(z),jac.rank()))
    s,t,coords,base,allowed=cubic_family(v,Q)
    rng=random.Random(20261202)
    chosen=rng.sample(allowed, min(len(allowed),50))
    F=base+sum(rng.randrange(-3,4)*m for m in chosen)
    assert check_incidence_identity(F,s,t,v,Q)
    print('Coefficient-ideal identity also checked on padded example with 50 random allowed monomials (smoothness not tested).')

    (u,w),(g,)=local_gadget()
    z0,z1,z2,z3=sp.symbols('z0 z1 z2 z3')
    qs=[z0*z2-z1*z1,z0*z3-z1*z2,z1*z3-z2*z2,
        z3*z3-251*z2*z2+6851*z1*z1-48841*z0*z0]
    subst=dict(zip((z0,z1,z2,z3),(w**3,u*w*w,u*u*w,u**3)))
    assert all(sp.expand(f.subs(subst))==0 for f in qs[:3])
    assert sp.expand(qs[3].subs(subst)-g)==0
    assert sp.degree(g.subs(w,0),u)==6
    assert sp.gcd(sp.Poly(g.subs(w,1),u),sp.Poly(sp.diff(g.subs(w,1),u),u)).degree()==0
    print('Finite etale gadget: twisted-cubic substitution, sextic and squarefreeness checked.')
    assert 17%8==1 and 17%13==2**2 and 13%17==8**2%17
    for p in sp.primerange(3,10000):
        assert any(d%p and pow(d%p,(p-1)//2,p)==1 for d in (13,17,221)),p
    print('Local square test at 2 and all 1228 odd primes below 10000: passed.')
    print('All finite checks passed; no large-dimensional smoothness search executed.')

if __name__=='__main__':
    main()
