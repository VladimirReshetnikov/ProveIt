#!/usr/bin/env python3
import sympy as sp
from compiler import *


def zero_mod(expr, modulus, var):
    return sp.rem(sp.Poly(sp.expand(expr),var),sp.Poly(modulus,var)).is_zero


def run():
    x,y,z = sp.symbols('x y z')
    g=intersective(z)
    assert sp.discriminant(z**3-z-1,z)==-23
    assert sp.factor(g)==(z**2+23)*(z**3-z-1)
    assert g.subs(z,0)==-23
    print('Fixed selector: discriminant, factorization and g(0) checked.')
    # All odd primes through 200; 2-adic witness mod 2^10.
    for p in sp.primerange(2,200):
        k=3 if p!=2 else 10
        a=local_factor_lift(int(p),k)
        assert int(g.subs(z,a))%int(p)**k==0
    print('Local root tests: primes < 200, p^3 (2^10 at p=2), passed.')
    # Direct end-to-end selector/gate witnesses at original rational points,
    # and in the two fixed extensions even when the input has no Q-point.
    for fs, val in [([x*y-2,x+y-3],(1,2)),([x*x+1],(0,))]:
        vs=(x,y) if len(val)==2 else (x,)
        c=selector_system(fs,vs)
        assert all(sp.Poly(q,*c.variables).total_degree()<=2 for q in c.equations)
        P=squared_sum(c)
        assert 1 <= sp.Poly(P,*c.variables).total_degree() <= 4
        if len(val)==2:
            env=c.evaluate(val+(0,0))
            assert all(q.subs(env,simultaneous=True)==0 for q in c.equations)
            assert P.subs(env,simultaneous=True)==0
        else:
            # Exact witness arithmetic in Q[z]/(quadratic or cubic).
            for m in [z*z+23,z**3-z-1]:
                env=c.evaluate(val+(z,0))
                assert all(zero_mod(q.subs(env,simultaneous=True),m,z) for q in c.equations)
        vs2,eqs,meta=explicit_quadrics(c)
        assert all(sp.Poly(q,*vs2).total_degree()<=2 for q in eqs)
        s,b,u,t,h,v,r=meta
        # Every original or extension witness lifts to explicit quadrics.
        env=c.evaluate(val+((0 if len(val)==2 else z),0))
        env.update({s:1,b:1,u:0,t:0,h:0,v:0,**{ri:0 for ri in r}})
        if len(val)==2:
            assert all(q.subs(env,simultaneous=True)==0 for q in eqs)
        else:
            for m in [z*z+23,z**3-z-1]:
                assert all(zero_mod(q.subs(env,simultaneous=True),m,z) for q in eqs)
        print(f'Gate and explicit-quadric checks: {len(c.variables)} base variables, {len(eqs)} equations.')
    # Exact critical elimination on small nontrivial examples, including
    # examples with more than one critical value.
    examples=[(x*x+1,(x,)), ((x*x-1)**2+y*y,(x,y)),(x*x+y*y,(x,y))]
    for P,vs in examples:
        u,lam,G,H=hypersurface(P,vs)
        assert sp.Poly(H,u,*vs).total_degree()<=8
        S=sp.groebner([H,sp.diff(H,u)]+[sp.diff(H,z) for z in vs],u,*vs,domain=sp.QQ)
        assert list(S)==[1]
        print(f'Exact smoothness check P={P}: lambda={lam}; critical eliminant {G.as_expr()}.')
    print('All finite tests passed. These do not replace the general proof.')

if __name__=='__main__':
    run()
