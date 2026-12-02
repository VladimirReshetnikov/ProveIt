"""Regression checks only: the general proof is in paper.tex."""
from itertools import product
from math import isqrt
import sympy as sp
from compiler import (compile_polynomial,quartic,from_residuals,
                      smooth_at,select_tail,hensel_even_root)


def check_structure(q,b):
    F=q.polynomial(b)
    assert sp.Poly(F,*q.variables).total_degree() <= 4
    assert F.subs(q.rational_point()) == 0
    assert sp.diff(F,q.u[0]).subs(q.rational_point()) == 1
    for a in range(5):
        C=q.two_adic_constant(a)
        for k in (1,2,8,32,64):
            z=hensel_even_root(b,C,k)
            assert (b*z*z-z+2*C)%(2**k)==0
    return F


def main():
    A,h,x=sp.symbols('A h x')
    q0=from_residuals(A,h,[x],[h,x**2])
    q1=from_residuals(A,h,[x],[x**2])
    for name,q in [('empty quartic',q0),('singleton quartic',q1)]:
        F=check_structure(q,2)
        assert smooth_at(q,0,2)
        b,D,M=select_tail(q)
        assert D.degree()==0 and M==0 and b>=2
        print(f'{name}: degree={sp.Poly(F,*q.variables).total_degree()}, '
              f'generic b={b}, D={D.as_expr()}, M={M}; local tests passed')
    # Toy family P(A,w)=w^2-A, with no hidden witnesses over N.
    w=sp.Symbol('w')
    gs=compile_polynomial(w*w-A,A,[w])
    q=quartic(gs)
    F=check_structure(q,2)
    # Exact verification of gate lift and arithmetic equation for small inputs.
    for a in range(10):
        for n in range(5):
            env=gs.evaluate(a,[n])
            assert all(z>=0 for z in env.values())
            assert gs.accepts(env)==(n*n==a)
            subs={gs.A:a,gs.h:1,**env}
            assert all(res.subs(subs)==0 for res in gs.residuals[:-1])
            assert (F.subs({q.A:a,**q.integer_lift(env)})==0)==(n*n==a)
    for a in (0,1,2,4):
        assert smooth_at(q,a,2)
    print('Natural graph: 50 gate lifts, four exact smoothness tests, local tests passed')
    # A minimal residual system for the same relation, used to exercise
    # generic elimination at a small, nontrivial symbolic parameter.
    y=sp.Symbol('y')
    small=from_residuals(A,h,[x,y],[y-A*h,x*x-h*y])
    b,D,M=select_tail(small)
    assert D.as_expr()!=0
    for a in (M,M+1,M+2):
        assert D.eval(a)!=0 and smooth_at(small,a,b)
    print(f'Generic symbolic elimination: b={b}, D={D.as_expr()}, M={M}')
    # Integer mode tests P(A,w)=w-A (unique natural witness), lifts r4(A).
    gz=compile_polynomial(w-A,A,[w],integer_lift=True)
    qz=quartic(gz)
    Fz=check_structure(qz,2)
    for a,expected in [(0,1),(1,8),(2,24),(3,32),(4,24)]:
        r=isqrt(a)
        pts=[z for z in product(range(-r,r+1),repeat=4) if sum(t*t for t in z)==a]
        assert len(pts)==expected
        for z in pts:
            env=gz.evaluate(a,z)
            assert gz.decoded_tuple(env)==(a,) and gz.accepts(env)
            assert Fz.subs({qz.A:a,**qz.integer_lift(env)})==0
        print(f'Integer lift a={a}: r4(a)={len(pts)}, all graph and quartic evaluations exact')
    print('PASS: all implemented finite regression checks. No universal polynomial or Lean build tested.')

if __name__=='__main__':
    main()
