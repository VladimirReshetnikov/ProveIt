#!/usr/bin/env python3
"""Finite, exact checks; not a proof of the arithmetic inputs or local theorem."""
from itertools import product
from pathlib import Path
import json
import sympy as S
from compiler import compile_system, quadratic_gates, build_from_quadratics, smooth_scale


def eval_gate(u,gates,values):
    m=dict(zip(u,values))
    for g,expr in gates:
        m[g]=expr.subs(m)
    return m


def verify_example(name, data, trial_points):
    n, polys=data['nvars'],data['polynomials']
    u,gates,q=quadratic_gates(n,polys)
    # For tests use the exact implementation. All examples are intentionally small.
    b=build_from_quadratics(u+[g for g,_ in gates],q)
    def original(values):
        return [sum(c*S.prod(a**e for a,e in zip(values,es)) for c,es in terms) for terms in polys]
    for values in trial_points:
        m=eval_gate(u,gates,values)
        assert all(r.subs(m)==0 for r in q)==all(r==0 for r in original(values))
        m.update({b['x']:0,b['t']:0,**{v:0 for v in b['z']}})
        assert (b['H'].subs(m)==0)==all(r==0 for r in original(values))
    # Independent finite modular test: for each sampled base point and prime,
    # find z whose four-square sum cancels G modulo p.  x=0 lifts by Hensel.
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        sums={}
        for a in range(p):
            for d in range(p):
                sums.setdefault((a*a+d*d)%p,(a,d))
        for wval in (0,1,2,5):
            # All original AND gate variables may be chosen arbitrarily locally.
            m={v:wval for v in b['w']}; m[b['t']]=wval+1
            target=int((-b['A']-b['t']**4).subs(m))%p
            pair=next((ab+sums[(target-s)%p] for s,ab in sums.items() if (target-s)%p in sums),None)
            assert pair is not None
            m.update(dict(zip(b['z'],pair)));m[b['x']]=0
            assert int(b['H'].subs(m))%p==0
            assert int(S.diff(b['H'],b['x']).subs(m))%p==1
    out=compile_system(data)
    Path('examples').mkdir(exist_ok=True)
    Path(f'examples/{name}_input.json').write_text(json.dumps(data,indent=2)+'\n')
    Path(f'examples/{name}_output.json').write_text(json.dumps(out,indent=2)+'\n')
    print(f'{name}: degree 8, c={b["c"]}, {len(b["hv"])} variables; rational trial points and local tests passed')


if __name__=='__main__':
    # Constant, soluble linear and insoluble quadratic equations.
    verify_example('constant_false',{'nvars':1,'polynomials':[[[1,[0]]]]},[(0,),(1,),(-1,)])
    verify_example('linear',{'nvars':1,'polynomials':[[[1,[1]],[-1,[0]]]]},[(0,),(1,),(-1,),(S.Rational(1,2),)])
    # A compact hand-normalized example bypasses unnecessary circuit gates.
    u=S.Symbol('u')
    b=build_from_quadratics([u],[u*u-2])
    assert b['c']==1
    assert S.Poly(b['H'],*b['hv']).total_degree()==8
    print('hand-normalized u^2-2: exact smoothness and graph elimination passed')
    # Verify the test detects an intentionally singular member for a general
    # (not sum-of-squares) F. A(v) = v^3+v has critical value squared -4/27,
    # whereas our criterion uses F^4; use A=v^4 + a synthetic constant over QQ(i)?
    # Instead use a rational polynomial with critical values satisfying
    # 27 A^4 + 4 = 0. Construct via interpolation mod P and P^2.
    v=S.Symbol('v')
    P=27*v**4+4
    inv=S.invert(S.diff(P,v),P,v)
    A=S.rem(v-P*inv,P**2,v)
    assert S.rem(S.diff(A,v),P,v)==0 and S.rem(A-v,P,v)==0
    c,test=smooth_scale(A,[v])
    assert test[0]=={'c':1,'unit_ideal':False} and c>=2
    print(f'generic critical-value regression: rejected c=1, accepted c={c}')
    # Direct finite checks for the 2-adic strong-Hensel residue patterns.
    for r,terms in {1:[1],2:[1,1],3:[1,1,1],5:[2,1],6:[2,1,1],7:[2,1,1,1]}.items():
        assert len(terms)<=4 and 1 in terms and sum(x*x for x in terms)%8==r
    print('2-adic residue patterns: passed')
    print('All checks completed. Finite checks only; no Lean formalization claimed.')
