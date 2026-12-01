#!/usr/bin/env python3
"""Finite regression tests of the compiler and the local construction."""
import json
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from compiler import compile_polynomial, rational_lift, eval_equation, audit_syntax, extend_graph, eval_poly

ROOT = Path(__file__).resolve().parent

def spec(n, terms):
    return {'n': n, 'terms': [{'coefficient': c, 'exponents': e} for c,e in terms]}

CASES = {
    'two_points': (spec(1,[(1,[2]),(-1,[1])]), [[0],[1]]),
    'no_points': (spec(1,[(1,[2]),(-2,[0])]), []),
    'zero': (spec(2,[]), [[F(2,3),F(-7,4)],[0,0]]),
    'one': (spec(0,[(1,[])]), []),
    'zero_no_inputs': (spec(0,[]), [[]]),
    'large_coefficient': (spec(1,[(123456789,[3]),(-123456789,[2])]), [[0],[1]]),
    'mixed': (spec(2,[(1,[5,1]),(-2,[1,2]),(1,[0,3])]), [[1,1],[0,0]])
}

def vp(x,p):
    x = F(x)
    if not x:
        return float('inf')
    a,b = abs(x.numerator),x.denominator
    e = 0
    while a%p == 0: a//=p; e+=1
    while b%p == 0: b//=p; e-=1
    return e

def hensel_cubic(rhs,p,N):
    """Find the unique root near 0 of x^3-x=rhs modulo p^N."""
    rhs = F(rhs)
    assert vp(rhs,p)>=1
    mod = p**N
    rhs_mod = rhs.numerator * pow(rhs.denominator,-1,mod) % mod
    x, step = 0,p
    for _ in range(1,N):
        nxt=step*p
        solutions=[x+i*step for i in range(p) if ((x+i*step)**3-(x+i*step)-rhs_mod)%nxt==0]
        assert len(solutions)==1
        x=solutions[0]; step=nxt
    assert vp(x**3-x-rhs,p)>=N
    return x

def check_local(c,p):
    c=F(c)
    j=1 if not c else max(1,1-vp(c,p))
    N=2*j+9
    b=p**j
    a=hensel_cubic(b*b,p,N)
    t=a+b
    assert vp(a,p)==2*j and vp(t,p)==j
    d=3*a*a-1+2*b
    assert vp(a-1,p)==0 and vp(d,p)==0
    X=hensel_cubic((t*c)**2,p,N)
    assert vp(X*X-1,p)==0
    D=(a-1)*t*d*(X*X-1)
    u=F(1,D)
    assert u*D==1 and vp(X**3-X-(t*c)**2,p)>=N
    return N

def finite_jacobian_test(p):
    # f(x)=x^2-2; verify the two-by-three relative Jacobian has rank 2
    # at all allowed F_p solutions of the first two equations.
    pairs=[(a,b) for a,b in product(range(p),repeat=2)
           if (b*b-a*a*a+a)%p==0 and (a-1)*(a+b)*(3*a*a-1+2*b)%p]
    count=0
    for x,z in product(range(p),repeat=2):
        P=((x*x-2)**2+z*z)%p
        for a,b in pairs:
            t=(a+b)%p
            for X in range(p):
                if (X*X-1)%p==0 or (X**3-X-t*t*P*P)%p: continue
                r=[1-3*a*a,2*b,0]
                s=[-2*t*P*P,-2*t*P*P,3*X*X-1]
                assert any((r[i]*s[j]-r[j]*s[i])%p for i,j in [(0,1),(0,2),(1,2)])
                count+=1
    return count


def main():
    examples=ROOT/'examples'; examples.mkdir(exist_ok=True)
    for name,(s,roots) in CASES.items():
        C=compile_polynomial(s); audit=audit_syntax(C)
        print(name, audit, 'dimension',C['dimension'])
        for root in roots:
            V=rational_lift(C,root)
            assert all(eval_equation(g,V)==0 for g in C['equations'])
        # Arbitrary base data give a unique graph extension and exactly the
        # original three terminal residuals, not spurious solutions.
        v=dict(zip(C['projection_variables'],[F(2,3)]*s['n']))
        v.update(z=F(1,7),a=F(-4,3),b=F(5,7),X=F(3,2),u=F(7,5))
        V=extend_graph(C,v,require_zero=False)
        a,b,X,z,u=[v[k] for k in ('a','b','X','z','u')]
        P=eval_poly(s,[v[k] for k in C['projection_variables']])**2+z*z
        t=a+b; d=3*a*a-1+2*b; D=(a-1)*t*d*(X*X-1)
        residuals=[eval_equation(g,V) for g in C['equations'] if g['op']=='assert_zero']
        assert residuals==[b*b-a**3+a,X**3-X-t*t*P*P,u*D-1]
        if name in ('two_points','no_points','one','zero_no_inputs'):
            (examples/(name+'_input.json')).write_text(json.dumps(s,indent=2)+'\n')
            (examples/(name+'_system.json')).write_text(json.dumps(C,indent=2)+'\n')
            if roots:
                points=[{k:str(v) for k,v in rational_lift(C,x).items()} for x in roots]
                (examples/(name+'_rational_lifts.json')).write_text(json.dumps(points,indent=2)+'\n')
    for p in [2,3,5,7,11,13,17]:
        for c in [0,1,F(-2,3),F(1,p**3),F(7,11)]:
            check_local(c,p)
    print('35 p-adic approximation checks passed (not exact rational lifts).')
    for p in [3,5,7,11,13]:
        print(f'F_{p}: {finite_jacobian_test(p)} allowed points, every checked relative Jacobian rank 2')
    print('All finite regression checks passed.')

if __name__=='__main__':
    main()
