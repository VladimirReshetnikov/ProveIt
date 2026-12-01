#!/usr/bin/env python3
"""Exact quadratic-system to octic compiler; no rational-point decisions.

Input: {"nvars":1,"quadratics":[[[1,[2]],[-2,[0]]]]}.
Optional marker_count: the first ell input coordinates are marked; the
caller must ensure their joint norm is at most 1/4 on every rational solution.
Each polynomial is a list of [integer coefficient, exponent vector].
"""
import argparse
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
import sympy as s


def construct(data):
    n = data['nvars']
    if type(n) is not int or n < 1 or not data['quadratics']:
        raise ValueError('positive nvars and a nonempty list required')
    ell=data.get('marker_count',0)
    if type(ell) is not int or not 0<=ell<=n: raise ValueError('invalid marker_count')
    t,r=s.symbols('t r'); x=s.symbols(f'x1:{n+1}'); y=s.symbols(f'y1:{ell+1}') if ell else ()
    u=s.symbols('u1:5'); b=s.symbols('b1:5'); c=s.symbols('c1:5')
    vs=(t,*x,*u,r,*b,*c,*y)
    qs=[]
    for q in data['quadratics']:
        expr=0
        for coeff,powers in q:
            if type(coeff) is not int or len(powers)!=n or any(type(e) is not int or e<0 for e in powers) or sum(powers)>2:
                raise ValueError('invalid quadratic term')
            expr+=coeff*t**(2-sum(powers))*math.prod(v**e for v,e in zip(x,powers))
        qs.append(s.expand(expr))
    norm=lambda v: sum(z*z for z in v)
    A=t-norm(x)-norm(u); B=2*t+2*r*r-1
    qs.extend(x[j]-t*y[j] for j in range(ell))
    P=s.expand(sum(q*q for q in qs)+A*A+B*B+norm(b))
    R=norm(vs)
    coeff=sum(abs(int(v)) for v in s.Poly(P,*vs).coeffs())
    return dict(t=t,x=x,u=u,r=r,b=b,c=c,y=y,vs=vs,qs=qs,P=P,R=R,C=max(1,coeff))


def smoothness_test(model,M):
    """Exact branchwise reduced Jacobian test, over QQ.

    In the singular locus P cannot be zero. Introduce k=4 M^2 R^3/P;
    eliminate active square-sum groups using the derivative identities.
    Unused input variables may be absorbed into the u square sum.
    """
    t=model['t']; Q=sum(q*q for q in model['qs'])
    x=tuple(z for z in model['x'] if Q.has(z)); sx=sum(z*z for z in x)
    y=model['y']; sy=sum(z*z for z in y)
    k,W=s.symbols('k W'); base=(t,*x,*y)
    for ua,va,wa,da in itertools.product((0,1),repeat=4):
        if wa and da: continue # would force k=1 and k=0
        kval=1 if wa else 0 if da else k
        # Exact rational divisions even when kval is a Python integer.
        U=t-sx+s.sympify(kval)/2 if ua else 0
        V=s.sympify(kval)/8-t+s.Rational(1,2) if va else 0
        A=t-sx-U; B=2*t+2*V-1
        Wval=W if wa else 0
        P=Q+A*A+B*B+Wval
        R=t*t+sx+U+V+Wval+sy
        eq=[2*kval*t-s.diff(Q,t)-2*A-4*B]
        eq.extend(2*kval*z-s.diff(Q,z)+4*A*z for z in x)
        eq.extend(2*kval*z-s.diff(Q,z) for z in y)
        if da:
            # k=0 forces R=0; the free c sum realizes this value.
            eq.append(P**2+2*M*M)
            vs=base
        else:
            eq.extend([2*M*M*(R**4-1)-P**2,kval*P-4*M*M*R**3])
            vs=(*base,W) if wa else (*base,k)
        G=s.groebner([s.expand(e) for e in eq],*vs,domain=s.QQ,order='grevlex')
        if not any(p.as_expr()==1 for p in G.polys): return False
    return True


def scale(model,eps):
    # C^2 certificate from the paper: d C^2/M^2 <= eps/100000.
    eps=Fraction(eps)
    if not 0<eps<=Fraction(1,2): raise ValueError('epsilon must lie in (0,1/2]')
    n=len(model['vs']); C=model['C']
    # This integer bound is deliberately conservative.
    return math.ceil(Fraction(1000*C*n,1)/eps)


def compile_model(data,eps=Fraction(1,10),check=True):
    m=construct(data); M=scale(m,eps)
    if check:
        while not smoothness_test(m,M): M+=1
    return m,M


def serialize(m,M,eps,checked):
    return {'variables':list(map(str,m['vs'])),'P':str(m['P']),'R':str(m['R']),
            'marks':list(map(str,m['y'])),'M':M,'coefficient_l1_bound':m['C'],'epsilon':str(eps),
            'delta':str(Fraction(len(m['vs'])*m['C']**2,M*M)),
            'equation':'2*M^2*(R^4-1)-P^2=0',
            'complex_smoothness_certified':checked,
            'notice': 'Unchecked output is not certified smooth over C.' if not checked else 'All compressed singularity ideals are unit ideals.'}


def lift_mod(p,k):
    """Return universal b,c modulo p**k, for prime p, k>=1."""
    if k<1 or not s.isprime(p): raise ValueError('prime p and k>=1 required')
    if p==2:
        # b=(a,2,1,1), a^2=-7. Lift odd root one bit at a time,
        # maintaining a root at precision j, using a shift by 2^(j-1).
        a=1
        for j in range(3,k+1):
            if (a*a+7)%(2**(j+1)): a+=2**(j-1)
        b=[a,2,1,1]
    else:
        squares={v*v%p:v for v in range(p)}
        for v in range(p):
            w=squares.get((-1-v*v)%p)
            if w is not None: break
        if v==0: v,w=w,v
        # v nonzero: lift one variable with derivative 2v a unit.
        a=v; power=p
        for _ in range(1,k):
            digit=(-(a*a+w*w+1)//power*pow(2*a,-1,p))%p
            a+=digit*power; power*=p
        b=[a,w,0,0]
    mod=p**k
    return [a%mod for a in b],[1,1,0,0]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path); p.add_argument('--epsilon',default='1/10')
    p.add_argument('--skip-complex-check',action='store_true',help='only an intermediate candidate, not certified smooth')
    p.add_argument('--output',type=Path)
    args=p.parse_args(); eps=Fraction(args.epsilon)
    m,M=compile_model(json.loads(args.input.read_text()),eps,not args.skip_complex_check)
    out=json.dumps(serialize(m,M,eps,not args.skip_complex_check),indent=2)+'\n'
    if args.output: args.output.write_text(out)
    else: print(out,end='')

if __name__=='__main__': main()
