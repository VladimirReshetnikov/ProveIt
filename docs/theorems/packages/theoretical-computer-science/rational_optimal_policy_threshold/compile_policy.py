#!/usr/bin/env python3
"""Exact compiler for the four-decision-stage rational-policy reduction.

No third-party dependencies. A sparse quadratic is a list of (coefficient,
monomial) pairs, where monomial is a list of zero-based variable indices.
The JSON output describes a single-observation POMDP: retain the multiset of
previous actions, and after action four use the specified Bernoulli parameter.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, isqrt, prod, lcm
from pathlib import Path
import argparse, json

D = (2, 17, 34)
SLACK = {2:(32160,864,224,96), 17:(28032,768,192,64), 34:(22304,416,32,0)}


def add(*ps):
    out = defaultdict(int)
    for p in ps:
        for m,c in p.items(): out[m] += c
    return {m:c for m,c in out.items() if c}


def scale(p,c): return {m:c*v for m,v in p.items() if c*v}


def mul(p,q):
    out = defaultdict(int)
    for m,c in p.items():
        for n,d in q.items(): out[tuple(sorted(m+n))] += c*d
    return {m:c for m,c in out.items() if c}


def power(p,k):
    out = {():1}
    for _ in range(k): out = mul(out,p)
    return out


def pow2_at_least(x):
    k = 1
    while k < x: k *= 2
    return k


def multinomial(m): return factorial(len(m))//prod(factorial(v) for v in Counter(m).values())


def compile_system(n, qs, eps=F(1,10), eta=F(1,4)):
    assert n >= 1 and qs and 0 < eps <= F(1,2) and 0 < eta <= F(1,4)
    for q in qs:
        for c,m in q:
            assert isinstance(c,int) and len(m)<=2 and all(0<=i<n for i in m)
    # z = (u_0,...,u_{n-1}, t, a, d_1,d_2,d_3,e,b,s_1,...,s_4)
    names = [f'u{i}' for i in range(n)] + ['t','a','d1','d2','d3','e','b','s1','s2','s3','s4']
    N = len(names); A=2*N; K=pow2_at_least(F(8*N,1)/eps)
    S = {(j,):1 for j in range(A)}; S2 = mul(S,S)
    Z = [{(2*i,):K,(2*i+1,):-K} for i in range(N)]
    t,a,d1,d2,d3,e,b = Z[n:n+7]
    g=[]
    for q in qs:
        g.append(add(*(scale(mul(prodpoly([Z[i] for i in mon]),power(t,2-len(mon))),c) for c,mon in q)))
    for di,k in zip((d1,d2,d3),D):
        g.append(add(scale(mul(di,S),64),scale(mul(a,a),-1),scale(S2,k)))
    g.append(add(mul(e,S),scale(mul(d1,d2),-1)))
    g.append(add(mul(e,d3),scale(mul(t,b),-1)))
    g.append(add(*(mul(z,z) for z in Z),scale(S2,-64)))
    for i in range(N):
        pair={(2*i,):N,(2*i+1,):N}
        g.append(mul(add(pair,scale(S,-1)),S))
    loss=add(*(mul(q,q) for q in g))
    assert loss and all(len(m)==4 for m in loss)
    M=max(1,max(abs(c) for c in loss.values())); denom=pow2_at_least(F(24*M,1)/eta)
    lam=F(24,denom)
    weights={m:F(1,2)-lam*c/multinomial(m) for m,c in loss.items()}
    return {'n':n,'N':N,'A':A,'K':K,'names':names,'eps':eps,'eta':eta,'lambda':lam,'loss':loss,'residuals':g,'weights':weights}


def prodpoly(ps):
    out={():1}
    for p in ps: out=mul(out,p)
    return out


# Elements of Q(sqrt(k)) as pairs of Fractions. Rational values have second component 0.
def Q(x=0,y=0): return F(x),F(y)
def plus(x,y): return x[0]+y[0],x[1]+y[1]
def times(x,y,k): return x[0]*y[0]+k*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def evalpoly(p,v,k):
    out=Q()
    for m,c in p.items():
        term=Q(c)
        for i in m: term=times(term,v[i],k)
        out=plus(out,term)
    return out


def field_witness(model,k):
    n=model['n']; ds=[F(k-j,64) for j in D]
    z=[Q()]*n+[Q(),Q(0,1),*(Q(x) for x in ds),Q(ds[0]*ds[1]),Q(),*(Q(F(s,4096)) for s in SLACK[k])]
    return encode(model,z)


def encode(model,z):
    N,K=model['N'],model['K']; assert len(z)==N
    p=[]
    for x,y in z:
        p.extend([Q(F(1,2*N)+x/(2*K),y/(2*K)),Q(F(1,2*N)-x/(2*K),-y/(2*K))])
    return p


def four_squares(n):
    # Deterministic search for examples; not used by the polynomial-time compiler.
    for a in range(isqrt(n),-1,-1):
        m=n-a*a
        for b in range(isqrt(m),-1,-1):
            r=m-b*b
            for c in range(isqrt(r),-1,-1):
                d=isqrt(r-c*c)
                if d*d==r-c*c: return a,b,c,d
    raise AssertionError('Lagrange theorem violated')


def soluble_example(model):
    # Input x-2=0. Choose t=1, u=2, a=0.
    ds=[F(-j,64) for j in D]; e=ds[0]*ds[1]; b=e*ds[2]
    z=[F(2),F(1),F(0),*ds,e,b]
    rem=64-sum(x*x for x in z); assert rem>0
    den=lcm(*(x.denominator for x in z))
    num=rem*den*den; assert num.denominator==1
    ss=four_squares(num.numerator)
    z += [F(x,den) for x in ss]
    return encode(model,[Q(x) for x in z])


def check(model,p,k):
    A=model['A']; total=Q()
    for v in p: total=plus(total,v)
    assert total==Q(1)
    # Exact real bounds from z^2 <= 64 follow from sphere; check every residual.
    for r in model['residuals']: assert evalpoly(r,p,k)==Q()
    assert evalpoly(model['loss'],p,k)==Q()
    # Independently evaluate terminal expected reward by the multinomial formula.
    reward={m:multinomial(m)*model['weights'].get(m,F(1,2)) for m in combinations_with_replacement(range(A),4)}
    assert evalpoly(reward,p,k)==Q(F(1,2))


def verify_compiler(model):
    A=model['A']; eta=model['eta']; S={(i,):1 for i in range(A)}
    # Independent coefficient-wise check of reward = S^4/2 - lambda*loss.
    rhs=add(scale(power(S,4),F(1,2)),scale(model['loss'],-model['lambda']))
    lhs={}
    for m in combinations_with_replacement(range(A),4):
        w=model['weights'].get(m,F(1,2))
        assert abs(w-F(1,2))<=eta and w.denominator & (w.denominator-1)==0
        lhs[m]=multinomial(m)*w
    assert lhs==rhs
    return len(lhs)


def out_json(model,qs,witnesses,path):
    def fmt(p): return [[str(x),str(y)] for x,y in p]
    data={'description':'One observation; after each of the first three actions retain the sorted action multiset. After action four transition to reward 1 with the listed probability, else reward 0. Default 1/2. All actions are available at every decision.',
          'horizon':4,'action_count':model['A'],'variable_names':model['names'],'K':model['K'],
          'epsilon':str(model['eps']),'eta':str(model['eta']),'lambda':str(model['lambda']),
          'quadratics':qs,'default_probability':'1/2',
          'terminal_probability_overrides':[[list(m),str(w)] for m,w in sorted(model['weights'].items())],
          'certificates':[{'radicand':k,'policy_coordinates_a_plus_b_sqrt_k':fmt(p)} for k,p in witnesses]}
    path.write_text(json.dumps(data,indent=None,separators=(',',':'))+'\n')


def main():
    p=argparse.ArgumentParser(); p.add_argument('--out',type=Path,default=Path('examples')); p.add_argument('--input',type=Path,help='JSON with n, quadratics, optional epsilon and eta'); args=p.parse_args(); args.out.mkdir(parents=True,exist_ok=True)
    if args.input:
        obj=json.loads(args.input.read_text()); n=obj['n']; qs=obj['quadratics']; model=compile_system(n,qs,F(obj.get('epsilon','1/10')),F(obj.get('eta','1/4')))
        count=verify_compiler(model); certs=[(k,field_witness(model,k)) for k in D]
        for k,w in certs: check(model,w,k)
        out_json(model,qs,certs,args.out/'compiled.json'); print('Verified',count,'terminal coefficients and three algebraic witnesses.'); return
    tests=[('soluble', [[(1,[0]),(-2,[])]]),('insoluble',[[(1,[0,0]),(1,[])]])]
    for name,qs in tests:
        model=compile_system(1,qs); count=verify_compiler(model); certs=[(k,field_witness(model,k)) for k in D]
        for k,w in certs: check(model,w,k)
        if name=='soluble':
            w=soluble_example(model); check(model,w,2); assert all(y==0 for x,y in w); certs.append((2,w))
        out_json(model,qs,certs,args.out/(name+'.json'))
        print(f'{name}: {model["A"]} actions, {count} terminal multisets, {len(model["weights"])} overrides, all dyadic and within interval; exact witnesses over Q(sqrt(2)), Q(sqrt(17)), Q(sqrt(34)).')
        if name=='soluble': print('  Exact rational optimum also checked.')
        else: print('  No rational optimum by theorem (x^2+1 has no rational root), not by enumeration.')
    print('All exact coefficient and witness checks passed.')

if __name__=='__main__': main()
