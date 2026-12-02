#!/usr/bin/env python3
"""Exact compiler for the quartic anonymous team-game construction.

Input: {"nvars": n, "quadratics": [[[coefficient,[e1,...,en]],...],...],
        "marker_count": ell (optional), "epsilon": "1/2", "eta": "1/4"}
Coefficients must be integers; exponent vectors have total degree <=2.
Output: a rational centered-coordinate potential, residuals and exact witness.
Use --tensor to also output the complete multiset-indexed pure-payoff tensor.
All indices in JSON and this module are zero-based. No solver for H10 is used.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as R
from itertools import combinations_with_replacement, permutations
import json
from math import factorial, prod
from pathlib import Path

# A sparse polynomial maps a sorted tuple of variable indices to its coefficient.
# The empty tuple is the constant monomial.
def clean(p): return {k: R(v) for k,v in p.items() if v}
def add(*ps):
    out = defaultdict(R)
    for p in ps:
        for k,v in p.items(): out[k] += v
    return clean(out)
def scale(p,c): return clean({k:R(c)*v for k,v in p.items()})
def mul(p,q):
    out = defaultdict(R)
    for k,v in p.items():
        for l,w in q.items(): out[tuple(sorted(k+l))] += v*w
    return clean(out)
def mon(k,c=1): return clean({tuple(sorted(k)):R(c)})
def l1(p): return sum(map(abs,p.values()), R(0))
def diff(p,i):
    out = defaultdict(R)
    for k,v in p.items():
        if i in k:
            l=list(k);l.remove(i);out[tuple(l)]+=v*k.count(i)
    return clean(out)
def euler(p): return clean({k:v*len(k) for k,v in p.items()})
def evalp(p,x): return sum((v*prod(x[i] for i in k) for k,v in p.items()), R(0))
def poljson(p): return [[str(v),list(k)] for k,v in sorted(p.items())]
def fromjson(p): return clean({tuple(k):R(v) for v,k in p})


def compile_game(spec):
    n=spec['nvars']; qs=spec['quadratics']; ell=spec.get('marker_count',0)
    if not isinstance(n,int) or n<1 or not qs or not 0<=ell<=n: raise ValueError('invalid dimensions')
    eps=R(spec.get('epsilon','1/2')); eta=R(spec.get('eta','1/4'))
    if not 0<eps<=1 or not 0<eta<=R(1,4): raise ValueError('invalid tolerance')
    # X=(t,h_1,...,h_n,w_1,...,w_4,z,c_1,...,c_4,M_1,...,M_ell)
    d=n+10+ell; z=n+5; c1=z+1; mark_start=n+10
    L=[]
    for q in qs:
        p=defaultdict(R)
        for coeff,exps in q:
            if len(exps)!=n or any(type(e)!=int or e<0 for e in exps) or sum(exps)>2 or R(coeff).denominator!=1:
                raise ValueError('invalid quadratic term')
            k=[0]*(2-sum(exps))
            for j,e in enumerate(exps,1): k += [j]*e
            p[tuple(k)] += R(coeff)
        L.append(clean(p))
    L.append(add(mon((0,)),*(mon((j,j),-1) for j in range(1,n+5))))
    L.append(add(mon((0,),2),mon((z,z),2),mon((),-1)))
    for j in range(ell): L.append(add(mon((j+1,)),mon((0,mark_start+j),-1)))
    m=len(L); N=d+2*(m+1)+1
    delta=eps/(4*N*N); r=delta/4; lam0=delta/(10*(d+1))
    Q=[scale(add(*(mon((j,j)) for j in range(d)),mon((),-r*r)),lam0)]
    scales=[lam0]
    for p in L:
        raw=clean({k:v/r**len(k) for k,v in p.items()})
        lam=lam0*r*r/(10*m*max(R(1),l1(raw)))
        scales.append(lam);Q.append(scale(raw,lam))
    a=[d+i for i in range(m+1)];b=[d+m+1+i for i in range(m+1)]
    pieces=[]
    for ai,bi,q in zip(a,b,Q):
        res=add(mon((bi,)),scale(q,-1))
        pieces.append(add(mon((ai,ai),-R(1,2)),mon((ai,)*4,-R(1,4)),
                          mon((ai,bi,bi)),mon((bi,bi),-16),scale(mul(res,res),-1)))
    F=add(*pieces);B=max(R(1),l1(F));
    # p*=u+r/sqrt(2) on z,c1, u-r*sqrt(2) on last action, u elsewhere.
    # Pairs encode constant + coefficient*sqrt(2).
    witness=[(R(1,N),R(0)) for _ in range(N)]
    witness[z]=(R(1,N),r/2);witness[c1]=(R(1,N),r/2);witness[-1]=(R(1,N),-r)
    return dict(n=n,d=d,m=m,N=N,epsilon=eps,eta=eta,delta=delta,r=r,scales=scales,L=L,Q=Q,
                a=a,b=b,F=F,B=B,witness=witness,marks=list(range(mark_start,mark_start+ell)))


def multinomial(k):
    return factorial(len(k))//prod(factorial(v) for v in Counter(k).values())


def materialize(F,N,eta,B):
    """Complete multiset-indexed tensor by exact homogenization in O(poly(N))."""
    # First collect coefficients of p^k S^(4-|k|) in H.
    partial=defaultdict(R)
    for k,v in F.items():
        for mask in range(1<<len(k)):
            l=tuple(k[i] for i in range(len(k)) if mask>>i&1)
            partial[l] += v*(-R(1,N))**(len(k)-len(l))
    H=defaultdict(R)
    for k,v in partial.items():
        if not v: continue
        for t in combinations_with_replacement(range(N),4-len(k)):
            H[tuple(sorted(k+t))] += v*multinomial(t)
    return {k:R(1,2)+eta*H[k]/(B*multinomial(k))
            for k in combinations_with_replacement(range(N),4)}


def payoff_oracle(F,N,eta,B,profile):
    if len(profile)!=4 or any(not 0<=i<N for i in profile): raise ValueError('invalid profile')
    # Direct polarization (independent of materialization algorithm).
    perm=list(permutations(profile)); v=R(0)
    for k,c in F.items():
        v += c*sum((prod(R(int(p[i]==j))-R(1,N) for i,j in enumerate(k)) for p in perm),R(0))/24
    return R(1,2)+eta*v/B


def serialize(g):
    return {'format':'quartic-anonymous-team-game-v1','players':4,'actions':g['N'],
        'indices':'zero-based, final action is dependent','d':g['d'],'m':g['m'],
        'epsilon':str(g['epsilon']),'eta':str(g['eta']),'delta':str(g['delta']),'r':str(g['r']),
        'scales':list(map(str,g['scales'])),'raw_residuals':[poljson(p) for p in g['L']],
        'scaled_residuals':[poljson(p) for p in g['Q']],'a_indices':g['a'],'b_indices':g['b'],
        'centered_potential':poljson(g['F']),'coefficient_bound':str(g['B']),
        'real_equilibrium_Qsqrt2_pairs':[[str(x),str(y)] for x,y in g['witness']],
        'marked_action_indices':g['marks'], 'diagonal_payoff':'1/2 + eta * F / coefficient_bound',
        'pure_payoff':'symmetric polarization of the diagonal payoff; see compiler.py'}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',type=Path);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--tensor',type=Path,help='optional complete multiset-indexed tensor JSON')
    args=p.parse_args();g=compile_game(json.loads(args.input.read_text()))
    args.output.write_text(json.dumps(serialize(g),indent=2)+'\n')
    if args.tensor:
        A=materialize(g['F'],g['N'],g['eta'],g['B'])
        args.tensor.write_text(json.dumps({'actions':g['N'],'players':4,'multisets':[[list(k),str(v)] for k,v in A.items()]},separators=(',',':'))+'\n')

if __name__=='__main__':main()
