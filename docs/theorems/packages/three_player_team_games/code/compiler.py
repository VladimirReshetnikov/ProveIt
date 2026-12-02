#!/usr/bin/env python3
"""Exact cubic team-game compiler. All computations use Fraction.
A sparse polynomial is a dict from sorted coordinate-index tuples to coefficients.
The output describes a complete rational payoff tensor via a six-term oracle.
"""
from fractions import Fraction as Q
from itertools import permutations, combinations_with_replacement
import argparse, json
from pathlib import Path


def add(*polys):
    p = {}
    for a in polys:
        for m,c in a.items():
            p[m] = p.get(m, Q(0)) + c
    return {m:c for m,c in p.items() if c}


def scale(p,c):
    return {m:c*v for m,v in p.items() if c*v}


def mono(c,*m):
    return {tuple(sorted(m)): Q(c)} if c else {}


def norm1(p):
    return sum(map(abs,p.values()),Q(0))


def value(p,x):
    return sum((c*product(x[j] for j in m) for m,c in p.items()),Q(0))


def product(xs):
    r=Q(1)
    for x in xs: r *= x
    return r


def deriv(p,j):
    a={}
    for m,c in p.items():
        count=m.count(j)
        if count:
            mm=list(m);mm.remove(j)
            a[tuple(mm)]=c*count
    return a


def ceil(q):
    return -(-q.numerator//q.denominator)


def encode(p):
    return [[str(c),list(m)] for m,c in sorted(p.items())]


def decode(p):
    return {tuple(m):Q(c) for c,m in p}


def compile_game(inp):
    n=int(inp['nvars']); qs=inp['quadratics']; ell=int(inp.get('marker_count',0))
    eps=Q(inp.get('epsilon','1')); eta=Q(inp.get('eta','1/4'))
    assert n>=1 and qs and 0<=ell<=n and 0<eps<=1 and 0<eta<=Q(1,4)
    # Compact coordinates in affine vector: 0 = tau, 1 = t,
    # 2..n+1 = H, n+2..n+5 = w, n+6 = z, n+7..n+10 = c.
    t=1; H=list(range(2,n+2)); w=list(range(n+2,n+6)); z=n+6
    c=list(range(n+7,n+11)); marks=list(range(n+11,n+11+ell)); d=n+10+ell
    v=d+1
    residuals=[add(mono(-1),*(mono(1,j,j) for j in range(1,d+1)))]
    for q in qs:
        terms=[]
        for co,exps in q:
            assert len(exps)==n and all(isinstance(e,int) and e>=0 for e in exps) and sum(exps)<=2
            terms.append(mono(int(co), *([t]*(2-sum(exps))), *[j for j,e in zip(H,exps) for _ in range(e)]))
        residuals.append(add(*terms))
    residuals += [add(mono(1,t),*(mono(-1,j,j) for j in H+w)),add(mono(2,t),mono(2,z,z),mono(-1))]
    residuals += [add(mono(1,H[j]),mono(-1,t,M)) for j,M in enumerate(marks)]
    m=max(len(residuals),ceil((8*v/eps-v-1)/3))
    residuals += [{} for _ in range(m-len(residuals))]
    k=3*m+1;N=v+k;s0=Q(k,N)
    sigma=eps/(16*N); gamma=eps/(64*N*k); r=eps/(16*N*v); M=32*m/sigma**2
    F=mono(-M,0,0); Qs=[]
    for i,L in enumerate(residuals):
        P={j:co/r**len(j) for j,co in L.items()}
        Q_i=scale(P,gamma/(4*m*max(Q(1),norm1(P)))); Qs.append(Q_i)
        a=d+1+3*i;u=a+1;b=a+2
        F=add(F,mono(-1,u,u),mono(1,u,a,a),mono(Q(-1,2),a,a),mono(1,a,b,b),mono(-4,b,b),
              {tuple(sorted(j+(b,))):co for j,co in Q_i.items()})
    B=max(Q(1),norm1(F))
    return {'format':'cubic-team-game-v1','N':N,'v':v,'k':k,'d':d,'m':m,'n':n,'h':len(qs),'marker_count':ell,
            'epsilon':str(eps),'eta':str(eta),'s0':str(s0),'sigma':str(sigma),'gamma':str(gamma),'r0':str(r),'M0':str(M),'B':str(B),
            'compact_coordinate_indices':{'t':t,'H':H,'w':w,'z':z,'c':c,'marks':marks},
            'compact_residuals':[encode(L) for L in residuals], 'scaled_residuals':[encode(p) for p in Qs], 'potential':encode(F),
            'witness_description':{'field':'Q(sqrt(2))','tau':0,'gate_coordinates':0,'x_coordinates':{str(z):['0',str(r/2)],str(c[0]):['0',str(r/2)]}},
            'action_order':'variable nonanchors, variable anchor, gate nonanchors, gate anchor; zero-based indices',
            'payoff_oracle':'compiler.py payoff(game, (i,j,k))'}


def affine(g,p):
    v,k,d,N=(g[j] for j in ('v','k','d','N'))
    s=sum(p[v:],Q(0))
    return [s-Q(g['s0'])]+[p[j]-(1-s)/v for j in range(d)]+[(p[j]-s/k)/4 for j in range(v,N-1)]


def probabilities(g,coords):
    v,k,d,N=(g[j] for j in ('v','k','d','N'))
    s=coords[0]+Q(g['s0']);x=coords[1:d+1];gs=coords[d+1:]
    return [(1-s)/v+j for j in x]+[(1-s)/v-sum(x,Q(0))]+[s/k+4*j for j in gs]+[s/k-4*sum(gs,Q(0))]


def vertex_coordinate(g,action,j):
    v,k,d=g['v'],g['k'],g['d']; gate=int(action>=v)
    if j==0: return Q(gate)-Q(g['s0'])
    if j<=d: return Q(int(action==j-1))-Q(1-gate,v)
    return (Q(int(action==v+j-d-1))-Q(gate,k))/4


def payoff(g,profile):
    """Return exact common payoff for an arbitrary pure profile."""
    assert len(profile)==3 and all(0<=i<g['N'] for i in profile)
    raw=Q(0)
    for co,m in g['potential']:
        raw+=Q(co)*sum((product(vertex_coordinate(g,act,j) for act,j in zip(perm,m)) for perm in permutations(profile)),Q(0))/6
    return Q(1,2)+Q(g['eta'])/Q(g['B'])*raw


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('input');ap.add_argument('--output',required=True);ap.add_argument('--tensor',help='Optional JSONL explicit multiset-indexed tensor (may be large)')
    a=ap.parse_args();g=compile_game(json.loads(Path(a.input).read_text()));Path(a.output).write_text(json.dumps(g,indent=2)+'\n')
    if a.tensor:
        with open(a.tensor,'w') as f:
            for profile in combinations_with_replacement(range(g['N']),3):
                f.write(json.dumps([profile,str(payoff(g,profile))])+'\n')

if __name__=='__main__': main()
