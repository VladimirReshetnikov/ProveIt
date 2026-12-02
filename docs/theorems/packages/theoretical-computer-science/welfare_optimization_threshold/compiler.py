"""Exact sparse rational compiler for the four-player switch in paper.tex.
Input: n, equations (list of [coefficient, list of zero-based variable indices]
terms, with repeated indices for powers), epsilon, eta as rational strings.
No rational feasibility oracle is used. Payoffs can be evaluated on demand.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod
import argparse, json


def add(*ps):
    r = {}
    for p in ps:
        for m,c in p.items():
            r[m] = r.get(m, Q(0)) + c
    return {m:c for m,c in r.items() if c}


def scale(p,c):
    return {m:a*c for m,a in p.items() if a*c}


def mul(p,q):
    r = {}
    for a,c in p.items():
        for b,d in q.items():
            m=tuple(sorted(a+b))
            r[m]=r.get(m,Q(0))+c*d
    return {m:c for m,c in r.items() if c}


def power(p,k):
    r={():Q(1)}
    for _ in range(k): r=mul(r,p)
    return r


def var(i): return {(i,):Q(1)}
def const(c): return {():Q(c)} if c else {}
def norm(p): return sum(map(abs,p.values()),Q(0))
def sqsum(indices): return add(*(power(var(i),2) for i in indices))
def ev(p,x): return sum((a*prod(x[i] for i in m) for m,a in p.items()),Q(0))
def deriv(p,i):
    r={}
    for m,a in p.items():
        k=m.count(i)
        if k:
            j=m.index(i); r[m[:j]+m[j+1:]]=a*k
    return r


def compile_game(data, anchored=True):
    n=int(data['n']); equations=data['equations']; s=len(equations)
    eps=Q(data.get('epsilon','1/2')); eta=Q(data.get('eta','1/8'))
    assert n>=1 and s>=1 and 0<eps<=1 and 0<eta<=Q(1,4)
    BETA,T=0,1
    h=list(range(2,2+n)); w=list(range(2+n,6+n)); z=6+n
    c=list(range(7+n,11+n)); d=n+11
    L=[]
    for eq in equations:
        p={}
        for coefficient,inds in eq:
            assert len(inds)<=2 and all(0<=j<n for j in inds)
            mon=tuple(sorted([T]*(2-len(inds))+[h[j] for j in inds]))
            p=add(p,{mon:Q(coefficient)})
        L.append(p)
    L.extend([
        mul(var(BETA),add(scale(var(BETA),2),const(-1))),
        add(var(T),scale(sqsum(h+w),-1)),
        add(scale(var(T),2),scale(power(var(z),2),2),scale(var(BETA),-2)),
    ])
    for j,i in enumerate(c):
        L.append(mul(add(const(1),scale(var(BETA),-2)),add(var(i),const(-int(j==0)))))
    if not anchored: L.append(add(scale(var(BETA),2),const(-1)))
    m=len(L); N=d+2*(m+1)+1; delta=eps/(4*N*N); r=delta/4
    lam0=delta/(10*(d+1)); scales=[lam0]
    qs=[scale(add(sqsum(range(d)),const(-r*r)),lam0)]
    for l in L:
        raw={mon:a/r**len(mon) for mon,a in l.items()}
        lam=lam0*r*r/(10*m*max(Q(1),norm(raw)))
        scales.append(lam); qs.append(scale(raw,lam))
    aidx=list(range(d,d+m+1)); bidx=list(range(d+m+1,N-1))
    W={}
    for ai,bi,q in zip(aidx,bidx,qs):
        a,b=var(ai),var(bi)
        W=add(W,scale(power(a,2),Q(-1,2)),scale(power(a,4),Q(-1,4)),
              mul(add(a,const(-16)),power(b,2)),scale(power(add(b,scale(q,-1)),2),-1))
    # Coefficient-sum bound after homogenization: ||p_i-H/N||_1 <= 2,
    # and ||H||_1 = N. This avoids expanding all N^4 payoff entries.
    B=max(Q(1),sum(abs(coef)*2**len(mon)*N**(4-len(mon)) for mon,coef in W.items()))
    anchor=[Q(0)]*d; anchor[c[0]]=Q(1)
    # Pairs denote a+b*sqrt(2) for the coefficient-independent real witness.
    real=[(Q(0),Q(0)) for _ in range(d)]
    real[BETA]=(Q(1,2),Q(0)); real[z]=(Q(0),Q(1,2)); real[c[0]]=(Q(1,2),Q(0))
    return dict(n=n,s=s,N=N,d=d,m=m,epsilon=eps,eta=eta,delta=delta,r=r,lam0=lam0,
                scales=scales,L=L,qs=qs,W=W,B=B,anchor=anchor if anchored else None,
                real=real,h=h,w=w,z=z,c=c,aidx=aidx,bidx=bidx,anchored=anchored)


def affine_lift(g,X): return [g['r']*v for v in X]+[Q(0)]*(2*(g['m']+1))
def simplex_lift(g,X):
    xi=affine_lift(g,X); c=Q(1,g['N'])
    return [c+v for v in xi]+[c-sum(xi)]


def homogenized(g,p):
    H=sum(p); xi=[v-H/g['N'] for v in p[:-1]]
    return sum((a*prod(xi[i] for i in mon)*H**(4-len(mon)) for mon,a in g['W'].items()),Q(0))


def payoff(g,profile):
    assert len(profile)==4 and all(0<=i<g['N'] for i in profile)
    total=Q(0)
    for k in range(5):
        for S in combinations(range(4),k):
            p=[Q(0)]*g['N']
            for j in S: p[profile[j]]+=1
            total+=(-1)**(4-k)*homogenized(g,p)
    return Q(1,2)+g['eta']*total/(factorial(4)*g['B'])


def to_json(g):
    def ser(x):
        if isinstance(x,Q): return str(x)
        if isinstance(x,dict):
            if x and all(isinstance(k,tuple) for k in x):
                return [[str(v),list(k)] for k,v in sorted(x.items())]
            if not x: return []
            return {k:ser(v) for k,v in x.items()}
        if isinstance(x,(list,tuple)): return [ser(v) for v in x]
        return x
    return ser(g)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input'); p.add_argument('--output',required=True); p.add_argument('--unanchored',action='store_true')
    args=p.parse_args()
    with open(args.input) as f: g=compile_game(json.load(f),not args.unanchored)
    with open(args.output,'w') as f: json.dump(to_json(g),f,indent=2)
    print(f"Compiled {g['N']}-action game with {len(g['W'])} affine monomials.")

if __name__=='__main__': main()
