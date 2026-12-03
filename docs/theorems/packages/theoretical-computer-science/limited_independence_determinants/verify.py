#!/usr/bin/env python3
"""Exact finite tests; no external packages and no assumed circuit lower bounds."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations, permutations
import json
import math
import random

checks = Counter()

def check(name, condition):
    assert condition, name
    checks[name] += 1

def blocks(n, r, edges):
    return [tuple([a*n+i for a in range(r-1)] + [(r-1)*n+j])
            for i,j in edges]

def subsets(s):
    s = tuple(s)
    for k in range(len(s)+1):
        yield from combinations(s,k)

def partition(n, edges, weights):
    """Exact partition function via DP, distinct from sign expectation."""
    adj = [[] for _ in range(n)]
    for (i,j), w in zip(edges, weights):
        if w:
            adj[i].append((j,w))
    dp = {0: Q(1)}
    for row in adj:
        nxt = defaultdict(Q, dp)
        for mask,v in dp.items():
            for j,w in row:
                if not (mask>>j)&1:
                    nxt[mask | (1<<j)] += v*w
        dp = nxt
    return sum(dp.values(), Q(0))

def parity_moments():
    for r in range(2,8):
        for p in (Q(0),Q(1,2),Q(1),Q(-1,2)):
            signs = list(product((-1,1), repeat=r))
            probs = [(1+p*math.prod(z))/2**r for z in signs]
            check('block probability normalization',sum(probs)==1 and min(probs)>=0)
            for T in subsets(range(r)):
                got = sum(w*math.prod(z[i] for i in T) for z,w in zip(signs,probs))
                want = 1 if not T else p if len(T)==r else 0
                check('all parity moments',got==want)
                if len(T)<r:
                    marg=defaultdict(Q)
                    for z,w in zip(signs,probs):
                        marg[tuple(z[i] for i in T)] += w
                    check('all proper block marginals',len(marg)==2**len(T) and set(marg.values())=={Q(1,2**len(T))})

def enumerate_minors(n,r,edges,twop):
    """Enumerate every parity sign configuration; integrate dummy means exactly.
    Each probability is (2+twop_e*parity)/2^(r+1). Dummies occur linearly
    in each diagonal factor and are independent, so their conditional mean is 0.
    """
    N=n*r; H=blocks(n,r,edges); m=len(edges)
    accum=[0]*(1<<N)
    for flat in product((-1,1), repeat=r*m):
        wt=1; diag=[12]*N
        for e,h in enumerate(H):
            signs=flat[e*r:(e+1)*r]
            wt *= 2+twop[e]*math.prod(signs)
            if not wt: break
            for v,s in zip(h,signs): diag[v]+=s
        if not wt: continue
        values=[1]*(1<<N)
        for mask in range(1,1<<N):
            bit=mask&-mask
            values[mask]=values[mask^bit]*diag[bit.bit_length()-1]
        for mask,v in enumerate(values): accum[mask]+=wt*v
    denom=2**((r+1)*m)
    for mask,num in enumerate(accum):
        expected=Q(num,denom*12**mask.bit_count())
        active=[Q(b,2*12**r) if all((mask>>v)&1 for v in h) else Q(0)
                for h,b in zip(H,twop)]
        check('all principal minors by outcome enumeration',expected==partition(n,edges,active))
        if mask.bit_count()<r:
            check('low-order minor expectation 1',expected==1)
    full=Q(accum[-1],denom*12**N)
    check('constant answer relative error',0<=1-1/full<=Q(3*n,12**r))

def padded_coordinate_laws():
    # A single r=3 block, two dummy bits per coordinate: enumerate all 9 signs.
    r=3
    for b in (0,1,2):
        outcomes=[]
        for z in product((-1,1),repeat=9):
            w=Q(2+b*math.prod(z[:3]),2**10)
            d=tuple(z[i]+z[3+2*i]+z[4+2*i] for i in range(3))
            outcomes.append((d,w))
        check('padded total probability',sum(w for d,w in outcomes)==1)
        base={-3:Q(1,8),-1:Q(3,8),1:Q(3,8),3:Q(1,8)}
        for T in subsets(range(r)):
            marg=defaultdict(Q)
            for d,w in outcomes: marg[tuple(d[i] for i in T)]+=w
            if len(T)<r:
                for z in product(base,repeat=len(T)):
                    check('padded coordinate joint law',marg[z]==math.prod(base[x] for x in z))
        f=sum(w*math.prod(1+Q(t,12) for t in d) for d,w in outcomes)
        check('padded full expected determinant',f==1+Q(b,2*12**r))

def split_graph(h,A):
    # assign vertices explicitly by side; keep potential edges even when inactive
    L=[]; R=[]; ed=[]
    def vertex(side,name):
        V=(L,R)[side]; V.append(name); return len(V)-1
    ports={}
    for side in (0,1):
        for i in range(h):
            ps=[vertex(side,(side,i,'p',j)) for j in range(h)]
            vs=[vertex(1-side,(side,i,'v',j)) for j in range(h-1)]
            ports[side,i]=ps
            for j,v in enumerate(vs):
                for u in (ps[j],ps[j+1]):
                    ed.append(((u,v) if side==0 else (v,u),1))
    for i in range(h):
        for j in range(h): ed.append(((ports[0,i][j],ports[1,j][i]),A[i][j]))
    return len(L),len(R),ed

def permanent(A):
    n=len(A)
    return sum(math.prod(A[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))

def split_coeffs(n,ed):
    adj=[[] for _ in range(n)]
    for (i,j),a in ed:
        if a: adj[i].append(j)
    dp={0:1}
    for row in adj:
        nxt=defaultdict(int,dp)
        for mask,c in dp.items():
            for j in row:
                if not mask&(1<<j): nxt[mask|(1<<j)] += c
        dp=nxt
    coeff=[0]*(n+1)
    for mask,c in dp.items(): coeff[mask.bit_count()]+=c
    return coeff

def split_permanent(n,ed):
    adj=[[] for _ in range(n)]
    for (i,j),a in ed:
        if a: adj[i].append(j)
    adj.sort(key=len)
    @lru_cache(None)
    def pm(i,mask):
        if i==n:return 1
        return sum(pm(i+1,mask|(1<<j)) for j in adj[i] if not mask&(1<<j))
    return pm(0,0)

def gadget_and_radix():
    rng=random.Random(20261202)
    for h in (1,2,3):
        for flat in product((0,1),repeat=h*h):
            A=[flat[i*h:(i+1)*h] for i in range(h)]
            n,nr,ed=split_graph(h,A)
            check('split side size',n==nr==2*h*h-h)
            degL=Counter(i for (i,j),a in ed);degR=Counter(j for (i,j),a in ed)
            check('split maximum degree',max([0,*degL.values(),*degR.values()])<=3)
            target=permanent(A)
            check('split perfect matching bijection count',split_permanent(n,ed)==target)
            if h<=2 or rng.random()<0.025 or all(flat):
                c=split_coeffs(n,ed);r=max(2,n);B=2*12**r
                check('matching digit bound',max(c)<=4**n<B)
                f=sum(Q(v,B**j) for j,v in enumerate(c))
                T=B**n*f
                check('single-call radix decoding',T.denominator==1 and T.numerator%B==target)
                # Test positive and negative error near allowed tolerance.
                for sign in (-1,1):
                    fhat=f*(1+Q(sign,4*B**n))
                    # nearest integer, exact
                    rounded=(B**n*fhat+Q(1,2)).__floor__()
                    check('precision decoder',rounded==T and rounded%B==target)

def approx_test():
    rng=random.Random(12)
    for n in (2,3,4,5):
        edges=[(i,j) for i in range(n) for j in range(n) if (j-i)%n<3]
        for r in (2,3,5):
            for rep in range(4):
                weights=[Q(rng.randrange(3),2*12**r) for _ in edges]
                F=partition(n,edges,weights);rho=Q(3,12**r)
                adj=[[] for _ in range(2*n)]
                for (i,j),w in zip(edges,weights):
                    adj[i].append((n+j,w));adj[n+j].append((i,w))
                def ratio(mask,v,d):
                    if d==0:return Q(1)
                    rest=mask^(1<<v)
                    return 1+sum(w/ratio(rest,u,d-1) for u,w in adj[v] if rest&(1<<u))
                for eps in (Q(1,10),Q(1,1000),Q(1,10**8)):
                    d=0
                    while 2*n*rho**(d+1)>eps/2:d+=1
                    mask=(1<<(2*n))-1; ans=Q(1)
                    for v in range(2*n):
                        ans*=ratio(mask,v,d);mask^=1<<v
                    check('deletion approximation relative error',abs(ans/F-1)<=eps)

def main():
    parity_moments();padded_coordinate_laws()
    for n,r,edges,p in [
        (1,2,[(0,0)],[1]),(1,4,[(0,0)],[2]),
        (2,2,[(0,0),(0,1),(1,0),(1,1)],[0,1,2,1]),
        (2,3,[(0,0),(0,1),(1,0),(1,1)],[1,2,1,0]),
        (2,4,[(0,0),(0,1),(1,1)],[1,1,2]),
        (3,2,[(0,0),(0,1),(1,1),(2,2)],[1,2,0,1])]:
        enumerate_minors(n,r,edges,p)
    gadget_and_radix();approx_test()
    print(json.dumps({'status':'PASS','assertions':sum(checks.values()),'breakdown':dict(sorted(checks.items())),
        'scope':'exact finite regression checks; not a proof of asymptotic bounds or a Lean formalization'},indent=2))
if __name__=='__main__':main()
