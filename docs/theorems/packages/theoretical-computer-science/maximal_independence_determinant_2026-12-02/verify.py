#!/usr/bin/env python3
"""Independent, exact finite checks; Python 3.10+, standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import prod
import json
from pathlib import Path


def sign(b):
    return 1 if b else -1


def sample(seed, n, edges, enable, N, t):
    """Uniform bits, with p_e=enable_e/2. All seed fields are disjoint."""
    m = len(edges)
    assert len(seed) == N + 2*m + t
    x, y = seed[:m], seed[m:2*m]
    u = tuple(sign(b) for b in seed[2*m:2*m+N-1])
    dil = seed[2*m+N-1:2*m+N-1+t]
    fallback = sign(seed[-1])
    l = [0]*n; r = [0]*n
    for chosen, (i,j) in zip(x, edges):
        l[i] += chosen; r[j] += chosen
    v = all(a == 1 for a in l+r) and all(not a or (b and e) for a,b,e in zip(x,y,enable))
    B = 1 if v and all(dil) else fallback
    return u + (B * prod(u),)


def matchings(n, edges):
    """Enumerate perfect matchings as edge-index tuples, independently of sampler."""
    adj = [[] for _ in range(n)]
    for k,(i,j) in enumerate(edges): adj[i].append((j,k))
    def rec(i, used, acc):
        if i == n:
            yield tuple(acc); return
        for j,k in adj[i]:
            if j not in used:
                yield from rec(i+1, used | {j}, acc+[k])
    return list(rec(0,set(),[]))


def permanent(n,edges,p):
    return sum((prod(p[k] for k in Q) for Q in matchings(n,edges)), F(0))


def check_sampler(n,edges,enable,N,t):
    m=len(edges); s=N+2*m+t; denom=2**s
    counts=Counter(sample(u,n,edges,enable,N,t) for u in product((0,1),repeat=s))
    assert sum(counts.values())==denom and len(counts)==2**N
    beta=F(1,2**(t+m))*permanent(n,edges,[F(e,2) for e in enable])
    expected=F(0); tv=F(0); marginals=0
    for z,count in counts.items():
        p=F(count,denom)
        assert p == F(1,2**N)*(1+beta*prod(z))
        expected += p*prod(1+F(a,4) for a in z)
        tv += abs(p-F(1,2**N))/2
    assert tv==beta/2 and tv<=F(1,2**(t+1))
    assert expected==1+F(1,4**N)*beta
    for size in range(N):
        for S in combinations(range(N),size):
            hist=Counter()
            for z,count in counts.items(): hist[tuple(z[i] for i in S)] += count
            assert len(hist)==2**size and set(hist.values())=={denom//2**size}
            assert sum(F(count,denom)*prod(1+F(a,4) for a in key) for key,count in hist.items())==1
            marginals+=1
    return dict(n=n,edges=m,N=N,t=t,seeds=denom,proper_marginals=marginals,
                parity_bias=str(beta),determinant_expectation=str(expected),total_variation=str(tv))


def host(h):
    # Nodes with side labels and gadget-local names; ports on original side.
    vertices=[[],[]]; es=[]; ext={}
    for side in range(2):
        for i in range(h):
            for j in range(h): vertices[side].append((side,i,'p',j))
            for j in range(h-1): vertices[1-side].append((side,i,'s',j))
            for j in range(h-1):
                for port in (j,j+1):
                    a=(side,i,'p',port); b=(side,i,'s',j)
                    es.append((a,b) if side==0 else (b,a))
    for i in range(h):
        for j in range(h):
            ext[(i,j)]=len(es)
            es.append(((0,i,'p',j),(1,j,'p',i)))
    index=[{v:i for i,v in enumerate(vs)} for vs in vertices]
    edges=[(index[0][a],index[1][b]) for a,b in es]
    b=2*h*h-h
    assert len(vertices[0])==len(vertices[1])==b
    assert len(edges)==len(set(edges))==5*h*h-4*h
    for side in range(2): assert max(Counter(e[side] for e in edges).values())<=3
    return b,edges,ext


def check_host(h):
    b,edges,ext=host(h); m=len(edges); N=max(2,m)
    ms=matchings(b,edges)
    inv={k:ij for ij,k in ext.items()}
    # Verify individual matching bijection before considering weights.
    projections=[]
    for Q in ms:
        ij=sorted(inv[k] for k in Q if k in inv)
        assert len(ij)==h and [i for i,j in ij]==list(range(h))
        projections.append(tuple(j for i,j in ij))
    assert sorted(projections)==sorted(permutations(range(h)))
    cases=0
    for A in product((0,1),repeat=h*h):
        p=[F(1,2)]*m
        for (i,j),k in ext.items(): p[k]=F(A[i*h+j],2)
        raw=sum((prod(p[k] for k in Q) for Q in ms),F(0))
        per=sum(prod(A[i*h+j] for i,j in enumerate(pi)) for pi in permutations(range(h)))
        assert raw==F(per,2**b)
        value=1+F(1,2**(3*N+m))*raw
        gap=F(1,2**(3*N+m+b))
        assert (value-1)/gap==per and gap>=F(1,2**(5*N))
        for err in [-1,1]:
            approx=value*(1+err*F(1,2**(5*N+3)))
            assert round((approx-1)/gap)==per
        cases+=1
    return dict(order=h,side=b,edges=m,host_matchings=len(ms),binary_inputs=cases)


def check_weighted():
    edges=[(0,0),(0,1),(1,0),(1,1)]; m=len(edges)
    results=[]
    for p in [(F(1,3),F(2,5),F(3,7),F(4,9)),(F(0),F(1),F(2,3),F(3,4))]:
        a=F(0)
        # Independently enumerate both sets of random bits, not just matching terms.
        for x in product((0,1),repeat=m):
            for y in product((0,1),repeat=m):
                l=[0,0];r=[0,0]
                for z,(i,j) in zip(x,edges):l[i]+=z;r[j]+=z
                if l==r==[1,1] and all(not u or v for u,v in zip(x,y)):
                    a+=F(1,2**m)*prod(q if v else 1-q for q,v in zip(p,y))
        assert a==F(1,2**m)*permanent(2,edges,p)
        results.append(dict(weights=list(map(str,p)),acceptance=str(a)))
    return results


def check_explicit_blocks():
    # Several blocks, one overlapping pair and one block with repeated coordinate.
    # Sign label -> coordinate. Two selected blocks may not share a coordinate.
    N=4; blocks=[(0,1),(2,3),(4,5),(6,7)]
    coords=[0,1,1,2,2,3,0,0]
    biases=[F(1,3),F(-1,2),F(2,5),F(3,7)]
    c=[F(i+1,20) for i in range(8)]; d=[F(2),F(0),F(3),F(4)]
    brute=F(0)
    for z in product((-1,1),repeat=8):
        probability=prod((1+b*prod(z[a] for a in block))/2**len(block) for b,block in zip(biases,blocks))
        brute+=probability*prod(d[i]+sum(c[a]*z[a] for a in range(8) if coords[a]==i) for i in range(N))
    calculated=F(0)
    for length in range(3):
        for J in combinations(range(len(blocks)),length):
            labels=[a for j in J for a in blocks[j]]
            used=[coords[a] for a in labels]
            if len(set(used))!=len(used):continue
            calculated+=prod(biases[j] for j in J)*prod(c[a] for a in labels)*prod(d[i] for i in range(N) if i not in used)
    assert brute==calculated
    return dict(N=N,blocks=len(blocks),exact_expectation=str(brute))


if __name__=='__main__':
    report={
        'sampler_checks':[
            check_sampler(1,[(0,0)],[1],2,2),
            check_sampler(1,[(0,0)],[0],3,1),
            check_sampler(2,[(0,0),(1,1)],[1,1],3,2),
            check_sampler(2,[(0,0),(0,1),(1,0),(1,1)],[1,1,1,1],4,4),
            check_sampler(2,[(0,0),(0,1),(1,0),(1,1)],[1,0,1,1],4,2),
        ],
        'fixed_host_checks':[check_host(h) for h in (1,2,3)],
        'weighted_checks':check_weighted(),
        'explicit_block_check':check_explicit_blocks(),
        'scope':'Exact finite regression checks; not a verification of the imported circuit lower bound.'}
    print(json.dumps(report,indent=2))
    Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')
