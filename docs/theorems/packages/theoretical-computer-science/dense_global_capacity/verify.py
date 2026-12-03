#!/usr/bin/env python3
"""Exact finite regression checks; no fast upstream contraction implementation."""
from itertools import product
from math import comb, factorial, prod
from collections import Counter
from functools import lru_cache
import random, json

@lru_cache(None)
def compositions(n,z):
    if n==0: return ((),) if z==0 else ()
    return tuple((v,)+tail for v in range(z+1) for tail in compositions(n-1,z-v))

def block(items,weights,B):
    out=[]; current=[]; w=0
    for i in items:
        if current and w+weights[i]>B:
            out.append(current); current=[]; w=0
        current.append(i); w+=weights[i]
    if current: out.append(current)
    return out

def raw(A,cap,lo,hi):
    m=len(lo)
    U=[min(hi[j],*(cap[i]//A[i][j] for i in range(len(A)) if A[i][j])) for j in range(m)]
    return list(product(*(range(lo[j],U[j]+1) for j in range(m))))

def feasible(A,allowed,x):
    return all(sum(a*b for a,b in zip(row,x)) in s for row,s in zip(A,allowed))

def compiler(A,cap,allowed,lo,hi,B,moduli,feature):
    """Slow exact block contraction with a product-of-cyclic-groups summary.
    Enumerate a superset of relevant metadata from raw candidates rather than
    implementing the paper's exponential metadata traversal. No feasibility
    filtering is used to generate candidate records. Decode padded rank ports,
    sum local choices, combine summary distributions by a binary tree.
    """
    r,m=len(A),len(lo); K=sum(cap)
    support=[sum(A[i][j]>0 for i in range(r)) for j in range(m)]
    hc=[j for j in range(m) if support[j]>B]; lc=[j for j in range(m) if j not in hc]
    hr=[i for i in range(r) if cap[i]>B]; lr=[i for i in range(r) if i not in hr]
    R=block(lr,cap,B); C=block(lc,support,B)
    pools=[[(i,j) for i in rows for j in cols if A[i][j]] for rows in R for cols in C]
    def meta(x):
        return (tuple(x[j] for j in hc),tuple(sum(x[j] for i,j in E) for E in pools),
                tuple(sum(A[i][j]*x[j] for j in cols) for i in hr for cols in C))
    X=raw(A,cap,lo,hi); records=set(map(meta,X)); zero=tuple(0 for q in moduli)
    def op(a,b): return tuple((x+y)%q for x,y,q in zip(a,b,moduli))
    def summary(js,xs):
        ans=zero
        for j,t in zip(js,xs): ans=op(ans,feature(j,t))
        return ans
    def combine(a,b):
        out=Counter()
        for x,n in a.items():
            for y,k in b.items(): out[op(x,y)]+=n*k
        return out
    def tree(leaves):
        if not leaves: return Counter({zero:1})
        if len(leaves)==1: return leaves[0]
        mid=len(leaves)//2
        return combine(tree(leaves[:mid]),tree(leaves[mid:]))
    total=Counter(); visits=0; invalid=0
    # Local intervals independently derived from raw bounds (may include all raw choices).
    local=[sorted({tuple(x[j] for j in cols) for x in X}) for cols in C]
    for fixed,z,d in records:
        if sum(z)>K or any(sum(z[u*len(C):(u+1)*len(C)])>sum(cap[i] for i in rows) for u,rows in enumerate(R)): continue
        h=[sum(A[i][j]*v for j,v in zip(hc,fixed)) for i in range(r)]
        if any(h[i]>cap[i] for i in range(r)): continue
        if any(h[i]+sum(d[k*len(C):(k+1)*len(C)]) not in allowed[i] for k,i in enumerate(hr)): continue
        tables=[compositions(len(E),v) for E,v in zip(pools,z)]
        assert all(tables)
        domains=[range(1<<(len(t)-1).bit_length()) for t in tables]
        for ranks in product(*domains):
            if any(k>=len(t) for k,t in zip(ranks,tables)):
                invalid+=1; continue
            vals={ij:v for E,t,k in zip(pools,tables,ranks) for ij,v in zip(E,t[k])}
            if any(h[i]+sum(A[i][j]*vals[i,j] for j in lc if A[i][j]) not in allowed[i] for i in lr): continue
            leaves=[]
            for v,cols in enumerate(C):
                cnt=Counter()
                for xx in local[v]:
                    if any(vals[i,j]!=t for j,t in zip(cols,xx) for i in lr if A[i][j]): continue
                    if any(sum(A[i][j]*t for j,t in zip(cols,xx))!=d[k*len(C)+v] for k,i in enumerate(hr)): continue
                    cnt[summary(cols,xx)]+=1
                leaves.append(cnt)
            total.update(combine(Counter({summary(hc,fixed):1}),tree(leaves)))
            visits+=1
    expected=Counter(summary(range(m),x) for x in X if feasible(A,allowed,x))
    assert total==expected,(A,cap,allowed,B,total,expected)
    return len(records),visits,invalid,bool(hc),bool(hr)

def finite_diff(zs,b,allowed,p0):
    """Compute exact allowed count using only modular weighted coefficients."""
    J=sum(b); p=p0+J; modulus=1<<p; ans=0; grids=0; wrapped=0
    for d in product(*(range(a+1) for a in b)):
        if any(v not in s for v,s in zip(d,allowed)): continue
        h=sum(d); raw_sum=0
        for v in product(*(range(a+1) for a in d)):
            w=prod(comb(a,k) for a,k in zip(d,v))*(-1)**(h-sum(v))
            # weighted coefficient of T^h, evaluated at the integer grid point
            val=sum(prod(pow(a,k,modulus) for a,k in zip(v,z)) for z in zs if sum(z)==h)%modulus
            raw_sum=(raw_sum+w*val)%modulus; grids+=1
        fac=prod(factorial(a) for a in d); e=(fac&-fac).bit_length()-1
        assert e<=J and raw_sum%(1<<e)==0
        n=(raw_sum//(1<<e))*pow(fac>>e,-1,1<<(p-e))%(1<<(p-e))
        true=zs.count(d); assert n==true
        if fac*true>=modulus: wrapped+=1
        ans+=n
    assert ans==sum(all(k in s for k,s in zip(z,allowed)) for z in zs)
    return grids,wrapped

def trim(a):
    while len(a)>1 and a[-1]==0: a.pop()
    return a

def divmonic(a,b):
    a=trim(list(a)); b=list(b); assert b[-1]==1
    out=[0]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b) and a!=[0]:
        k=len(a)-len(b); v=a[-1]; out[k]=v
        for i,w in enumerate(b): a[k+i]-=v*w
        trim(a)
    return trim(out),a

@lru_cache(None)
def cyclo(q):
    a=[-1]+[0]*(q-1)+[1]
    for d in range(1,q):
        if q%d==0:
            a,r=divmonic(a,cyclo(d)); assert r==[0]
    return tuple(a)

def character_filter(summaries,q,d):
    """Each input is a tuple of per-block summaries; fold actual block degrees."""
    G=list(product(range(q),repeat=d)); expected=Counter(tuple(sum(v[i] for v in row)%q for i in range(d)) for row in summaries)
    dot=lambda u,v:sum(a*b for a,b in zip(u,v))%q
    hist={}
    for u in G:
        coeff=Counter(sum(dot(u,v) for v in row) for row in summaries)
        p=1<<max(1,len(summaries).bit_length()+1)
        h=[0]*q
        for k,v in coeff.items(): h[k%q]+=v%p
        assert sum(h)==len(summaries)
        hist[u]=h
    for target in G:
        S=[0]*q
        for u,h in hist.items():
            shift=-dot(u,target)
            for i,v in enumerate(h): S[(i+shift)%q]+=v
        _,rem=divmonic(S,cyclo(q)); assert rem==[q**d*expected[target]],(q,d,target,rem)
    return len(G)

def main():
    rng=random.Random(20261202)
    checks=Counter()
    # Composition rank counts and padding; independent stars-and-bars formula.
    for n in range(1,6):
        for z in range(8):
            t=compositions(n,z); assert len(t)==comb(n+z-1,z) and len(set(t))==len(t)
            assert all(sum(x)==z for x in t); checks['composition_tables']+=1
    # Include explicit heavy row and column, and empty-light-side cases.
    cases=[([[1,1,0],[1,0,1],[0,1,0]],[3,1,1],1), ([[1,1,1]],[4],1),
           ([[1],[1],[1]],[1,1,1],1), ([[1,1,1],[0,1,1]],[2,2],2)]
    for _ in range(55):
        r=rng.randint(1,3); m=rng.randint(1,4)
        A=[[rng.randint(0,2) for j in range(m)] for i in range(r)]
        for j in range(m):
            if not any(row[j] for row in A): A[rng.randrange(r)][j]=1
        cases.append((A,[rng.randint(0,3) for i in range(r)],rng.randint(1,3)))
    for A,cap,B in cases:
        m=len(A[0]); allowed=[{v for v in range(c+1) if rng.random()<.8} for c in cap]
        lo=[rng.randrange(2) if rng.random()<.15 else 0 for _ in range(m)]; hi=[3]*m
        coeff=[[rng.randint(-6,6) for _ in range(2)] for _ in range(m)]
        feature=lambda j,t:((coeff[j][0]*t+1)%7,(coeff[j][1]*t*t-2)%9)
        n,v,i,hc,hr=compiler(A,cap,allowed,lo,hi,B,(7,9),feature)
        checks.update({'block_compiler_cases':1,'metadata_records':n,'valid_contraction_terms':v,'invalid_rank_encodings':i,'heavy_column_cases':int(hc),'heavy_row_cases':int(hr)})
        X=[x for x in raw(A,cap,lo,hi) if feasible(A,allowed,x)]
        b=(rng.randrange(5),rng.randrange(5)); f=[[rng.randrange(3) for _ in range(m)] for _ in b]
        zs=[tuple(sum(a*t for a,t in zip(row,x)) for row in f) for x in X]
        D=[{v for v in range(a+1) if rng.random()<.7} for a in b]
        grids,wrapped=finite_diff(zs,b,D,max(1,len(zs).bit_length()+1))
        checks.update({'difference_cases':1,'difference_grid_evaluations':grids,'factorial_wrap_cases':wrapped})
    # Explicit factorial wrap, large off-target exponent, and nonzero constants.
    g,w=finite_diff([(14,)]*9+[(1000000,)],(14,),[{14}],5)
    assert w>0; checks.update({'difference_cases':1,'difference_grid_evaluations':g,'factorial_wrap_cases':w})
    for q in (2,3,4,5,6,8,9,10,12):
        for d in (1,2):
            rows=[tuple(tuple(rng.randrange(q) for _ in range(d)) for _ in range(rng.randrange(1,5))) for _ in range(13)]
            checks['character_targets']+=character_filter(rows,q,d); checks['character_cases']+=1
    # Signed integer decoding and saturated sums, including very large capacities.
    for _ in range(150):
        x=[rng.randrange(5) for _ in range(4)]; K=sum(x); w=[rng.randint(-100,100) for _ in x]
        W=max(map(abs,w)); Q=2*K*W+1; v=sum(a*b for a,b in zip(x,w)); z=v%Q
        assert (z if z<=K*W else z-Q)==v
        b=rng.choice([0,1,8,10**80]); values=[rng.randrange(100) for _ in x]; s=0
        for a in values: s=min(b+1,s+min(b+1,a))
        assert s==min(b+1,sum(values)); checks['signed_saturation_cases']+=1
    print(json.dumps(dict(checks),indent=2,sort_keys=True)); print('All exact finite checks passed.')

if __name__=='__main__': main()
