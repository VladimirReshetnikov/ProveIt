#!/usr/bin/env python3
"""Exact rational profile and small integer contraction checks (no fast MM backend)."""
from fractions import Fraction as Q
from itertools import product, permutations
from random import Random
from math import prod


def omega(a,b,c):
    x,y,z=sorted(map(Q,(a,b,c)),reverse=True)
    return x+y+(max(Q(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)


def half(q,p):
    if len(q)==1: return Q(0)
    m=q[-1]
    return max(omega(p,q[0],m), *(omega(min(p,m),x,y) for x,y in zip(q,q[1:])))


def lower(paths):
    mins=list(map(min,paths)); A=sum(mins)
    L=max(sum(q[0] for q in paths),sum(q[-1] for q in paths),
          max((x+y for q in paths for x,y in zip(q,q[1:])),default=Q(0)))
    cyc=[]
    for q,m in zip(paths,mins):
        if len(q)==1: cyc.append(Q(0)); continue
        p=A-m; d=min(p,m); w=[p]+list(q)
        cyc.append(max(omega(d,x,y) for x,y in zip(w,w[1:]+w[:1])))
    return L,max([L]+cyc),cyc


def split(paths,ks=None):
    if ks is None: ks=[q.index(min(q)) for q in paths]
    return ([q[:k+1] for q,k in zip(paths,ks)], [q[k:][::-1] for q,k in zip(paths,ks)])


def schedule(halves,order=None):
    a=[q[0] for q in halves]; m=[q[-1] for q in halves]; T=sum(a)
    todo=list(range(len(a))); costs=[]; chosen=[]
    while todo:
        i=min(todo,key=lambda j:(half(halves[j],T-a[j]),j)) if order is None else order[len(chosen)]
        costs.append(half(halves[i],T-a[i])); chosen.append(i)
        T-=a[i]-m[i]; todo.remove(i)
    return max(costs,default=Q(0)),chosen


def severe(q,p):
    a,m=q[0],q[-1]
    return a>m and m*(a+p)<=a*p


def verify_profiles():
    rng=Random(20261202); profiles=0; schedules=0; severe_cases=0; one_cases=0
    for t in range(500):
        r=rng.randrange(2,6)
        paths=[[Q(rng.randrange(1,10),3) for _ in range(rng.randrange(1,6))] for _ in range(r)]
        if t%4==0: # force at most one nonminimal endpoint at either hub
            u,v=rng.randrange(r),rng.randrange(r)
            for i,q in enumerate(paths):
                if len(q)==1: continue
                m=min(q)
                if i!=u: q[0]=m
                if i!=v: q[-1]=m
        if t%4==1: # many severe endpoints, with moderate exceptions allowed
            for i,q in enumerate(paths):
                if len(q)>=2: q[:]=[Q(4),Q(1),Q(4)]
                else: q[0]=Q(1)
        L,B,cyc=lower(paths); mins=[min(q) for q in paths]; A=sum(mins)
        ks=[rng.choice([j for j,x in enumerate(q) if x==min(q)]) for q in paths]
        hh=split(paths,ks); U=max([L]+[schedule(h)[0] for h in hh]); gaps=[]
        assert B<=U<=Q(9,8)*L
        for h in hh:
            best,_=schedule(h)
            brute=min(schedule(h,p)[0] for p in permutations(range(r)))
            assert best==brute
            schedules+=1
            d=[q[0]-q[-1] for q in h]; gaps.append(sum(d)-max(d))
        assert U<=B+max(gaps)
        for i,(l,rh) in enumerate(zip(*hh)):
            assert max(half(l,A-mins[i]),half(rh,A-mins[i]))==cyc[i]
        if all(sum(q[0]>q[-1] for q in h)<=1 for h in hh):
            assert U==B; one_cases+=1
        if all(sum(q[0]>q[-1] and not severe(q,A-q[-1]) for q in h)<=1 for h in hh):
            assert U==B; severe_cases+=1
        profiles+=1
    print(f'Rational profiles: {profiles}; exhaustive schedule comparisons: {schedules}; one-exception cases: {one_cases}; harmonic cases: {severe_cases}.')
    for r in range(3,10):
        for j in range(1,21):
            t=Q(j,20); p=[[Q(1),t,Q(1)]]+[[Q(1)] for _ in range(r-1)]
            L,B,_=lower(p); U=max([L]+[schedule(h)[0] for h in split(p)])
            expected=Q(r)+max(Q(0),r*t-(r-1))**2/(4*(r-1)*t)
            assert B==U==expected
    print('Explicit phase law: 140 exact rational checks.')
    p=[[Q(1),Q(9,10)]]*3
    L,B,_=lower(p); U=max([L]+[schedule(h)[0] for h in split(p)])
    assert L==B==3 and U==Q(2209,720)
    print(f'Unclosed example: lower={B}; serial upper={U} ({float(U):.8f}).')


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def mode(tensor,shape,i,mat):
    # mat is shape[i] by new dimension
    new=list(shape); new[i]=len(mat[0]); out={}
    for y in product(*(range(d) for d in new)):
        out[y]=sum(tensor[y[:i]+(x,)+y[i+1:]]*mat[x][y[i]] for x in range(shape[i]))
    return out,new


def brute(paths,mats,A,B):
    # independent sum over all original edge labels
    z=0
    for indices in product(*(list(product(*(range(d) for d in q))) for q in paths)):
        v=A[tuple(x[0] for x in indices)]*B[tuple(x[-1] for x in indices)]
        for idx,ms in zip(indices,mats):
            for j,M in enumerate(ms): v*=M[idx[j]][idx[j+1]]
        z+=v
    return z


def compressed(paths,mats,A,B,ks):
    left,right=split(paths,ks)
    # Use integer dimensions only for identity checks; exponent choices not needed.
    for side,hs in enumerate((left,right)):
        T=A if side==0 else B; sh=[q[0] for q in hs]
        for i,q in enumerate(hs):
            k=ks[i]
            ms=mats[i][:k] if side==0 else [list(map(list,zip(*M))) for M in mats[i][k:][::-1]]
            assert len(ms)==len(q)-1
            if not ms: continue
            if (i+side)%2: # precompute from bottleneck end
                M=ms[-1]
                for P in ms[-2::-1]: M=mm(P,M)
                T,sh=mode(T,sh,i,M)
            else: # apply factors individually
                for M in ms: T,sh=mode(T,sh,i,M)
        if side==0: AA=T
        else: BB=T
    return sum(AA[x]*BB[x] for x in AA)


def verify_contractions():
    rng=Random(61003); cases=0
    for _ in range(120):
        paths=[[rng.randint(1,3) for _ in range(rng.randint(1,4))] for _ in range(rng.randint(2,4))]
        if prod(d for q in paths for d in q)>100000: continue
        mats=[[[[rng.randint(-2,2) for _ in range(y)] for _ in range(x)] for x,y in zip(q,q[1:])] for q in paths]
        A={a:rng.randint(-2,2) for a in product(*(range(q[0]) for q in paths))}
        B={a:rng.randint(-2,2) for a in product(*(range(q[-1]) for q in paths))}
        ks=[rng.choice([i for i,x in enumerate(q) if x==min(q)]) for q in paths]
        assert brute(paths,mats,A,B)==compressed(paths,mats,A,B,ks)
        cases+=1
    print(f'Independent edge-label enumeration vs split-mode contraction: {cases} signed integer cases.')

if __name__=='__main__':
    verify_profiles(); verify_contractions(); print('PASS (finite reductions and exponent identities, not upstream fast algorithms).')
