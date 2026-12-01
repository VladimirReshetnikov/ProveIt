#!/usr/bin/env python3
"""Independent enumeration of small flats and constrained flags."""
import json, random, time
from collections import Counter
from functools import lru_cache
from census import *


def subspaces(n):
    levels=[{frozenset([0])}]
    for k in range(n):
        nxt=set()
        for U in levels[-1]:
            for x in range(1<<n):
                if x not in U:nxt.add(U|frozenset(v^x for v in U))
        levels.append(nxt)
    return levels


def flats(n,affine):
    levels=subspaces(n)
    if affine:
        return [{frozenset(v^x for v in U) for U in lev for x in range(1<<n)} for lev in levels]
    return levels


def brute(F,f,lev):
    return {k:dict(sorted(Counter(sum(F.value(x,f) for x in U) for U in us).items())) for k,us in enumerate(lev)}


def brute_flags(F,f,lev,allowed):
    @lru_cache(None)
    def go(k,U):
        if k in allowed and sum(F.value(x,f) for x in U) not in allowed[k]:return 0
        return 1 if k==0 else sum(go(k-1,W) for W in lev[k-1] if W<=U)
    return go(F.n,frozenset(range(1<<F.n)))


def pure_cubic_closed(n,k,affine=False):
    out=Counter(); a=n-3
    for j in range(4):
        if not 0<=k-j<=a:continue
        lifts=gauss_binom(a,k-j)*(1<<(j*(a-k+j)))
        allw=gauss_binom(3,j)
        if affine:
            # Among affine translates of a U, 2^(a-k+j) meet the fiber of 111.
            # Actually there are 2^(a-(k-j)) distinct cosets of U meeting the fiber.
            yes=allw*lifts*(1<<(a-k+j)); total=allw*lifts*(1<<(n-k))
        else:
            yes=gauss_binom(2,j-1)*lifts;total=allw*lifts
        if yes:out[1<<(k-j)]+=yes
        if total>yes:out[0]+=total-yes
    return dict(sorted(out.items()))


def main():
    rng=random.Random(20261201); ntests=0; ftests=0; start=time.monotonic()
    for n in range(0,6):
        levs=[flats(n,a) for a in [False,True]]
        for trial in range(7):
            t=3 if trial%2 else 2;f=tuple(rng.randrange(2) for _ in range(1<<t))
            F=Form(n,rng.randrange(1<<n),[(i,j) for i in range(n) for j in range(i+1,n) if rng.randrange(2)], [rng.randrange(1<<t) for _ in range(n)],rng.randrange(2),rng.randrange(1<<t))
            for a,lev in zip([False,True],levs):
                h,_=census(F,f,a); bh=brute(F,f,lev);assert h==bh,(n,a,h,bh);ntests+=1
                allowed={k:{w for w in bh[k] if rng.randrange(2)} for k in range(n+1) if rng.randrange(2)}
                assert constrained_flags(F,f,allowed,a)==brute_flags(F,f,lev,allowed);ftests+=1
        transitions.cache_clear()
        print("small dimension",n,"passed",flush=True)
    F=Form(6,0b001111,[(0,1),(2,3)],[1,2,4,3,5,0]);f=(0,0,0,0,0,0,0,1)
    for a in [False,True]:
        h,_=census(F,f,a);assert h==brute(F,f,flats(6,a));ntests+=1
    transitions.cache_clear()
    print("dense n=6 passed",flush=True)
    large={}
    for n in [3,8,16,32,64]:
        F=Form(n,0,[],[1,2,4]+[0]*(n-3))
        for a in [False,True]:
            h,s=census(F,f,a);assert all(h[k]==pure_cubic_closed(n,k,a) for k in h)
            if n==64:
                large['affine' if a else 'linear']={'max_states_per_level':max(s.values()),'middle_dimension':32,'histogram':h[32],'total':sum(h[32].values())}
        transitions.cache_clear()
        print("pure cubic dimension",n,"passed",flush=True)
    F=Form(6,0,[(3,4)],[1,2,4]+[0]*3)
    example={}
    for a in [False,True]:
        h,s=census(F,f,a);assert h==brute(F,f,flats(6,a));example['affine' if a else 'linear']={'n':6,'k':3,'histogram':h[3],'max_states_per_level':max(s.values())}
    out={'small_histogram_comparisons':ntests,'small_constrained_flag_comparisons':ftests,'pure_cubic_closed_formula_dimensions':[3,8,16,32,64],'large_pure_cubic':large,'mixed_example':example,'runtime_seconds':round(time.monotonic()-start,3),'scope':'Finite tests only; no arithmetic rank or formal proof verification.'}
    print(json.dumps(out,indent=2));open('verification_rerun.json','w').write(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':main()
