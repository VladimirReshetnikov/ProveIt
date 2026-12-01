#!/usr/bin/env python3
"""Finite witness search and elementary checks, not an asymptotic proof."""
from math import isqrt
from itertools import combinations
from pathlib import Path
import json

def sieve(n):
    s = bytearray(b'\1') * (n+1); s[:2] = b'\0\0'
    for p in range(2, isqrt(n)+1):
        if s[p]: s[p*p:n+1:p] = b'\0'*((n-p*p)//p+1)
    return s

def bit_indices(mask):
    data = mask.to_bytes((mask.bit_length()+7)//8, 'little')
    for off in range(0,len(data),8):
        v = int.from_bytes(data[off:off+8], 'little')
        while v:
            low = v & -v; yield 8*off+low.bit_length()-1; v ^= low

def subset_sums(ds):
    s={0}
    for d in ds:
        t={x+d for x in s}
        if s & t: return None
        s |= t
    return s

def find_ap(mask,width,k):
    xs=list(bit_indices(mask)); aset=set(xs)
    for i,a in enumerate(xs):
        for b in xs[i+1:]:
            d=b-a
            if d<=width: continue
            if a+(k-1)*d>xs[-1]: break
            if all(a+j*d in aset for j in range(2,k)): return a,d
    return None

def search(s,lo,hi,q,residues,r,k=3,beam=12):
    buf=bytearray((hi+8)//8)
    for p in range(lo,hi+1):
        if s[p] and p%q in residues: buf[p//8] |= 1<<(p%8)
    states=[(int.from_bytes(buf,'little'),())]
    shifts=[(p,(p-1)**2) for p in range(2,min(isqrt((hi-lo)//2)+2,450)) if s[p] and (p-1)**2%q==0]
    for j in range(r):
        nxt=[]
        for b,ps in states:
            ss=subset_sums([(p-1)**2 for p in ps]); forb={x-y for x in ss for y in ss if x>y}
            for p,d in shifts:
                if (ps and p<=ps[-1]) or d in forb: continue
                bb=b & (b>>d)
                if bb.bit_count()>=k: nxt.append((bb,ps+(p,)))
        nxt.sort(key=lambda z:z[0].bit_count(),reverse=True); states=nxt[:beam]
    for b,ps in states:
        ds=[(p-1)**2 for p in ps]; ss=subset_sums(ds); hit=find_ap(b,sum(ds),k)
        if hit:
            a,t=hit; rows=[[a+j*t+x for x in sorted(ss)] for j in range(k)]; flat=sum(rows,[])
            assert len(set(flat))==k*2**r and all(lo<=v<=hi and s[v] and v%q in residues for v in flat)
            assert all(s[p] for p in ps) and len(set(ps))==r and t>sum(ds)
            return dict(interval=[lo,hi],modulus=q,residues=sorted(residues),a=a,t=t,k=k,r=r,generator_primes=list(ps),increments=ds,rows=rows,diameter=max(flat)-min(flat))
    return None

def check_combinatorics():
    N=8; D={1,3,4}; F={1}; checks=0
    def independent(S,E): return all(abs(a-b) not in E for a,b in combinations(S,2))
    def alpha(S,E):
        for k in range(len(S),-1,-1):
            if any(independent(T,E) for T in combinations(S,k)): return k
    for m in range(1<<N):
        S=[i+1 for i in range(N) if (m>>i)&1]; a=alpha(S,D); b=alpha(S,D-F)
        e=sum(abs(x-y) in D-F for x,y in combinations(S,2))
        assert b<=(2*len(F)+1)*a and e>=len(S)-b; checks+=1
    collision_checks=0
    for r in range(4):
        for ds in combinations(range(1,10),r):
            ss=subset_sums(ds)
            if ss is None: continue
            F={x-y for x in ss for y in ss if x>y}; assert 2*len(F)+1<=3**r
            for d in range(1,16):
                assert (subset_sums(ds+(d,)) is not None)==(d not in F); collision_checks+=1
    return dict(induced_graph_checks=checks,collision_checks=collision_checks)

def main():
    s=sieve(2_000_000); examples=[]
    for lo,hi,q,residues,r in [(1000,50000,8,{1},2),(10000,2000000,8,{1,7},3),(10000,2000000,24,{1},2)]:
        e=search(s,lo,hi,q,residues,r)
        if e is None: print('No witness found by heuristic',lo,hi,q,r)
        else: print(json.dumps(e,sort_keys=True)); examples.append(e)
    checks=check_combinatorics(); print(checks)
    out=dict(examples=examples,checks=checks,note='Finite checks only. No imported theorem or asymptotic constant certified.')
    (Path(__file__).parent/'examples.json').write_text(json.dumps(out,indent=2)+'\n'); assert examples
if __name__=='__main__': main()
