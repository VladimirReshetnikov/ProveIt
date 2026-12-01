#!/usr/bin/env python3
"""Deterministic port-switch construction and finite checks. Standard library only."""
import argparse
from collections import deque
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

def edge(u,v): return (min(u,v),max(u,v))
def add(A,u,v):
    assert u!=v and v not in A[u]
    A[u].add(v); A[v].add(u)
def delete(A,u,v): A[u].remove(v); A[v].remove(u)
def edges(A): return [(u,v) for u in range(len(A)) for v in sorted(A[u]) if u<v]
def ball(A,sources,radius,skip=None):
    seen=set(sources); q=deque((u,0) for u in sources)
    while q:
        u,depth=q.popleft()
        if depth==radius: continue
        for v in A[u]:
            if skip is not None and edge(u,v)==skip: continue
            if v not in seen: seen.add(v); q.append((v,depth+1))
    return seen

def init_ports(n):
    assert n>=4 and n%2==0
    L=2*n-3; A=[set() for _ in range(n*L)]; P={}
    for u in range(n):
        for j in range(L-1): add(A,u*L+j,u*L+j+1)
        for j,v in enumerate(v for v in range(n) if v!=u): P[u,v]=u*L+2*j
    for u,v in combinations(range(n),2): add(A,P[u,v],P[v,u])
    return A,P

def boost(A,P,n,g):
    """Destroy h-cycles without introducing cycles of length <=h."""
    switches=0
    for h in range(3,g):
        while True:
            bad=None
            for u,v in combinations(range(n),2):
                p,q=P[u,v],P[v,u]
                if q in ball(A,[p],h-1,edge(p,q)):
                    bad=(u,v,p,q);break
            if bad is None:break
            u,v,p,q=bad; forbidden=ball(A,[p,q],h)
            w=next((w for w in range(n) if w not in (u,v) and P[u,w] not in forbidden and P[w,u] not in forbidden),None)
            if w is None:raise ValueError('no port switch: target beyond guarantee')
            r,s=P[u,w],P[w,u]
            delete(A,p,q);delete(A,r,s);add(A,p,s);add(A,r,q)
            P[u,v],P[u,w]=r,p;switches+=1
    return switches

def complete(A,g):
    """Pair degree-2 vertices with new edges, retaining girth >=g."""
    remaining={u for u,a in enumerate(A) if len(a)==2};new=set();switches=0
    assert len(remaining)%2==0 and all(len(a) in (2,3) for a in A)
    while remaining:
        u=min(remaining); forbidden=ball(A,[u],g-2)
        v=next((v for v in sorted(remaining) if v not in forbidden),None)
        if v is not None:
            add(A,u,v);new.add(edge(u,v))
        else:
            v=min(remaining-{u});forbidden=ball(A,[u,v],g)
            xy=next(((x,y) for x,y in sorted(new) if x not in forbidden and y not in forbidden),None)
            if xy is None:raise ValueError('no completion switch: target beyond guarantee')
            x,y=xy;delete(A,x,y);new.remove(xy);add(A,u,x);add(A,v,y)
            new.update((edge(u,x),edge(v,y)));switches+=1
        remaining.remove(u);remaining.remove(v)
    assert all(len(a)==3 for a in A)
    return new,switches

def build(n,g=None):
    if g is None:g=max(3,n.bit_length()-1-2)
    A,P=init_ports(n);hsw=boost(A,P,n,g);H=edges(A);new,csw=complete(A,g)
    return A,P,H,new,{'n':n,'N':len(A),'girth_target':g,'port_switches':hsw,'completion_switches':csw}

def check_girth(A,g):
    for u,v in edges(A):assert v not in ball(A,[u],g-2,edge(u,v)),(u,v,g)

def verify_structure(A,P,H,new,meta):
    n=meta['n'];L=2*n-3;N=n*L
    assert len(A)==N and all(len(a)==3 for a in A)
    assert len(new)==n*n//2 and len(edges(A))==3*N//2
    assert set(edges(A))==set(H)|new and not set(H)&new
    assert len(ball(A,[0],N))==N
    for u in range(n):assert sorted(P[u,v] for v in range(n) if v!=u)==list(range(u*L,(u+1)*L,2))
    expected={edge(u*L+j,u*L+j+1) for u in range(n) for j in range(L-1)}
    expected|={edge(P[u,v],P[v,u]) for u,v in combinations(range(n),2)}
    assert expected==set(H);check_girth(A,meta['girth_target'])
    if N<=120:
        B=[set() for _ in A]
        for u,v in H:add(B,u,v)
        for u,v in H:assert v in ball(B,[u],N,edge(u,v))

def all_pm(A,active=None):
    if active is None:active=frozenset(range(len(A)))
    if not active:yield frozenset();return
    u=min(active,key=lambda v:(len(A[v]&active),v))
    for v in sorted(A[u]&active):
        for M in all_pm(A,active-{u,v}):yield M|{edge(u,v)}

def lift(n,P,M):
    L=2*n-3;out=set()
    for u,v in M:
        p,q=P[u,v],P[v,u];out.add(edge(p,q))
        for a,b in ((u,p),(v,q)):
            lo=a*L;hi=lo+L
            out.update(edge(t,t+1) for t in range(lo,b,2))
            out.update(edge(t,t+1) for t in range(b+1,hi,2))
    return frozenset(out)

def check_matching_identities(n,g):
    A,P,H,new,meta=build(n,g);verify_structure(A,P,H,new,meta)
    B=[set() for _ in A];K=[set() for _ in range(n)]
    for u,v in H:add(B,u,v)
    for u,v in combinations(range(n),2):add(K,u,v)
    originals=list(all_pm(K));actual=set(all_pm(B));expected={lift(n,P,M) for M in originals}
    assert len(expected)==len(originals) and actual==expected
    L=2*n-3;checks=0
    for M in originals:
        Lm=lift(n,P,M)
        assert len(Lm)*2==len(A) and len({v for e in Lm for v in e})==len(A)
        for mask in range(1<<n):
            U={i for i in range(n) if mask>>i&1}
            if len(U)%2==0:continue
            assert sum((u in U)!=(v in U) for u,v in M)==sum((u//L in U)!=(v//L in U) for u,v in Lm);checks+=1
    # Evaluate one signed specialization, independently via both matching lists.
    weights={e:(i%7)-3 for i,e in enumerate(edges(K))}
    ext={edge(P[u,v],P[v,u]):w for (u,v),w in weights.items()}
    from math import prod
    assert sum(prod(weights[e] for e in M) for M in originals)==sum(prod(ext.get(e,1) for e in M) for M in actual)
    print('bijection/slack:',meta,'matchings',len(originals),'odd-cut entries',checks)

def binary_dag(w):
    assert w>=0
    if w==0:return 2,[],0,1
    arcs=[];cur=0;nextv=1
    for bit in bin(w)[3:]:
        a,b,c=nextv,nextv+1,nextv+2;nextv+=3
        arcs.extend([(cur,a),(cur,b),(a,c),(b,c)])
        if bit=='1':arcs.append((0,c))
        cur=c
    t=nextv;arcs.append((cur,t));return t+1,arcs,0,t

def weighted_gadget(w):
    k,arcs,s,t=binary_dag(w);B=[set() for _ in range(2*k)]
    for v in range(k):add(B,2*v,2*v+1)
    for u,v in arcs:add(B,2*u,2*v+1)
    return B,2*s+1,2*t

def count_pm(A,active=None):
    masks=[sum(1<<v for v in a) for a in A]
    @lru_cache(None)
    def rec(S):
        if not S:return 1
        u=min((u for u in range(len(A)) if S>>u&1),key=lambda i:(masks[i]&S).bit_count())
        V=masks[u]&S;total=0
        while V:
            v=V&-V;V-=v;total+=rec(S^(1<<u)^v)
        return total
    return rec(sum(1<<i for i in (range(len(A)) if active is None else active)))

def check_weights():
    for w in range(65):
        B,s,t=weighted_gadget(w);I=set(range(len(B)))
        assert count_pm(B,I)==1 and count_pm(B,I-{s,t})==w
        assert count_pm(B,I-{s})==count_pm(B,I-{t})==0
    A=[set() for _ in range(4)]
    for (u,v),w in zip(combinations(range(4),2),[1,2,3,4,5,6]):
        B,s,t=weighted_gadget(w);off=len(A);A.extend(set() for _ in B)
        for i,j in edges(B):add(A,off+i,off+j)
        add(A,u,off+s);add(A,v,off+t)
    assert count_pm(A)==28
    print('binary-weight gadgets: w=0..64, four signatures; weighted K4 count=28')

def run_tests():
    for n,g in [(4,3),(6,4),(8,5)]:check_matching_identities(n,g)
    for n,g in [(16,8),(32,10),(64,6),(128,5)]:
        A,P,H,new,meta=build(n,g);verify_structure(A,P,H,new,meta);print('structure:',meta)
    check_weights();print('ALL FINITE CHECKS PASSED')

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--test',action='store_true');p.add_argument('--n',type=int);p.add_argument('--girth',type=int);p.add_argument('--output',type=Path);args=p.parse_args()
    if args.test:run_tests()
    if args.n is not None:
        A,P,H,new,meta=build(args.n,args.girth);verify_structure(A,P,H,new,meta);print(meta)
        if args.output:
            L=2*args.n-3
            result={'metadata':meta,'edges':edges(A),'extra_edges':sorted(new),'path_edges':[[i*L+j,i*L+j+1] for i in range(args.n) for j in range(L-1)],'external_edges':[[u,v,P[u,v],P[v,u]] for u,v in combinations(range(args.n),2)]}
            args.output.write_text(json.dumps(result,indent=2)+'\n')
    if not args.test and args.n is None:p.error('use --test or --n N')
if __name__=='__main__':main()
