#!/usr/bin/env python3
"""Finite sanity checks for paper.tex; not a formal proof or upstream algorithm.
Only Python standard library. Graphs represented by undirected adjacency sets.
"""
from itertools import combinations, product, permutations
from fractions import Fraction
from collections import deque
from random import Random


def subsets(items):
    items = list(items)
    for mask in range(1 << len(items)):
        yield [x for j, x in enumerate(items) if mask >> j & 1]


def add_edge(adj, u, v):
    assert u != v
    adj.setdefault(u, set()).add(v)
    adj.setdefault(v, set()).add(u)


def connected(adj, keep=None):
    keep = set(adj) if keep is None else set(keep)
    if not keep:
        return False
    start = next(iter(keep)); seen = {start}; todo = [start]
    while todo:
        for v in adj[todo.pop()] & keep - seen:
            seen.add(v); todo.append(v)
    return seen == keep


def bipartition(adj):
    color = {}
    for start in adj:
        if start in color: continue
        color[start] = 0; todo = [start]
        while todo:
            u = todo.pop()
            for v in adj[u]:
                if v not in color:
                    color[v] = 1-color[u]; todo.append(v)
                assert color[v] != color[u]
    return color


def girth(adj):
    best = float('inf')
    for root in adj:
        dist={root:0}; par={root:None}; q=deque([root])
        while q:
            u=q.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v]=dist[u]+1; par[v]=u; q.append(v)
                elif par[u]!=v:
                    best=min(best,dist[u]+dist[v]+1)
    return best


def base_graph(w, endpoints):
    m = len(endpoints); adj={}; mandatory=set(); selectors=[('s',e) for e in range(m)]
    for v in range(-1,w):
        incident = list(range(m)) if v==-1 else [e for e,E in enumerate(endpoints) if v in E]
        assert incident
        path=[('c',v,i) for i in range(2*len(incident)-1)]
        for x in path: adj[x]=set(); mandatory.add(x)
        for x,y in zip(path,path[1:]): add_edge(adj,x,y)
        for i,e in enumerate(incident): add_edge(adj,path[2*i],selectors[e])
    return adj, mandatory, selectors


def subdivide(adj,L):
    out={v:set() for v in adj}; new=set(); j=0
    for u in adj:
        for v in adj[u]:
            if repr(u)>=repr(v): continue
            path=[u]+[('sub',j,i) for i in range(L-1)]+[v]; j+=1
            new.update(path[1:-1])
            for a,b in zip(path,path[1:]): add_edge(out,a,b)
    return out,new


def cap_k33():
    """For test girth 4 only: K3,3 with one edge removed."""
    cap={}
    for i,j in product(range(3), repeat=2):
        if (i,j)!=(0,0): add_edge(cap,(0,i),(1,j))
    return cap,(0,0),(1,0)


def complete(base,cap,a,b):
    color=bipartition(base); cc=bipartition(cap)
    out={(i,v):set() for i in (0,1) for v in base}
    for i in (0,1):
        for u in base:
            for v in base[u]: add_edge(out,(i,u),(i,v))
    idx=0
    for v in base:
        for _ in range(3-len(base[v])):
            prefix=('cap',idx); idx+=1
            for x in cap:
                for y in cap[x]: add_edge(out,(prefix,x),(prefix,y))
            # a,b are opposite; color each cap independently to fit endpoints.
            assert cc[a]!=cc[b]
            add_edge(out,(0,v),(prefix,a)); add_edge(out,(1,v),(prefix,b))
    assert connected(out) and all(len(ns)==3 for ns in out.values())
    bipartition(out)
    return out


def matmul(a,b,m):
    x,y,z,w=a; p,q,r,s=b
    return ((x*p+y*r)%m,(x*q+y*s)%m,(z*p+w*r)%m,(z*q+w*s)%m)


def matrix_cap(m):
    """The paper uses m=2*3**g+1; small m used only for sanity checks."""
    I=(1,0,0,1); A=(1,2%m,0,1); B=(1,0,2%m,1)
    gens=(A,B,(1,-2%m,0,1),(1,0,-2%m,1))
    group={I}; q=deque([I])
    while q:
        x=q.popleft()
        for t in gens:
            y=matmul(x,t,m)
            if y not in group: group.add(y); q.append(y)
    out={}
    for x in group:
        for t in (I,A,B): add_edge(out,(x,0),(matmul(x,t,m),1))
    assert connected(out) and all(len(ns)==3 for ns in out.values())
    bipartition(out)
    return out,(I,0),(I,1)


def cover(w,endpoints,chosen):
    return set().union(*(set(endpoints[e]) for e in chosen))==set(range(w))


def edge_cover_value(w,endpoints,x):
    total=0
    for c in subsets(range(len(endpoints))):
        if cover(w,endpoints,c):
            val=1
            for e in c: val*=x[e]
            total+=val
    return total


def independence_value(w,edges,y):
    total=0
    for s in subsets(range(w)):
        if all(not (u in s and v in s) for u,v in edges):
            val=1
            for v in s: val*=y[v]
            total+=val
    return total


def exact_profile(w,endpoints,nums,dens):
    coeff=[0]*(len(endpoints)+1)
    for c in subsets(range(len(endpoints))):
        if cover(w,endpoints,c):
            p=1
            for e in range(len(endpoints)): p*=nums[e] if e in c else dens[e]-nums[e]
            coeff[len(c)]+=p
    return coeff


def cnf_check(k,clauses,weights):
    """Brute-force literal-clause graph with common-marker coefficient."""
    adj={i:set() for i in range(2*k+len(clauses))}
    for i in range(k): add_edge(adj,2*i,2*i+1)
    for j,clause in enumerate(clauses):
        for i,b in clause: add_edge(adj,2*i+b,2*k+j)
    left=0
    for s in subsets(adj):
        if sum(v<2*k for v in s)!=k: continue
        if any(v in adj[u] for u,v in combinations(s,2)): continue
        val=1
        for v in s: val*=weights[v//2][v%2] if v<2*k else -1
        left+=val
    right=0
    for ass in product((0,1),repeat=k):
        if all(any(ass[i]==b for i,b in cl) for cl in clauses):
            val=1
            for i,b in enumerate(ass): val*=weights[i][b]
            right+=val
    assert left==right
    return left


def convolve(a,b,m):
    c=[0]*(m+1)
    for i,u in enumerate(a):
        for j,v in enumerate(b[:m+1-i]): c[i+j]+=u*v
    return c


def truncated_odds_check(w,endpoints,x):
    M=len(x); one=[1]+[0]*M; zero=[0]*(M+1)
    odds=[[0]+[(-1)**(j-1)*z**j for j in range(1,M+1)] for z in x]
    total=zero[:]
    for c in subsets(range(M)):
        if not cover(w,endpoints,c): continue
        val=one[:]
        for e in range(M):
            factor=odds[e] if e in c else [one[i]-odds[e][i] for i in range(M+1)]
            val=convolve(val,factor,M)
        total=[u+v for u,v in zip(total,val)]
    for z in x: total=convolve(total,[1,z]+[0]*(M-1),M)
    want=zero[:]
    for c in subsets(range(M)):
        if cover(w,endpoints,c):
            val=1
            for e in c: val*=x[e]
            want[len(c)]+=val
    assert total==want


def main():
    rng=Random(20261201)
    graph_count=survivor_count=0
    for w in range(1,4):
        possible=list(combinations(range(w),2))
        for es in subsets(possible):
            endpoints=es+[(i,) for i in range(w)]
            adj,mandatory,selectors=base_graph(w,endpoints)
            assert connected(adj) and max(map(len,adj.values()))<=3
            bipartition(adj)
            sub,new=subdivide(adj,5); cap,a,b=cap_k33(); G=complete(sub,cap,a,b)
            assert girth(G)>=4
            assert all(G[(0,v)] & {(0,u) for u in sub}=={(0,u) for u in sub[v]} for v in sub)
            for c in subsets(range(len(endpoints))):
                keep=mandatory|{selectors[i] for i in c}
                expected=cover(w,endpoints,c)
                assert connected(adj,keep)==expected
                assert connected(sub,keep|new)==expected
                assert connected(G,{(0,v) for v in keep|new})==expected
                survivor_count+=1
            for _ in range(3):
                y=[rng.randint(-4,4) for _ in range(w)]
                x=[-1]*len(es)+[-1-v for v in y]
                assert independence_value(w,es,y)==(-1)**w*edge_cover_value(w,endpoints,x)
                truncated_odds_check(w,endpoints,x)
            dens=[rng.randrange(1,10) for _ in endpoints]
            nums=[rng.randrange(d+1) for d in dens]
            coeff=exact_profile(w,endpoints,nums,dens)
            direct=Fraction(0)
            for c in subsets(range(len(endpoints))):
                if connected(adj,mandatory|{selectors[i] for i in c}):
                    v=Fraction(1)
                    for e in range(len(endpoints)): v*=Fraction(nums[e] if e in c else dens[e]-nums[e],dens[e])
                    direct+=v
            den=1
            for d in dens: den*=d
            assert direct==Fraction(sum(coeff),den)
            graph_count+=1
    print(f'PASS: {graph_count} incidence graphs, {survivor_count} survivor configurations; cubic completion and subdivision checked.')
    print('PASS: signed independence identity, truncated odds transform, exact rational profile for every tested graph.')
    for _ in range(30):
        k=3; clauses=[]
        for j in range(3): clauses.append([(rng.randrange(k),rng.randrange(2)) for _ in range(rng.randrange(1,4))])
        cnf_check(k,clauses,[(rng.randint(-3,3),rng.randint(-3,3)) for i in range(k)])
    print('PASS: 30 weighted CNF marker/cancellation instances; integer equality also implies all modular equalities.')
    C,a,b=matrix_cap(5); g=girth(C)
    C[a].remove(b); C[b].remove(a)
    assert connected(C) and len(C[a])==len(C[b])==2
    print(f'PASS: modular Cayley cap example, {len(C)} vertices, original girth {g}, connected after edge deletion.')
    for n in range(3,7):
        rooted={tuple(sorted(zip(order,order[1:]+order[:1]))) for tail in permutations(range(1,n)) for order in [(0,)+tail]}
        import math
        assert len(rooted)==math.factorial(n-1)
    print('PASS: rooted-cycle uniqueness for n=3,...,6.')
    print('All finite tests passed. No upstream lower bound or contraction implementation was tested.')

if __name__=='__main__': main()
