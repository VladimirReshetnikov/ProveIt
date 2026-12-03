#!/usr/bin/env python3
"""Exact finite checks and parameterized construction for the research note.
No external dependencies. The actual negative host is existential; the
optional --host interface verifies a proposed witness, not a search for one.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import argparse
import json
from pathlib import Path

TRIPLES = [(0,1,3),(0,1,9),(0,2,3),(0,2,9),(1,3,10),(1,7,10),
           (1,7,12),(1,9,12),(2,3,4),(2,4,9),(3,4,11),(3,10,11),
           (4,8,9),(4,8,11),(5,6,7),(5,6,11),(5,7,10),(5,10,11),
           (6,7,12),(6,8,11),(6,8,12),(8,9,12)]

def graph(n, edges):
    adj = [set() for _ in range(n)]
    for u,v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and v not in adj[u]
        adj[u].add(v); adj[v].add(u)
    return adj

def edges(adj):
    return [(u,v) for u,nb in enumerate(adj) for v in sorted(nb) if u < v]

def reachable(adj, removed=None):
    start = next((v for v in range(len(adj)) if v != removed), None)
    if start is None: return set()
    seen={start}; todo=[start]
    while todo:
        for v in adj[todo.pop()]:
            if v != removed and v not in seen:
                seen.add(v); todo.append(v)
    return seen

def coloring(adj):
    c={}
    for root in range(len(adj)):
        if root in c: continue
        c[root]=0; todo=[root]
        while todo:
            u=todo.pop()
            for v in adj[u]:
                if v not in c: c[v]=1-c[u]; todo.append(v)
                elif c[v]==c[u]: return None
    return c

def two_connected(adj):
    n=len(adj)
    return n>=3 and len(reachable(adj))==n and all(len(reachable(adj,u))==n-1 for u in range(n))

H=graph(35,[(p,13+i) for i,t in enumerate(TRIPLES) for p in t])

def augment(skeleton,L,R,pattern=H,terminals=(0,13)):
    """Returns F as adjacency lists, with skeleton labels unchanged."""
    assert L>=1 and R>=1 and coloring(skeleton) is not None
    a,b=terminals
    assert b in pattern[a]
    n=len(skeleton); es=edges(skeleton); out=es[:]; nxt=n
    for u,v in es:
        for _ in range(R):
            off=nxt; nxt+=len(pattern)
            out.extend((off+i,off+j) for i,j in edges(pattern))
            for start,end in [(u,off+a),(v,off+b)]:
                cur=start
                for _ in range(L-1):
                    out.append((cur,nxt)); cur=nxt; nxt+=1
                out.append((cur,end))
    return graph(nxt,out)

def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

def kernel(host):
    n=len(host); d=len(host[0]); assert d and all(len(s)==d for s in host)
    return [[F(n,d) if j in host[i] else F(0) for j in range(n)] for i in range(n)]

def density(pattern,K,fixed=None):
    """Exact variable elimination; fixed terminal labels are not averaged.
    Min-fill heuristic. Runtime can be enormous for large supplied hosts.
    """
    q=len(K); fixed=dict(fixed or {}); n=len(pattern)
    remaining=set(range(n))-set(fixed); fs=[]
    for i,j in edges(pattern):
        scope=tuple(v for v in (i,j) if v not in fixed)
        tab={}
        for vals in product(range(q),repeat=len(scope)):
            lab=dict(zip(scope,vals)); lab.update(fixed)
            tab[vals]=K[lab[i]][lab[j]]
        fs.append((scope,tab))
    for v in remaining:
        fs.append(((v,),{(i,):F(1,q) for i in range(q)}))
    while remaining:
        def cost(v):
            neighbors=set().union(*(set(s) for s,t in fs if v in s))-{v}
            return (len(neighbors),v)
        v=min(remaining,key=cost)
        local=[(s,t) for s,t in fs if v in s]
        fs=[(s,t) for s,t in fs if v not in s]
        scope=tuple(sorted(set().union(*(set(s) for s,t in local))-{v}))
        index={u:i for i,u in enumerate(scope+(v,))}
        positions=[(tuple(index[u] for u in s),t) for s,t in local]
        tab={}
        for vals in product(range(q),repeat=len(scope)):
            total=0
            for z in range(q):
                full=vals+(z,); term=1
                for pos,t in positions:
                    term*=t[tuple(full[i] for i in pos)]
                    if not term: break
                total+=term
            tab[vals]=total
        fs.append((scope,tab)); remaining.remove(v)
    ans=F(1)
    for scope,t in fs:
        assert not scope; ans*=t[()]
    return ans

def path_kernel(K,L):
    q=len(K); ans=[row[:] for row in K]
    for _ in range(L-1):
        ans=[[x/q for x in row] for row in mm(ans,K)]
    return ans

def witness_parameters(host):
    q=len(host); assert len(reachable(host))==q and coloring(host) is None
    K=kernel(host); M=F(q,len(host[0])); alpha=density(H,K)
    assert 0<alpha<1, f'Not a negative host: alpha={alpha}'
    beta=(1+alpha)/2; delta=(1-alpha)/8
    L=1; KL=K
    while max(abs(x-1) for row in KL for x in row)>delta:
        KL=[[x/q for x in row] for row in mm(KL,K)]; L+=1
    R=1
    while M*beta**R>F(1,4): R+=1
    return {'q':q,'d':len(host[0]),'alpha':str(alpha),'beta':str(beta),'delta':str(delta),'L':L,'R':R}

def checks():
    # Source pattern and structural checks.
    pairs=Counter(p for t in TRIPLES for p in combinations(t,2))
    assert len(pairs)==33 and set(pairs.values())=={2}
    dual=graph(22,[(i,j) for i,j in combinations(range(22),2) if len(set(TRIPLES[i])&set(TRIPLES[j]))==2])
    assert len(reachable(dual))==22 and all(len(s)==3 for s in dual)
    assert len(H)==35 and len(edges(H))==66 and max(map(len,H))==6
    assert coloring(H) is not None and two_connected(H)
    print('PASS: source H has 35 vertices, 66 edges, max degree 6, 33 doubled point pairs, connected dual, and is 2-vertex-connected.')
    S=graph(4,[(0,1),(1,2),(2,3),(0,3)])
    for L,R in [(1,1),(2,2),(3,1)]:
        T=augment(S,L,R); m=len(edges(S)); g=35+2*L-2; B=66+2*L
        assert len(T)==len(S)+R*g*m and len(edges(T))==m*(1+R*B)
        assert all(T[u]&set(range(len(S)))==S[u] for u in range(len(S)))
        assert max(map(len,T))<=max((1+R)*max(map(len,S)),7)
        assert coloring(T) is not None and two_connected(T)
        assert len(edges(T))-len(T)+1==m-len(S)+1+33*R*m
        print(f'PASS: C4 skeleton L={L}, R={R}; v={len(T)}, e={len(edges(T))}; induced, bipartite, 2-connected, cycle rank verified.')
    # Test the exact factorization on a small NONNEGATIVE toy model, not a claimed counterexample.
    G=graph(3,[(0,1),(0,2),(1,2)]); K=kernel(G)
    small=graph(4,[(0,1),(1,2),(2,3),(0,3)])
    edge=graph(2,[(0,1)])
    for L in (1,2,3):
        KL=path_kernel(K,L)
        T=augment(edge,L,1,small,(0,1))
        for x,y in product(range(3),repeat=2):
            explicit=density(T,K,{0:x,1:y})
            contracted=sum(density(small,K,{0:a,1:b})*KL[x][a]*KL[y][b] for a,b in product(range(3),repeat=2))/9
            assert explicit==K[x][y]*contracted
        print(f'PASS: all nine terminal-label identities, exact rational arithmetic, L={L}.')
    # Verify the block-kernel formula on connected and disconnected patterns.
    for P in (small,graph(6,edges(small))):
        components=1 if len(P)==4 else 3
        for s in (2,3):
            B1=[[F(s) if i==j else F(0) for j in range(s)] for i in range(s)]
            assert density(P,B1)==s**(len(edges(P))-len(P)+components)
            theta=F(2,5)
            Bt=[[1-theta+theta*s*(i==j) for j in range(s)] for i in range(s)]
            assert density(small,Bt)==1+(s-1)*theta**4
    print('PASS: block-kernel cycle-rank identity, including isolated vertices, and four-cycle formula.')
    print('All finite checks passed. No negative host was instantiated or tested.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--host',type=Path,help='JSON {"n":q,"edges":[[u,v],...]}; exact check and parameter computation')
    parser.add_argument('--augment',type=Path,help='JSON {"n":N,"edges":[[u,v],...],"L":L,"R":R}; prints augmented graph JSON')
    args=parser.parse_args()
    if args.host:
        data=json.loads(args.host.read_text()); print(json.dumps(witness_parameters(graph(data['n'],data['edges'])),indent=2))
    elif args.augment:
        data=json.loads(args.augment.read_text()); result=augment(graph(data['n'],data['edges']),data['L'],data['R']); print(json.dumps({'n':len(result),'edges':edges(result)}))
    else:
        checks()
