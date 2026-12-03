#!/usr/bin/env python3
"""Exact finite regression tests; no external dependencies or fast-MM claims."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter, defaultdict, deque
from random import Random
from math import ceil

rng = Random(20261202)
checks = Counter()

def check(kind, assertion):
    assert assertion, kind
    checks[kind] += 1

def rank(cols, prime=0):
    if not cols: return 0
    a = [list(map(lambda x: x % prime if prime else Q(x), row)) for row in zip(*cols)]
    r = 0
    for j in range(len(cols)):
        k = next((i for i in range(r,len(a)) if a[i][j]), None)
        if k is None: continue
        a[r],a[k] = a[k],a[r]
        v = a[r][j]
        v = pow(int(v),-1,prime) if prime else 1/v
        a[r] = [(x*v)%prime if prime else x*v for x in a[r]]
        for i in range(r+1,len(a)):
            t = a[i][j]
            if t: a[i] = [(x-t*y)%prime if prime else x-t*y for x,y in zip(a[i],a[r])]
        r += 1
        if r == len(a): break
    return r

def subsets(a):
    return (b for k in range(1,len(a)+1) for b in combinations(a,k))

def density(a, p):
    return max(Q(len(b),rank(b,p)) for b in subsets(a))

def kron(a,b): return tuple(x*y for x in a for y in b)

def edge(u,v): return tuple(sorted((u,v)))
def edges(path): return [edge(u,v) for u,v in zip(path,path[1:])]

def graph_cycle(E):
    parent = {v:v for e in E for v in e}
    def root(x):
        while parent[x]!=x: x=parent[x]
        return x
    g=0; F=set()
    for u,v in sorted(E):
        a,b=root(u),root(v)
        if a==b: g+=1
        else: parent[a]=b; F.add((u,v))
    return g,F

def signatures(E,paths):
    es=[set(edges(p)) for p in paths]
    return {e:tuple(int(e in x) for x in es) for e in E}

def hereditary(E,paths,prime):
    sig=signatures(E,paths)
    S=tuple(sorted(set(sig.values())-{(0,)*len(paths)}))
    g,_=graph_cycle(E)
    for A in subsets(S):
        r=rank(A,prime)
        b=1 if r==1 else min(2**r-1,3*r+3*g-3)
        check('hereditary inequality',len(A)<=b)
        # Select independent rows on A by greedy elimination.
        basis=[]; rows=list(zip(*A))
        for i,row in enumerate(rows):
            if rank([rows[j] for j in basis]+[row],prime)>len(basis): basis.append(i)
        check('basis-row injection',len(basis)==r and len({tuple(s[i] for i in basis) for s in A})==len(A))
        union=set(e for i in basis for e in edges(paths[i]))
        local_g,_=graph_cycle(union)
        check('local cycle bound',len(A)<=(1 if r==1 else min(2**r-1,3*r+3*local_g-3)))

# Multiplicativity for independent, dependent and indexed-parallel configurations.
configs=[[(1,0),(0,1)],[(1,0),(0,1),(1,1)],[(1,0),(1,0),(0,1)],[(1,1),(1,2),(2,1)]]
for p in (0,2,3,5):
    for A,B in product(configs, repeat=2):
        # All examples have nonzero columns in every test field.
        C=[kron(a,b) for a in A for b in B]
        check('tensor density multiplicativity',density(C,p)==density(A,p)*density(B,p))

# Small random graphs, including disconnected unions and coincident endpoints.
for trial in range(85):
    n=rng.randint(3,7)
    E={e for e in combinations(range(n),2) if rng.random()<.42}
    if not E: continue
    adj=defaultdict(list)
    for u,v in E: adj[u].append(v);adj[v].append(u)
    paths=[]
    for _ in range(rng.randint(1,4)):
        a=rng.choice(sorted(adj)); p=[a]
        while True:
            nxt=[v for v in adj[p[-1]] if v not in p]
            if not nxt or (len(p)>1 and rng.random()<.35):break
            p.append(rng.choice(nxt))
        if len(p)>1:paths.append(p)
    if not paths: continue
    for prime in (0,2,3,5): hereditary(E,paths,prime)

# Diamond witness with all exact cycle budgets 1..96.
def diamonds(g):
    r=1+g.bit_length()  # ceil(log2(g+1)) = bit_length(g)
    full=(1<<r)-1
    chosen=[1<<i for i in range(r-1)]
    seen={min(x,full^x) for x in chosen}
    for x in range(1,full):
        if len(chosen)==g: break
        k=min(x,full^x)
        if k not in seen:chosen.append(x);seen.add(k)
    assert len(chosen)==g
    # Vertices: terminals 0 and 4g+1; each stage 4j+1..4j+4.
    E=set();paths=[]
    for i in range(r):
        p=[0]
        for j,U in enumerate(chosen):
            a,u,v,b=range(4*j+1,4*j+5)
            p.extend((a,u if U>>i&1 else v,b))
        p.append(4*g+1); paths.append(p); E.update(edges(p))
    return r,E,paths
for g in range(1,97):
    r,E,paths=diamonds(g)
    sig=signatures(E,paths); ctr=Counter(sig.values())
    check('diamond size and cycle rank',len(E)==5*g+1 and graph_cycle(E)[0]==g)
    degree=Counter(v for e in E for v in e)
    check('diamond subcubic',max(degree.values())<=3)
    check('diamond path lengths and terminals',all(len(p)==len(set(p))==3*g+2 and p[0]==0 and p[-1]==4*g+1 for p in paths))
    check('diamond signature multiplicities',len(ctr)==2*g+1 and ctr[(1,)*r]==g+1 and all(m==2 for s,m in ctr.items() if s!=(1,)*r))
    for prime in (0,2,3,5):check('diamond signature rank',rank(list(ctr),prime)==r)
    k=max(1,(g+1).bit_length()-1)
    check('cycle-loss brackets',Q(2*g+1,r)<=3+Q(3*g,k))
    if g<=3:
        for prime in (0,2,3,5):hereditary(E,paths,prime)

# Reference algorithm: forest parity tokens and aggregation, including mixed directions.
def test_aggregation(E,paths):
    _,F=graph_cycle(E); adj=defaultdict(list)
    for u,v in F:adj[u].append(v);adj[v].append(u)
    vs=sorted({v for e in E for v in e});parent={};order=[]
    for v in vs:
        if v in parent:continue
        parent[v]=None;queue=[v]
        for u in queue:
            order.append(u)
            for w in adj[u]:
                if w not in parent:parent[w]=u;queue.append(w)
    tok={v:set() for v in vs}; chord=defaultdict(set)
    def toggle(v,i):tok[v].symmetric_difference_update([i])
    segments=[]
    for i,p in enumerate(paths):
        toggle(p[0],i);toggle(p[-1],i);start=p[0]; parts=[]
        for u,v in zip(p,p[1:]):
            e=edge(u,v)
            if e not in F:
                chord[e].add(i);toggle(u,i);toggle(v,i)
                parts.append((start,u,e));start=v
        parts.append((start,p[-1],None));segments.append(parts)
    calc={}
    for v in reversed(order):
        if parent[v] is not None:
            e=edge(v,parent[v]);calc[e]=tuple(int(i in tok[v]) for i in range(len(paths)))
            tok[parent[v]].symmetric_difference_update(tok[v])
        else:check('root parity zero',not tok[v])
    for e in E-F:calc[e]=tuple(int(i in chord[e]) for i in range(len(paths)))
    sig=signatures(E,paths);check('forest parity reconstruction',calc==sig)
    p,d=2,3;z=(0,)*(p*d)
    add=lambda a,b:tuple(x+y for x,y in zip(a,b))
    sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
    X={e:[rng.randint(-3,3) for _ in range(p)] for e in E}
    Y={e:[rng.randint(-3,3) for _ in range(d)] for e in E}
    A={e:kron(X[e],Y[e]) for e in E}
    blocks=defaultdict(lambda:z);rep={}
    for e,s in calc.items():
        if any(s):blocks[s]=add(blocks[s],A[e]);rep[s]=e
    labels={e:z for e in E}
    for s,b in blocks.items():labels[rep[s]]=b
    prefix={}
    for v in order:
        prefix[v]=z if parent[v] is None else add(prefix[parent[v]],labels[edge(v,parent[v])])
    def lca(u,v):
        anc=set()
        while u is not None:anc.add(u);u=parent[u]
        while v not in anc:v=parent[v]
        return v
    for i,path in enumerate(paths):
        val=z
        for u,v,e in segments[i]:
            c=prefix[lca(u,v)]
            val=add(val,sub(add(prefix[u],prefix[v]),add(c,c)))
            if e is not None:val=add(val,labels[e])
        direct=z
        for e in edges(path):direct=add(direct,A[e])
        check('forest aggregate recovery',val==direct)
        mix=z
        for s,b in blocks.items():
            if s[i]:mix=add(mix,b)
        check('independent block mixing',mix==direct)

for g in range(1,33):
    _,E,paths=diamonds(g)
    test_aggregation(E,[p if rng.random()<.5 else p[::-1] for p in paths])
for t in range(40):
    n=rng.randrange(3,11); E={e for e in combinations(range(n),2) if rng.random()<.35}
    if not E:continue
    adj=defaultdict(list)
    for u,v in E:adj[u].append(v);adj[v].append(u)
    paths=[]
    for _ in range(5):
        p=[rng.choice(sorted(adj))]
        for _ in range(rng.randrange(1,n)):
            a=[v for v in adj[p[-1]] if v not in p]
            if not a:break
            p.append(rng.choice(a))
        if len(p)>1:paths.append(p)
    if paths:test_aggregation(E,paths)

# Exact arithmetic checks of the flat-region correction and worst-case rounding.
for n in range(1,81):
    for q in range(1,n+1):
        for L in (1,n,max(1,n//2)):
            h=min(L,(n+q-1)//q); h0=min(L,n//q)
            check('worst-case rounding',h0<=h<=2*h0)
for x in range(1,40):
    for z in range(x//2+1):
        check('flat exponent correction',max(0,2*x*z-x*x)==0)
for kind,count in sorted(checks.items()):print(f'{kind}: {count:,} passed')
print(f'TOTAL: {sum(checks.values()):,} exact assertions passed')
