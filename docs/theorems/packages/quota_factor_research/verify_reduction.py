#!/usr/bin/env python3
"""Exact finite checks of the reductions, not an implementation of the imported FPRAS.
Python 3 standard library only. All weights and all comparisons are exact.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod
import random

class Graph:
    def __init__(self): self.n=0; self.edges={}
    def vertex(self):
        v=self.n; self.n+=1; return v
    def edge(self,u,v,w=1,c=0):
        assert u!=v and (min(u,v),max(u,v)) not in self.edges
        if w: self.edges[min(u,v),max(u,v)]=(Q(w),int(c))

# Input: edges (u,v,activity,cost), a[v], three local activities/costs,
# disjoint groups indexed by group[v], and quota t[g].
def lift(n, edges, a, w, c, group, t):
    h=Graph(); ports=[[] for _ in range(n)]; selected=[]
    for u,v,weight,cost in edges:
        p=h.vertex(); q=h.vertex(); ports[u].append(p); ports[v].append(q)
        h.edge(p,q,weight,cost); selected.append((p,q))
    d=[len(p) for p in ports]
    assert all(0<=a[v]<=d[v] for v in range(n))
    special=[]
    for v in range(n):
        while len(ports[v])<a[v]+2: ports[v].append(h.vertex())
        r=len(ports[v])-a[v]-2
        ordinary=[h.vertex() for _ in range(r)]
        p,q=h.vertex(),h.vertex(); special.append(q)
        for x in ports[v]:
            for y in ordinary+[p]: h.edge(x,y)
            h.edge(x,q,w[v][0]/factorial(r+2),c[v][0])
        h.edge(p,q,w[v][2]/factorial(r),c[v][2])
    for g,k in enumerate(t):
        assert 0<=k<=group.count(g)
        for _ in range(k):
            z=h.vertex()
            for v in range(n):
                if group[v]==g:
                    r=len(ports[v])-a[v]-2
                    h.edge(special[v],z,w[v][1]/factorial(r+1),c[v][1])
    return h,prod(factorial(k) for k in t),selected

def aggregate(options):
    total=Q(0); best=None; opt=Q(0)
    for val,cost,bestweight in options:
        total+=val
        if cost is None: continue
        if best is None or cost<best: best=cost; opt=bestweight
        elif cost==best: opt+=bestweight
    return total,best,opt

def pm_stats(h):
    adj=[[] for _ in range(h.n)]
    for (u,v),(w,c) in h.edges.items():
        adj[u].append((v,w,c));adj[v].append((u,w,c))
    @lru_cache(None)
    def rec(mask):
        if not mask: return Q(1),0,Q(1)
        if mask.bit_count()%2: return Q(0),None,Q(0)
        u=min((i for i in range(h.n) if mask>>i&1),key=lambda i:sum(mask>>j&1 for j,_,_ in adj[i]))
        def opts():
            for v,w,c in adj[u]:
                if mask>>v&1:
                    z,b,o=rec(mask^(1<<u)^(1<<v))
                    if b is not None: yield w*z,c+b,w*o
        return aggregate(opts())
    return rec((1<<h.n)-1)

def brute(n, edges, a, w, c, group, t):
    def opts():
        for bits in product([0,1],repeat=len(edges)):
            ds=[0]*n; val=Q(1); cost=0
            for b,(u,v,weight,co) in zip(bits,edges):
                if b: ds[u]+=1; ds[v]+=1; val*=weight; cost+=co
            states=[ds[v]-a[v] for v in range(n)]
            if any(j not in (0,1,2) for j in states): continue
            if [sum(j==1 and group[v]==g for v,j in enumerate(states)) for g in range(len(t))]!=t: continue
            for v,j in enumerate(states): val*=w[v][j]; cost+=c[v][j]
            if val: yield val,cost,val
    return aggregate(opts())

def weight_gadget(h,u,v,W,c=0):
    """DAG path gadget, with cost c charged once iff the edge is selected."""
    assert W>=1
    left=[]; right=[]
    for i in range(W.bit_length()):
        left.append(h.vertex());right.append(h.vertex());h.edge(left[-1],right[-1])
        h.edge(left[-1],v)
        for j in range(i): h.edge(left[-1],right[j])
        if W>>i&1: h.edge(u,right[-1],1,c)

def integerize(h):
    D=prod(w.denominator for w,c in h.edges.values())
    g=Graph();g.n=h.n
    for (u,v),(w,c) in h.edges.items():
        W=w*D; assert W.denominator==1
        weight_gadget(g,u,v,W.numerator,c)
    return g,D**(h.n//2)

def check_instance(n,edges,a,w,c,group,t):
    h,C,_=lift(n,edges,a,w,c,group,t)
    z,b,o=brute(n,edges,a,w,c,group,t)
    zh,bh,oh=pm_stats(h)
    assert (zh,bh,oh)==(C*z,b,C*o), (n,edges,a,w,c,group,t,(z,b,o),(zh,bh,oh))
    return bool(z)

def penalty_from_certificate(h, y, blossoms, witness):
    """Check a min-cost perfect-matching primal/dual certificate exactly.
    blossoms: sequence (odd vertex set, positive dual coefficient).
    witness: list of undirected edges of a minimum-cost perfect matching.
    Returns the compressed integer penalties and their constant offset.
    This is a certificate consumer, not a blossom algorithm.
    """
    assert len(y)==h.n
    assert all(len(S)%2==1 and len(S)>=3 and z>0 and S<=set(range(h.n)) for S,z in blossoms)
    used=[]; primal=0
    for u,v in witness:
        used.extend((u,v));primal+=h.edges[min(u,v),max(u,v)][1]
    assert sorted(used)==list(range(h.n))
    assert primal==sum(y)+sum(z for S,z in blossoms)
    p={}
    for (u,v),(w,c) in h.edges.items():
        crossing=[z for S,z in blossoms if (u in S)!=(v in S)]
        slack=Q(c)-y[u]-y[v]-sum(crossing)
        assert slack>=0
        p[u,v]=int(slack>0)+len(crossing)
    assert sum(p[min(u,v),max(u,v)] for u,v in witness)==len(blossoms)
    return p,len(blossoms)


def main():
    # Test each local signature using ports removed for selected cross edges.
    local=0
    for d in range(7):
        for a in range(d+1):
            D=max(d,a+2);r=D-a-2
            for k in range(d+1):
                for flag in (0,1):
                    h=Graph(); ports=[h.vertex() for _ in range(D-k)]
                    ordinary=[h.vertex() for _ in range(r)];p,q=h.vertex(),h.vertex()
                    w=[Q(7,3),Q(11,4),Q(13,5)];c=[-3,8,2]
                    for x in ports:
                        for y in ordinary+[p]:h.edge(x,y)
                        h.edge(x,q,w[0]/factorial(r+2),c[0])
                    h.edge(p,q,w[2]/factorial(r),c[2])
                    if flag: h.edge(q,h.vertex(),w[1]/factorial(r+1),c[1])
                    j=k-a
                    expected=(w[j],c[j],w[j]) if j in (0,1,2) and flag==int(j==1) else (Q(0),None,Q(0))
                    assert pm_stats(h)==expected
                    local+=1
    # Exact fibres, weights, and costs on all small graph/quota examples and random cases.
    rng=random.Random(20261201); trials=0;nonempty=0
    for n in range(1,5):
        es=list(combinations(range(n),2))
        for mask in range(1<<len(es)):
            edges=[(u,v,Q(1),0) for i,(u,v) in enumerate(es) if mask>>i&1]
            for k in range(n+1):
                nonempty+=check_instance(n,edges,[0]*n,[[Q(1)]*3 for _ in range(n)],[[0]*3 for _ in range(n)],[0]*n,[k]);trials+=1
    for _ in range(160):
        n=rng.randint(1,5);es=list(combinations(range(n),2));rng.shuffle(es);es=es[:rng.randint(0,min(5,len(es)))]
        edges=[(u,v,Q(rng.randrange(4),rng.randint(1,3)),rng.randint(-7,7)) for u,v in es]
        d=[sum(v in (i,j) for i,j,_,_ in edges) for v in range(n)]
        a=[rng.randrange(x+1) for x in d]
        w=[[Q(rng.randrange(5),rng.randint(1,3)) for _ in range(3)] for v in range(n)]
        c=[[rng.randint(-7,7) for _ in range(3)] for v in range(n)]
        group=[rng.randrange(2) for _ in range(n)];t=[rng.randrange(group.count(g)+1) for g in range(2)]
        nonempty+=check_instance(n,edges,a,w,c,group,t);trials+=1
    # A disconnected graph with two groups; each middle-state count is fixed.
    n=4;edges=[(0,1,Q(2,3),-4),(2,3,Q(5,2),3)];group=[0,1,0,1];t=[1,1]
    a=[0]*n;w=[[Q(1),Q(2),Q(0)] for _ in range(n)];c=[[0,0,0] for _ in range(n)]
    assert check_instance(n,edges,a,w,c,group,t);trials+=1;nonempty+=1
    # Check selected/unselected terminal modes for a range of binary weights.
    gadgets=0
    for W in list(range(1,40))+[63,64,65,127,128,129,255,256,257,1023]:
        h=Graph();u,v=h.vertex(),h.vertex();weight_gadget(h,u,v,W,-17)
        assert pm_stats(h)==(Q(W),-17,Q(W))
        h.edge(u,v,1,0) # alternative: terminals matched outside the gadget
        assert pm_stats(h)==(Q(W+1),-17,Q(W));gadgets+=1
    # Weighted-to-unweighted reduction on small rational-weighted graphs.
    rational_cases=0
    for _ in range(12):
        h=Graph();h.n=4
        for u,v in combinations(range(4),2):
            if rng.random()<.7:h.edge(u,v,Q(rng.randint(1,3),rng.randint(1,2)),rng.randint(-6,6))
        g,C=integerize(h);z,b,o=pm_stats(h);zz,bb,oo=pm_stats(g)
        assert (zz,bb,oo)==(C*z,b,C*o);rational_cases+=1
    # Penalty identity: use explicit dual certificates, including positive odd cuts.
    # On K6, set cost 1 on edges across {0,1,2}, 0 inside; dual z=1 on that cut.
    # Additional positive slack on edge (0,3) of 2. Optimum has one cross edge and no slack.
    h=Graph();h.n=6; B=17; S={0,1,2}
    tilted=Graph();tilted.n=6
    for u,v in combinations(range(6),2):
        cross=int((u in S)!=(v in S));slack=2*int((u,v)==(0,3));w=Q((u+v)%3+1,2)
        h.edge(u,v,w,cross+slack);tilted.edge(u,v,w*Q(1,B**(cross+int(slack>0))))
    z,b,opt=pm_stats(h);zz,_,_=pm_stats(tilted)
    assert b==1 and opt<=B*zz<=opt+(z-opt)/B
    p,s=penalty_from_certificate(h,[0]*6,[(S,Q(1))],[(0,1),(2,3),(4,5)])
    assert p=={(u,v):int((u in S)!=(v in S))+int((u,v)==(0,3)) for u,v in h.edges} and s==1
    # The same compressed exponents work when the costs have enormous binary magnitude.
    huge=Graph();huge.n=6
    for (u,v),(w,c) in h.edges.items(): huge.edge(u,v,w,c*(1<<512))
    p2,s2=penalty_from_certificate(huge,[0]*6,[(S,Q(1<<512))],[(0,1),(2,3),(4,5)])
    assert (p2,s2)==(p,s)
    z2,b2,o2=pm_stats(huge);assert (z2,b2,o2)==(z,1<<512,opt)
    print('Local signature cases:',local)
    print('Global quota/weight/cost instances:',trials,'(nonempty:',nonempty,')')
    print('Binary path-count gadgets:',gadgets)
    print('Rational weighted graph expansions:',rational_cases)
    print('Positive odd-cut dual certificate and 513-bit cost compression: passed')
    print('All exact finite tests passed. These are not a proof of the FPRAS or a Lean formalization.')
if __name__=='__main__':main()
