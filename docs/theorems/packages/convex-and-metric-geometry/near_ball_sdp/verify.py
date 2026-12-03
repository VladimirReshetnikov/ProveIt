#!/usr/bin/env python3
"""Exact finite checks for the new reductions. No imported theorem is tested."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt
import json


def ceil_sqrt(q):
    q = F(q)
    a = isqrt(q.numerator // q.denominator)
    return a if a*a == q else a+1


def params(n, eta):
    h=eta*eta; k=ceil_sqrt(n)
    a=eta/(2*k); t=eta/(2*n); lam=a*t; delta=lam/64
    beta=1+h/4; R=1+h/2; b0=beta-lam/2; b1=beta-lam/4
    L=2**(n-1)+2
    target=64*L/(delta*delta)
    J=max(0,target.numerator.bit_length()-target.denominator.bit_length())
    while F(2**J)<target: J+=1
    while J and F(2**(J-1))>=target: J-=1
    m=J*ceil_sqrt(1/delta)
    assert 2**J>=target and (J==0 or 2**(J-1)<target)
    assert m*m*delta>=J*J
    assert delta*delta*2**J/32>=2*L
    assert beta*beta+a*a*n/2<R*R
    assert 1+t*t*(n*n//4)<b0*b0
    assert beta-lam*n/2>0 and beta-lam<b0
    assert b0*(1+delta)**2<b1
    assert R*(1+delta)<=1+h
    assert R*delta/4<delta/2
    return a,t,lam,delta,beta,R,b0,b1,m,J


def matchings(vertices):
    if not vertices:
        yield (); return
    i,*rest=vertices
    for j in rest:
        for tail in matchings([v for v in rest if v!=j]):
            yield ((i,j),)+tail


def check_slacks(n):
    a,t,lam,delta,beta,R,b0,b1,m,J=params(n,F(1,2))
    subsets=[s for s in range(1<<n) if s.bit_count()%2]
    count=0; mincross=n; maxcross=0
    # Verify the rational identities at each possible crossing count;
    # enumerate all incidences to ensure the parity and range claims.
    for c in range(1,n//2+1,2):
        val=beta-lam*c
        assert 0<val<b0
        assert b1-val==lam*(F(c)-F(1,4))
        assert b1/b0-val/b0==lam/b0*(F(c)-F(1,4))
    for M in matchings(list(range(n))):
        for U in subsets:
            c=sum(((U>>i)^(U>>j))&1 for i,j in M)
            assert c%2==1 and 1<=c<=n//2
            count+=1; mincross=min(mincross,c); maxcross=max(maxcross,c)
    return dict(n=n,pairs=count,min_cross=mincross,max_cross=maxcross)


def padd(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=x
    return c


def pmul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c


def peval(a,x):
    val=F(0)
    for v in reversed(a): val=val*x+v
    return val


def check_cheb(max_m=30):
    prev=[F(1)]; cur=[F(0),F(1)]
    polys=[prev,cur]
    for _ in range(1,max_m):
        prev,cur=cur,padd([F(0)]+[2*c for c in cur],[-c for c in prev])
        polys.append(cur)
    for m,T in enumerate(polys):
        sq=pmul(T,T)
        P=[F(0),F(0)]+[2*c/F((i+1)*(i+2)) for i,c in enumerate(sq)]
        assert len(P)==2*m+3 and P[-1]>0
        assert all(c==0 for i,c in enumerate(P) if i%2)
        assert [P[i]*i*(i-1) for i in range(2,len(P))]==[2*c for c in sq]
        assert 0<=peval(P,F(1))<=1
        vals=[peval(P,F(i,10)) for i in range(21)]
        assert vals==sorted(vals)
    return len(polys)


class Graph:
    def __init__(self,n=0): self.adj=[0]*n
    def vertex(self): self.adj.append(0); return len(self.adj)-1
    def edge(self,u,v):
        assert u!=v and not (self.adj[u]>>v)&1
        self.adj[u]|=1<<v; self.adj[v]|=1<<u
    def count(self,remove=()):
        initial=((1<<len(self.adj))-1)
        for v in remove: initial &= ~(1<<v)
        @lru_cache(None)
        def f(mask):
            if not mask: return 1
            bits=mask; best=-1; bn=10**9
            while bits:
                q=bits&-bits; bits-=q; v=q.bit_length()-1
                deg=(self.adj[v]&mask).bit_count()
                if deg<bn: best,bn=v,deg
                if bn<=1: break
            if bn==0: return 0
            nxt=self.adj[best]&mask; mask^=1<<best
            total=0
            while nxt:
                q=nxt&-nxt; nxt-=q; total+=f(mask^q)
            return total
        return f(initial)


def gadget(g,u,v,W):
    assert W>=1
    arcs=[(0,1)]; size=2; s=0; t=1
    for b in bin(W)[3:]:
        p,q,new=size,size+1,size+2; size+=3
        arcs.extend([(t,p),(t,q),(p,new),(q,new)])
        if b=='1': arcs.append((s,new))
        t=new
    paths=[0]*size; paths[0]=1
    for i,j in sorted(arcs): paths[j]+=paths[i]
    assert paths[t]==W
    L=[g.vertex() for _ in range(size)]; R=[g.vertex() for _ in range(size)]
    for i in range(size): g.edge(L[i],R[i])
    for i,j in arcs: g.edge(L[i],R[j])
    g.edge(u,R[s]); g.edge(v,L[t])


def check_gadgets():
    for w in list(range(1,65))+[127,128,129,255,256,257,1023]:
        g=Graph(2); gadget(g,0,1,w)
        assert g.count()==w
        assert g.count(remove=(0,1))==1
        assert g.count(remove=(0,))==g.count(remove=(1,))==0
    instances=[]
    for n,weights in [(4,[2,3,4,5,6,7]),(4,[0,1,7,4,3,0]),(6,[1+i%4 for i in range(15)])]:
        edgeweights=dict(zip(combinations(range(n),2),weights))
        g=Graph(n)
        for (u,v),w in edgeweights.items():
            if w: gadget(g,u,v,w)
        expected=0
        for M in matchings(list(range(n))):
            product=1
            for e in M: product*=edgeweights[e]
            expected+=product
        got=g.count()
        assert got==expected
        instances.append(dict(n=n,compiled_vertices=len(g.adj),count=got))
    return instances


def main():
    pchecks=0
    for n in list(range(4,1002,2))+[10000,1000000]:
        for eta in [F(1,2),F(1,3),F(1,10),F(1,1000),F(1,10**8)]:
            params(n,eta); pchecks+=1
    cases=[check_slacks(n) for n in [4,6,8,10]]
    result={"status":"passed", "rational_parameter_cases":pchecks,
            "matching_cut_checks":cases, "chebyshev_degrees_checked":check_cheb(),
            "single_gadgets_checked":71,"weighted_graph_checks":check_gadgets(),
            "scope":"Finite exact checks of new reductions; not a formal proof or verification of imported catalog theorems."}
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
