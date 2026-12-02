#!/usr/bin/env python3
"""Exact finite checks of the compiler. No third-party dependencies."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
import random

class Graph:
    def __init__(self):
        self.z=[]; self.e=[]; self.variables={}
    def vertex(self,z=1):
        self.z.append(z); return len(self.z)-1
    def edge(self,u,v):
        assert u!=v; self.e.append((min(u,v),max(u,v)))
    def path(self,u,v,fields):
        for z in fields:
            t=self.vertex(z); self.edge(u,t); u=t
        self.edge(u,v)
    def eq(self,u,v): self.path(u,v,[-1,-1,1,-1,-1])
    def check(self,bipartite=False):
        a=[[] for _ in self.z]
        assert len(set(self.e))==len(self.e)
        for u,v in self.e: a[u].append(v);a[v].append(u)
        assert max(map(len,a),default=0)<=3
        if bipartite:
            color={}
            for v in range(len(a)):
                if v in color: continue
                color[v]=0; stack=[v]
                while stack:
                    u=stack.pop()
                    for w in a[u]:
                        if w in color: assert color[u]!=color[w]
                        else: color[w]=1-color[u];stack.append(w)
        return a

def compile_graph(d,edges,q,tables):
    l=(q-1).bit_length(); g=Graph(); incidence=[[] for _ in range(d)]
    for e,(u,v) in enumerate(edges):
        for k in range(l):
            incidence[u].append((e,k));incidence[v].append((e,k))
    rails={}
    for v in range(d):
        B=len(incidence[v]); R=2**B
        for b in incidence[v]:
            for s in range(2):
                a=[g.vertex() for _ in range(R+2)]
                for x,y in zip(a,a[1:]):g.eq(x,y)
                rails[v,b,s]=a
        for row,pat in enumerate(product(range(2),repeat=B)):
            labels=tuple(sum(pat[i+k] << (l-1-k) for k in range(l)) for i in range(0,B,l))
            valid=all(x<q for x in labels)
            T=tables[v][labels] if valid else 0
            ss=[g.vertex(T-1)]+[g.vertex() for _ in range(max(0,B-1))]
            if valid: g.variables[v,labels]=ss[0]
            for x,y in zip(ss,ss[1:]):g.eq(x,y)
            for i,b in enumerate(incidence[v]):g.edge(ss[i],rails[v,b,1-pat[i]][row+1])
    for e,(u,v) in enumerate(edges):
        for k in range(l):
            b=(e,k);p,m=(rails[u,b,s][0] for s in range(2));a=g.vertex(-1)
            g.edge(p,m);g.edge(p,a);g.edge(m,a)
            for s in range(2):g.eq(rails[u,b,s][-1],rails[v,b,s][0])
    g.check();return g

def subdivide(g,lam=None):
    h=Graph(); degrees=list(map(len,g.check()))
    if lam is None:
        for z in g.z:h.vertex(z)
        for u,v in g.e:h.path(u,v,[-1]*3)
        scale=(-1)**len(g.e)
    else:
        r=lam/(lam+1);A=1-1/(lam*lam)
        for z,d in zip(g.z,degrees):h.vertex(z/r**d)
        for u,v in g.e:h.path(u,v,[-1/(lam*lam)])
        scale=A**len(g.e)
    h.variables=g.variables.copy();h.check(True);return h,scale

def eval_partition(g,lam=0,p=None):
    """Factor elimination, min-degree order; entries are exact ints or fractions."""
    n=len(g.z);adj=[set(x) for x in g.check()]; active=set(range(n));fs=[{} for _ in range(n)];factors={};counter=0
    def red(x):return x if p is None else (x.numerator*pow(x.denominator,-1,p) if isinstance(x,F) else x)%p
    def add(scope,table):
        nonlocal counter
        k=counter;counter+=1;factors[k]=(scope,table)
        for v in scope:fs[v][k]=None
    for v,z in enumerate(g.z):add((v,),[1,red(z)])
    for u,v in g.e:add((u,v),[1,1,1,red(lam)])
    result=1;maxw=0
    while active:
        v=min(active,key=lambda i:(len(adj[i]),i));neighbors=tuple(sorted(adj[v]));maxw=max(maxw,len(neighbors));idx={x:i for i,x in enumerate(neighbors)};idx[v]=len(neighbors)
        old=[]
        for k in list(fs[v]):
            sc,tab=factors.pop(k)
            for u in sc:del fs[u][k]
            old.append((tuple(idx[u] for u in sc),tab))
        vals=[]
        for mask in range(1<<len(neighbors)):
            total=0
            for b in range(2):
                m=mask|(b<<len(neighbors));z=1
                for sc,tab in old:
                    z*=tab[sum(((m>>i)&1)<<j for j,i in enumerate(sc))]
                    if not z:break
                total+=z
            vals.append(red(total))
        if neighbors:add(neighbors,vals)
        else:result=red(result*vals[0])
        for u in neighbors:adj[u].remove(v);adj[u].update(set(neighbors)-{u})
        active.remove(v)
    return result,maxw

def state_sum(d,edges,q,tables):
    ans=0
    for a in product(range(q),repeat=len(edges)):
        w=1
        for v in range(d):w*=tables[v][tuple(a[i] for i,e in enumerate(edges) if v in e)]
        ans+=w
    return ans

def matmul(A,B):return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def pathmat(M,z):
    T=M
    for a in z:T=matmul(matmul(T,[[1,0],[0,a]]),M)
    return T

def direct(g,lam):
    return sum(prod(g.z[v] for v in range(len(g.z)) if (a>>v)&1)*prod(lam if (a>>u)&1 and (a>>v)&1 else 1 for u,v in g.e) for a in range(1<<len(g.z)))
def prod(xs):
    a=1
    for x in xs:a*=x
    return a

def approximate(g,lam,L):
    a=g.check()
    def ratio(active,z,v,depth):
        if depth==0:return z[v]
        rem=active-{v}; zz=z.copy();r=z[v]
        for u in sorted(set(a[v]) & rem):
            x=ratio(rem,zz,u,depth-1);r*= (1+lam*x)/(1+x);zz[u]*=lam
        return r
    active=set(range(len(a)));Z=F(1)
    for v in range(len(a)):
        Z*=1+ratio(active,list(map(F,g.z)),v,L);active.remove(v)
    return Z

def main():
    M=[[1,1],[1,0]]
    assert pathmat(M,[-1,-1,1,-1,-1])==[[1,0],[0,1]]
    assert pathmat(M,[-1,-1,-1])==[[-1,-1],[-1,0]]
    for l in (F(1,2),F(2),F(7,5)):
        A=1-1/l**2;r=l/(l+1)
        assert pathmat([[1,1],[1,l]],[-1/l**2])==[[A,A*r],[A*r,0]]
    print('PASS: integral equality, hard-core subdivision and rational soft edge identities')
    rng=random.Random(20261202)
    for d,edges,q in [(1,[],3),(2,[(0,1)],2),(2,[(0,1)],3),(3,[(0,1),(1,2)],2),(3,[(0,1),(1,2),(0,2)],2)]:
        tables=[{a:rng.randrange(-3,5) for a in product(range(q),repeat=sum(v in e for e in edges))} for v in range(d)]
        expected=state_sum(d,edges,q,tables);g=compile_graph(d,edges,q,tables)
        actual,w=eval_partition(g);assert actual==expected,(expected,actual)
        for p in (2,3,5,7): assert eval_partition(g,p=p)[0]==expected%p
        h,scale=subdivide(g);assert eval_partition(h)[0]==scale*expected
        if d<=2:
            h,scale=subdivide(g,F(2));assert eval_partition(h,F(2))[0]==scale*expected
        print(f'PASS: d={d}, edges={len(edges)}, q={q}, |K|={len(g.z)}, elimination width={w}, expected={expected}; mod 2,3,5,7 and bipartite subdivision'+('; rational soft' if d<=2 else ''))
    # Independent exact test of positive auxiliary interpolation and product isolation.
    g=Graph()
    for z in (F(2),F(1),F(1),F(1)):g.vertex(z)
    for u,v in [(0,1),(1,2),(2,3),(3,0)]:g.edge(u,v)
    star=[F(-1,4),F(-2),F(3,2)];points=[F(j,40) for j in range(4)];vals=[]
    for t in points:
        g.z[1:]=[1+t*(x-1) for x in star];assert all(F(1,2)<z<F(3,2) for z in g.z[1:]);vals.append(direct(g,F(2)))
    betas=[prod((1-b)/(a-b) for b in points if a!=b) for a in points]
    g.z[1:]=star;assert sum(a*b for a,b in zip(vals,betas))==direct(g,F(2))
    print('PASS: exact positive-field extrapolation (four interpolation points)')
    for lam in (F(1,2),F(2),F(7,5),F(7)):
        g.z=[F(3,2),F(2,3),F(4,5),F(5,4)];exact=direct(g,lam)
        assert approximate(g,lam,4)==exact
        # On a graph of 4 vertices, depth 4 is exact. Shorter runs need not be.
        short=approximate(g,lam,2)
        assert abs(short/exact-1)<F(1,2)
    print('PASS: deletion-ratio recursion and truncated approximation on a cycle')
    print('All finite checks passed. These tests do not verify the imported asymptotic lower bounds.')
if __name__=='__main__':main()
