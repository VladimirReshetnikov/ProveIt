#!/usr/bin/env python3
"""Exact checks of the signed hard-core tile and path identities.
Requires Python 3.10+ and networkx.  No source theorem is checked by this script.
"""
from itertools import product, permutations
from fractions import Fraction as F
from collections import defaultdict
import networkx as nx
import json
from pathlib import Path

PORTS = ('W','N','E','S')

class Graph:
    def __init__(self):
        self.g=nx.Graph(); self.w={}; self.sign=1; self.counter=0
    def vertex(self, name=None, weight=1):
        if name is None:
            name=f'i{self.counter}'; self.counter+=1
        assert name not in self.w
        self.g.add_node(name); self.w[name]=weight
        return name
    def edge(self,a,b):
        assert a!=b and not self.g.has_edge(a,b)
        self.g.add_edge(a,b)
    def or_gate(self,ports):
        c=self.vertex(weight=-1)
        for a in ports:self.edge(a,c)
    def exact_one(self,ports):
        for i,a in enumerate(ports):
            for b in ports[i+1:]:self.edge(a,b)
        self.or_gate(ports)
    def nand(self,x,y,z):
        self.or_gate([x,z]);self.or_gate([y,z])
        neg=[]
        for a in (x,y,z):
            b=self.vertex(); self.exact_one([a,b]);neg.append(b)
        self.or_gate(neg)
    def wire(self,a,b):
        u=self.vertex(weight=-1);v=self.vertex(weight=-1)
        self.edge(a,u);self.edge(u,v);self.edge(v,b)
        self.w[b]*=-1;self.sign*=-1


def factors():
    result=[('one',('W','s','a')),('one',('N','s','b'))]
    def xor(x,y,z,label):
        u,v,w=(label+'_'+p for p in 'uvw')
        result.extend([('nand',(x,y,u)),('nand',(x,u,v)),
                       ('nand',(y,u,w)),('nand',(v,w,z))])
    xor('a','b','t','g1')
    xor('b','t','aa','g2')
    xor('a','t','bb','g3')
    result += [('one',('aa','E')),('one',('bb','S'))]
    return result


def outer_embedding(g,ports=PORTS):
    """Attach a wheel; the tile's connected interior must be outside the wheel."""
    g=g.copy();apex='__outer_apex__';assert apex not in g
    for a,b in zip(ports,ports[1:]+ports[:1]):g.add_edge(a,b)
    for a in ports:g.add_edge(a,apex)
    ok,emb=nx.check_planarity(g); assert ok
    return emb


def compile_tile(weight):
    fac=factors(); incidence=nx.Graph()
    for i,(_,vs) in enumerate(fac):
        for v in vs:incidence.add_edge(v,('factor',i))
    outer_embedding(incidence)
    G=Graph()
    for v in sorted({v for _,vs in fac for v in vs}):
        G.vertex(v,weight if v=='s' else 1)
    for kind,vs in fac:
        ps=[G.vertex() for _ in vs]
        for v,p in zip(vs,ps):G.wire(v,p)
        if kind=='one':G.exact_one(ps)
        else:G.nand(*ps)
    outer_embedding(G.g)
    # Split high-degree vertices in their planar cyclic orders.
    emb=outer_embedding(G.g); H=Graph(); endpoint={}; links=[]
    for v in G.g:
        neighbors=[u for u in emb.neighbors_cw_order(v) if u in G.g[v]]
        if len(neighbors)<=3:
            H.vertex(v,G.w[v]);
            for u in neighbors:endpoint[v,u]=v
        else:
            copies=[]
            for i,u in enumerate(neighbors):
                a=H.vertex(f'split:{v}:{i}',G.w[v] if i==0 else 1)
                endpoint[v,u]=a;copies.append(a)
            links.extend(zip(copies,copies[1:]))
    for v,u in G.g.edges:H.edge(endpoint[v,u],endpoint[u,v])
    H.sign=G.sign
    # Avoid collisions with retained i0, i1, ... vertices.
    H.counter=G.counter
    for a,b in links:H.wire(a,b)
    assert max(dict(H.g.degree()).values())<=3
    assert all(H.g.degree(p)==1 and H.w[p]==1 for p in PORTS)
    assert nx.is_connected(H.g.subgraph(set(H.g)-set(PORTS)))
    outer_embedding(H.g)
    return H


def elimination_order(g):
    adj={v:set(g[v]) for v in g};order=[];width=0
    while adj:
        v=min(adj,key=lambda u:(len(adj[u]),str(u)))
        nei=adj.pop(v);width=max(width,len(nei));order.append(v)
        for u in nei:
            adj[u].discard(v);adj[u].update(nei-{u})
    return order,width


def hc_partition(g,w,pins=None,order=None):
    pins=pins or {}; fs=defaultdict(list)
    if order is None:order,_=elimination_order(g)
    idx={v:i for i,v in enumerate(order)}
    def add(scope,table):
        fs[min(scope,key=idx.__getitem__)].append((scope,table))
    for v in g:
        add((v,),{(b,):((1 if b==0 else w[v]) if v not in pins or pins[v]==b else 0) for b in (0,1)})
    for u,v in g.edges:
        add((u,v),{(a,b):int(not(a and b)) for a,b in product((0,1),repeat=2)})
    total=1
    for v in order:
        factors=fs.pop(v)
        scope=tuple(sorted({u for ss,_ in factors for u in ss if u!=v},key=idx.__getitem__))
        positions={u:i for i,u in enumerate(scope+(v,))}
        maps=[([positions[u] for u in ss],tb) for ss,tb in factors]
        out={}
        for bs in product((0,1),repeat=len(scope)):
            val=0
            for b in (0,1):
                a=bs+(b,);term=1
                for pos,tb in maps:
                    term*=tb[tuple(a[i] for i in pos)]
                    if not term:break
                val+=term
            out[bs]=val
        if scope:add(scope,out)
        else:total*=out[()]
    return total


def verify_tile():
    result={}
    for x in (-3,0,1,5):
        G=compile_tile(x);order,width=elimination_order(G.g)
        for bits in product((0,1),repeat=4):
            a,b,c,d=bits
            want=sum(x**s for s in (0,1) if a+s==c and b+s==d)
            actual=hc_partition(G.g,G.w,dict(zip(PORTS,bits)),order)
            assert actual==G.sign*want,(x,bits,actual,G.sign,want)
        result[str(x)]={'vertices':len(G.g),'edges':G.g.number_of_edges(),
                        'signed_scalar':G.sign,'elimination_width':width,
                        'boundary_assignments_checked':16}
    return result


def perm(A):
    return sum(prod(A[i][j] for i,j in enumerate(p)) for p in permutations(range(len(A))))


def prod(xs):
    v=1
    for x in xs:v*=x
    return v


def tiled_graph(A):
    m=len(A);G=nx.Graph();weights={};scalar=1;pins={}
    for i,j in product(range(m),repeat=2):
        T=compile_tile(A[i][j]);scalar*=T.sign
        mapping={'W':('h',i,j),'E':('h',i,j+1),
                 'N':('v',i,j),'S':('v',i+1,j)}
        for v in T.g:
            u=mapping.get(v,('inner',i,j,v));mapping[v]=u
            if u not in weights:weights[u]=1;G.add_node(u)
            weights[u]*=T.w[v]
        for u,v in T.g.edges:G.add_edge(mapping[u],mapping[v])
    for i in range(m):pins['h',i,0]=0;pins['h',i,m]=1
    for j in range(m):pins['v',0,j]=0;pins['v',m,j]=1
    assert nx.check_planarity(G)[0]
    order,width=elimination_order(G)
    return hc_partition(G,weights,pins,order)*scalar,len(G),width


def tile_dp(A):
    # Scan rows. Column states record whether a 1 has already been selected.
    m=len(A);states={0:1}
    for row in A:
        nxt=defaultdict(int)
        for mask,weight in states.items():
            for j,x in enumerate(row):
                if not (mask>>j)&1:nxt[mask|(1<<j)]+=weight*x
        states=nxt
    return states[(1<<m)-1]


def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)]for i in range(2)]
def D(x):return [[1,0],[0,x]]
def scale(A,s):return [[s*x for x in row] for row in A]
def path(M,weights):
    A=M
    for w in weights:A=mm(mm(A,D(w)),M)
    return A


def verify_paths():
    M=[[1,1],[1,0]];I=[[1,0],[0,1]]
    assert mm(path(M,[-1,-1]),D(-1))==scale(I,-1)
    assert mm(mm(D(3),path(M,[1,-1,1])),D(3))==scale(M,3)
    assert path(M,[-2,1,-2])==scale(I,2)
    for k in range(1,10):
        weights=[1,-1,1]+[v for _ in range(k-1) for v in [1,-2,1,-2]]
        assert mm(mm(D(3),path(M,weights)),D(3))==scale(M,3*2**(k-1))
    for beta in (F(101,100),F(2),F(1,2),F(7,3)):
        B=[[F(1),F(1)],[F(1),beta]]
        a=1-beta**-2; r=(beta+1)/beta
        assert mm(mm(D(r),path(B,[-beta**-2])),D(r))==scale(M,a)
    return {'hard_core_lengths_checked':[4*k for k in range(1,10)],
            'soft_couplings_checked':['101/100','2','1/2','7/3']}


def main():
    out={'paths':verify_paths(),'tiles':verify_tile(),'assembled':[],'row_dp':[]}
    for A in ([[7]],[[2,-1],[3,4]],[[0,2],[5,0]]):
        val,n,w=tiled_graph(A);assert val==perm(A)
        out['assembled'].append({'matrix':A,'permanent':val,'vertices':n,'elimination_width':w})
    for A in ([[1,2,3],[4,-2,1],[2,5,0]],[[i-j for j in range(4)] for i in range(4)]):
        val=tile_dp(A);assert val==perm(A);out['row_dp'].append({'matrix':A,'permanent':val})
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
