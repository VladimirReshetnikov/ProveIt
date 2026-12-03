#!/usr/bin/env python3
"""Exact finite checks and graph reduction generators; Python 3, stdlib only.

No asymptotic ranks are computed, and no imported theorem is verified here.
Run without arguments for the verification suite, or use --help.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path
import argparse
import json
import random


def edge(u, v):
    assert u != v
    return tuple(sorted((u, v)))


def missed(edges, colors):
    return sum(colors[u] == colors[v] for u, v in edges)


def check_graph(n, edges):
    assert all(0 <= u < v < n for u, v in edges)
    assert len(set(edges)) == len(edges)
    degrees = Counter(x for e in edges for x in e)
    return max(degrees.values(), default=0)


def equality(a, b, p, q):
    return [edge(a,p), edge(a,q), edge(b,p), edge(b,q), edge(p,q)]


def simplify(n, occurrences):
    out = []
    for u,v in occurrences:
        x,p,q = range(n,n+3)
        n += 3
        out += equality(u,x,p,q) + [edge(x,v)]
    check_graph(n,out)
    return n,out


def mgg(k):
    """Undirected multigraph occurrences of four permutations and their inverses.
    Loops are retained here and count twice toward degree.
    """
    def idx(x,y): return (x % k)*k + (y % k)
    return [(idx(x,y),idx(a,b)) for x in range(k) for y in range(k)
            for a,b in [(x+2*y,y),(x+2*y+1,y),(x,y+2*x),(x,y+2*x+1)]]


def bound_degree(n, occurrences):
    ends = defaultdict(list)
    for i,(u,v) in enumerate(occurrences):
        ends[u].append((i,0)); ends[v].append((i,1))
    copies = {}; exp_edges = []; attached = {}; next_id=0
    for v,slots in sorted(ends.items()):
        k = isqrt(len(slots)-1)+1
        vs = list(range(next_id,next_id+k*k)); next_id+=k*k
        copies[v] = vs
        attached.update(zip(slots,vs))
        exp_edges += [(vs[a],vs[b]) for a,b in mgg(k) if a!=b]
    external = [edge(attached[i,0],attached[i,1]) for i in range(len(occurrences))]
    out = external.copy()
    for a,b in exp_edges:
        p,q=next_id,next_id+1; next_id+=2
        out+=equality(a,b,p,q)
    assert check_graph(next_id,out)<=17
    assert len(out)<=161*len(occurrences)
    return next_id,out,copies,exp_edges,external


def triangle_expand(n, edges):
    check_graph(n,edges)
    m=len(edges)
    triangles = [(u,v,n+i) for i,(u,v) in enumerate(edges)]
    out = list(edges) + [edge(v,z) for u,w,z in triangles for v in (u,w)]
    check_graph(n+m,out)
    return n+m,out,triangles


def maxcut(n,edges,k):
    return len(edges)-min(missed(edges,c) for c in product(range(k),repeat=n))


def suite():
    h=Q(1,40); eps=h*h; L=Q(3,4)-h-eps
    B=Q(61,30); eta=B-2; lam=4*L/3
    K=1-lam*lam+eta*B/2
    f=lambda a:(1-a)*(a-eta)/2
    assert L==Q(1159,1600) and lam==Q(1159,1200)
    assert K==Q(145519,1440000)
    assert f(Q(2,5))==Q(11,100)
    assert f(B/3)==Q(841,8100)
    assert min(f(Q(2,5)),f(B/3))-K==Q(35929,12960000)>0
    assert Q(3,5)<L
    assert Q(1,500000)<Q(1,2*192000)
    assert Q(1,60000000)<Q(1,2*25760000)
    assert 1600*120==192000 and 1600*16100==25760000
    print('Rounding constants and promise gaps: exact rational assertions passed.')
    print('Strict margin:', f(B/3)-K)

    eq=equality(0,1,2,3); sg=simplify(2,[(0,1)])[1]
    for a,b in product(range(3),repeat=2):
        assert min(missed(eq,(a,b,p,q)) for p,q in product(range(3),repeat=2)) == (a!=b)
        assert min(missed(sg,(a,b,x,p,q)) for x,p,q in product(range(3),repeat=3)) == (a==b)
    print('Equality and simple-occurrence gadgets: all nine terminal color pairs checked.')

    for k in range(1,4):
        ed=mgg(k); n=k*k
        assert set(Counter(x for e in ed for x in e).values())=={8}
        for j in range(1,n//2+1):
            for subset in combinations(range(n),j):
                S=set(subset); cut=sum((a in S)!=(b in S) for a,b in ed)
                assert 5*cut>=2*j
    print('MGG expander construction: degree and expansion checked for k=1,2,3.')

    tests=0
    for n in range(1,5):
        candidates=list(combinations(range(n),2))
        for mask in range(1<<len(candidates)):
            ed=[e for i,e in enumerate(candidates) if mask>>i&1]
            m=len(ed); N,E,T=triangle_expand(n,ed)
            assert maxcut(N,E,2)==2*m
            for c in product(range(3),repeat=n):
                X=m-missed(ed,c)
                # Independent optimization over each private triangle vertex.
                best=sum(max((c[u]!=c[v])+(c[u]!=z)+(c[v]!=z) for z in range(3)) for u,v in ed)
                assert best==2*m+X
            tests+=1
    print(f'Triangle expansion: all {tests} labelled simple graphs on up to four vertices checked.')

    rng=random.Random(123)
    for trial in range(100):
        n=1+rng.randrange(7); r=1+rng.randrange(30)
        oc=[(rng.randrange(n),rng.randrange(n)) for _ in range(r)]
        N,E,copies,exp,external=bound_degree(n,oc)
        for _ in range(10):
            c=[rng.randrange(3) for _ in range(N)]
            colors=[0]*n
            for v,vs in copies.items():
                colors[v]=Counter(c[x] for x in vs).most_common(1)[0][0]
                S=set(vs)
                Bv=sum(c[a]!=c[b] for a,b in exp if a in S)
                assert sum(c[x]!=colors[v] for x in vs)<=5*Bv
            assert missed(oc,colors)<=5*missed(E,c)
        Hn,He,_=triangle_expand(N,E)
        assert check_graph(Hn,He)<=34
    print('Bounded-degree reduction: 100 deterministic random inputs; 1,000 rounding checks.')
    print('All finite verification checks passed. These do not verify asymptotic-rank or imported theorems.')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,help='JSON {"n": vertex_count, "edges": [[u,v],...]}')
    ap.add_argument('--mode',choices=['direct','simple','bounded'],default='direct')
    ap.add_argument('--output',type=Path)
    a=ap.parse_args()
    if not a.input:
        suite(); return
    data=json.loads(a.input.read_text()); n=int(data['n']); ed=[tuple(e) for e in data['edges']]
    if not all(len(e)==2 and all(isinstance(x,int) and 0<=x<n for x in e) for e in ed):
        raise ValueError('invalid endpoints')
    if a.mode=='direct': ed=[edge(*e) for e in ed]
    elif a.mode=='simple': n,ed=simplify(n,ed)
    else: n,ed,*_=bound_degree(n,ed)
    N,E,T=triangle_expand(n,ed)
    out={'mode':a.mode,'base_vertex_count':n,'base_edges':ed,'vertex_count':N,'edges':E,
         'designated_triangles':T,'m':len(T),'maxcut':2*len(T),'maximum_degree':check_graph(N,E)}
    if n<=10:
        C=maxcut(n,ed,3); m=len(T)
        out.update(max3cut_base=C,deficit=m-C,
                   conditional_gamma_interval=[str(max(Q(2*m),Q(9*m,4)-Q(3*(m-C),4))),str(Q(9*m,4)-Q(m-C,1600))])
    s=json.dumps(out,indent=2)+'\n'
    if a.output: a.output.write_text(s)
    else: print(s,end='')

if __name__=='__main__': main()
