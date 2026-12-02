#!/usr/bin/env python3
"""Exact arithmetic checks of the polynomial/grouping construction.
No spectral theorem is proved by this script. It checks its finite algebraic
inputs and evaluates rational wire-price witnesses from the paper.
Python 3.10+, standard library only.
"""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations
from math import prod
import argparse, json


def edges(n):
    return list(combinations(range(n), 2))


def add(p, q):
    r = defaultdict(int, p)
    for a, c in q.items(): r[a] += c
    return {a: c for a, c in r.items() if c}


def mul(p, q):
    r = defaultdict(int)
    for a, c in p.items():
        for b, d in q.items():
            r[tuple(x+y for x,y in zip(a,b))] += c*d
    return {a: c for a, c in r.items() if c}


def construction(n, m):
    E = edges(n)
    z = (0,)*len(E)
    variables = [tuple(int(i==j) for i in range(len(E))) for j in range(len(E))]
    D = {z: 1}
    for v in variables: D = mul(D, {v:1,z:-1})
    Ps = []
    for i in range(1,m+1):
        p = D
        for j in range(1,m+1):
            if i != j:
                f = {variables[0]:m+1,z:-(m+1+j)}
                p = mul(p,mul(f,f))
        Ps.append(p)
    def positive(p): return {a:c for a,c in p.items() if c>0}
    def negative(p): return {a:-c for a,c in p.items() if c<0}
    Ts = []
    for mask in range(1<<m):
        t = {z:2}
        for j,p in enumerate(Ps): t = add(t,positive(p) if mask>>j&1 else negative(p))
        Ts.append(t)
    return E, Ps, Ts


def partitions(n):
    # Restricted growth strings, every set partition exactly once.
    def rec(a):
        if len(a)==n:
            yield tuple(a)
        else:
            for j in range(max(a)+2): yield from rec(a+[j])
    yield from rec([0])


def coarsen(p, E, part):
    new_E = edges(max(part)+1)
    index = {e:i for i,e in enumerate(new_E)}
    dest = [None if part[u]==part[v] else index[tuple(sorted((part[u],part[v])))] for u,v in E]
    r=defaultdict(int)
    for a,c in p.items():
        b=[0]*len(new_E)
        for s,j in zip(a,dest):
            if j is not None: b[j]+=s
        r[tuple(b)]+=c
    return {a:c for a,c in r.items() if c}


def evaluate(p, x):
    return sum(c*prod(t**a for t,a in zip(x,k)) for k,c in p.items())


def witness(n,m,i,E):
    # Locations log_2(s_v) in [0,1], width 1.
    s=[Q(1),Q(m+1+i,m+1),Q(2)]
    s.extend(1+Q(j-3,(m+1)*(n-2)) for j in range(4,n+1))
    assert len(set(s))==n and min(s)==1 and max(s)==2
    return [max(s[u],s[v])/min(s[u],s[v]) for u,v in E]


def verify(n,m, detailed=False):
    E,Ps,Ts=construction(n,m)
    common_dims = [evaluate(Ts[0],[2 if v in e else 1 for e in E]) for v in range(n)]
    assert all(c>0 for t in Ts for c in t.values())
    count=sum(Ts[0].values())
    assert all(sum(t.values())==count for t in Ts)
    for t in Ts:
        assert [evaluate(t,[2 if v in e else 1 for e in E]) for v in range(n)]==common_dims
    num_part=0
    for part in partitions(n):
        if max(part)==n-1: continue
        num_part+=1
        assert all(not coarsen(p,E,part) for p in Ps)
        if detailed:
            g=coarsen(Ts[0],E,part)
            assert all(coarsen(t,E,part)==g for t in Ts)
    matrix=[]
    for i in range(1,m+1):
        x=witness(n,m,i,E)
        values=[evaluate(p,x) for p in Ps]
        assert values[i-1]>0 and all(v==0 for j,v in enumerate(values) if j!=i-1)
        fs=[evaluate(t,x) for t in Ts]
        assert all(v>=2 for v in fs)
        for mask,a in enumerate(fs):
            assert a==fs[0]+(values[i-1] if mask>>(i-1)&1 else 0)
        matrix.append(fs)
    # For each ordered pair, componentwise comparisons reproduce inclusion.
    for a in range(1<<m):
        for b in range(1<<m):
            assert all(row[a]>=row[b] for row in matrix)==((a&b)==b)
            if a!=b: assert any(row[a]!=row[b] for row in matrix)
    result={"n":n,"m":m,"tensors":len(Ts),"proper_partitions":num_part,"local_dimensions":common_dims,"graph_branches":count}
    if detailed:
        result["spectral_values_rows_witnesses_columns_bitmasks"]=[[str(v) for v in row] for row in matrix]
        result["rational_rate_gap_certificates"]=[{"witness":i+1,"low":str(row[0]),"high":str(row[1<<i]),"epsilon":str((row[1<<i]-row[0])/(row[1<<i]**2))} for i,row in enumerate(matrix)]
        result["polynomials"]={"edge_order_1_based":[[u+1,v+1] for u,v in E],"differences":[[[list(a),c] for a,c in sorted(p.items())] for p in Ps]}
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--n',type=int,default=3); ap.add_argument('--m',type=int,default=2)
    ap.add_argument('--suite',action='store_true')
    args=ap.parse_args()
    assert args.n>=3 and args.m>=1
    if args.suite:
        results=[verify(n,m) for n in range(3,6) for m in range(1,4)]
        print(json.dumps({"status":"passed","cases":results},indent=2))
    else:
        print(json.dumps(verify(args.n,args.m,True),indent=2))
