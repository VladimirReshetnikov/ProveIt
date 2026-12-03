#!/usr/bin/env python3
"""Exact finite consistency checks (not a formal proof of asymptotics)."""
from itertools import combinations
from math import gcd, comb
from functools import reduce
from fractions import Fraction


def forms(k, s):
    """Integer coefficient vectors, all with coordinate sum k-1."""
    out = []
    for i in range(s):
        v = [0]*s
        v[i] = k-1
        out.append(tuple(v))
    for i, h in combinations(range(s), 2):
        for j in range(1, k-1):
            v = [0]*s
            v[i], v[h] = k-1-j, j
            out.append(tuple(v))
    return out


def primitive(v):
    g = reduce(gcd, v, 0)
    if g:
        v = [x//g for x in v]
    return v


def rank(rows, s):
    """Fraction-free elimination over Q, using only integer arithmetic."""
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(s):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = primitive(v)
                break
            u = pivots[i]
            a, b = u[i], v[i]
            v = primitive([a*x-b*y for x,y in zip(v,u)])
    return len(pivots)


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def check_rank(k,s):
    fs = forms(k,s)
    m = len(fs)
    D = Fraction(2+(k-2)*s,2)
    assert m == 1+(s-1)*D
    count=0
    for n in range(1,m+1):
        for subset in combinations(fs,n):
            r=rank(subset,s)
            assert n <= r+(k-2)*comb(r,2), (k,s,subset,r)
            if n>1:
                assert r>=2
                ratio=Fraction(n-1,r-1)
                assert ratio<=D and (ratio<D or n==m)
            count+=1
    print(f'Rank bound and strict balance: k={k}, s={s}, {count:,} nonempty subsets PASS')


def check_collisions(k,s,N):
    fs=forms(k,s)
    D=Fraction(2+(k-2)*s,2)
    count=0
    degenerate=0
    min_slack=None
    for x in combinations(range(1,N+1),s):
        # Only integral witness sets can define a clique.
        if any((v-x[0])%(k-1) for v in x):
            continue
        groups={}
        for f in fs:
            groups.setdefault(dot(f,x),[]).append(f)
        equations=[]
        for group in groups.values():
            for g in group[1:]:
                equations.append(tuple(a-b for a,b in zip(g,group[0])))
        d=s-rank(equations,s)-1
        w=len(groups)
        assert 1<=d<=s-1
        assert w>=s+(k-2)*(d*s-comb(d+1,2))>=1+d*D
        if w<len(fs):
            degenerate+=1
            slack=w-1-d*D
            min_slack=slack if min_slack is None else min(min_slack,slack)
        count+=1
    print(f'Collision bound: k={k}, s={s}, N={N}, {count:,} integral tuples; {degenerate:,} degenerate; min degenerate slack={min_slack} PASS')


def endpoint_edges(A,k):
    return {(u,v) for u,v in combinations(sorted(A),2)
            if (v-u)%(k-1)==0 and all(u+j*((v-u)//(k-1)) in A for j in range(k))}


def cliques(A,edges,s):
    return [c for c in combinations(sorted(A),s) if all(pair in edges for pair in combinations(c,2))]


def check_deletion(k,s,N):
    count=0
    for mask in range(1<<N):
        R={i+1 for i in range(N) if mask&(1<<i)}
        edges=endpoint_edges(R,k)
        cs=cliques(R,edges,s)
        A=R-{c[0] for c in cs}
        new=endpoint_edges(A,k)
        assert len(R)-len(A)<=len(cs)
        assert not cliques(A,new,s)
        assert new<=edges
        for a in A:
            for d in range(1,1+(N-a)//(k-1)):
                ap=tuple(a+j*d for j in range(k))
                if set(ap)<=A:
                    assert (ap[0],ap[-1]) in new
        count+=1
    print(f'Deletion and blocking: k={k}, s={s}, N={N}, {count:,} subsets PASS')


def main():
    for k,s in [(3,3),(3,4),(3,5),(4,3),(4,4),(5,3)]:
        check_rank(k,s)
    for k,s,N in [(3,3,30),(3,4,30),(3,5,28),(4,3,30),(4,4,30),(4,5,32),(5,3,36),(5,4,36),(5,5,40)]:
        check_collisions(k,s,N)
    for k,s,N in [(3,3,12),(3,4,12),(4,3,12),(4,4,12)]:
        check_deletion(k,s,N)
    print('All checks passed. Finite tests do not certify the asymptotic arguments.')


if __name__=='__main__':
    main()
