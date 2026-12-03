#!/usr/bin/env python3
"""Exact finite checks for the adaptive witness construction, not a proof assistant.
Run: python3 verify.py > verification.txt
"""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil


def forms(k):
    # Normalize x=0,z=1,y=t. Each form is a*t+b.
    return [(0,0),(1,0),(0,1)] + [f for j in range(2,k)
        for f in [(j,0),(0,j),(1-j,j)]]


def collision_check(k):
    fs = forms(k)
    assert len(fs) == len(set(fs)) == 3*k-3
    ratios = set()
    for (a,b),(c,d) in combinations(fs,2):
        if a != c:
            t = Q(d-b,a-c)
            if 0<t<1:
                ratios.add(t)
    counts = [(len({a*t+b for a,b in fs}),t) for t in ratios]
    minimum,witness = min(counts) if counts else (len(fs),None)
    v = (3*k+1)//2
    assert minimum >= v
    assert Q(2,3*k-4)*(v-1)>1
    assert Q(2,3*k-4)<Q(1,k-1)
    return len(ratios),minimum,witness,v


def ap(u,v,k):
    return tuple(u+i*(v-u) for i in range(k))


def graph_on(R,k):
    return {pair for pair in combinations(sorted(R),2)
            if all(z in R for z in ap(*pair,k))}


def triangles(R,E):
    return [tri for tri in combinations(sorted(R),3)
            if all(pair in E for pair in combinations(tri,2))]


def obstruction_check(N,k):
    full = list(range(1,N+1))
    graphs = triangle_total = aps_checked = 0
    max_loss = 0
    for mask in range(1<<N):
        R = {v for i,v in enumerate(full) if mask>>i&1}
        E = graph_on(R,k)
        T = triangles(R,E)
        deleted = {tri[0] for tri in T}
        A = R-deleted
        F = {pair for pair in E if set(pair)<=A}
        assert len(deleted)<=len(T)
        assert not triangles(A,F)
        for u,v in combinations(sorted(A),2):
            if all(z in A for z in ap(u,v,k)):
                assert (u,v) in F
                aps_checked += 1
        graphs += 1
        triangle_total += len(T)
        max_loss = max(max_loss,len(deleted))
    return graphs,triangle_total,aps_checked,max_loss


if __name__ == '__main__':
    print('Exact rational normalized collision geometry')
    print('k,number_of_collision_ratios,minimum_union,example_ratio,proved_lower_bound')
    for k in range(3,31):
        print(k,*collision_check(k),sep=',')
    print('\nExhaustive vertex-subset deletion checks')
    print('N,k,subsets,triangle_total,remaining_APs_checked,max_loss')
    for k in range(3,8):
        print(11,k,*obstruction_check(11,k),sep=',')
    print('\nPASS: exact finite checks completed. No quantitative Szemeredi input tested.')
