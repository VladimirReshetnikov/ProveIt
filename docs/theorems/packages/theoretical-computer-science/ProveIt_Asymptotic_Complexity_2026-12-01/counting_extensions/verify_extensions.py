#!/usr/bin/env python3
"""Exact finite checks for path contraction and the all-length cycle filter.

No fast asymptotic backend is implemented. These checks use exhaustive
enumeration and validate the algebraic/structural reductions only.
"""
from fractions import Fraction
from itertools import combinations, permutations
from random import Random
import json

RNG = Random(20261201)
COUNTS = {"prefix_identities": 0, "path_cover_identities": 0,
          "feedback_bounds": 0, "all_length_filters": 0,
          "prefix_partition_identities": 0, "rank_unrank": 0,
          "all_length_conditioned_profiles": 0,
          "all_length_prefix_partitions": 0}

def hc(A):
    n = len(A)
    if n == 0:
        return 0
    ans = 0
    for p in permutations(range(1,n)):
        seq = (0,)+p
        w = 1
        for i in range(n):
            w *= A[seq[i]][seq[(i+1)%n]]
        ans += w
    return ans

def weight(A, seq):
    w = 1
    for x,y in zip(seq, seq[1:]):
        w *= A[x][y]
    return w

def required_hc(A, paths):
    n = len(A)
    edges = {(x,y) for p in paths for x,y in zip(p,p[1:])}
    ans = 0
    for p in permutations(range(1,n)):
        seq = (0,)+p
        cyc_edges = {(seq[i],seq[(i+1)%n]) for i in range(n)}
        if edges <= cyc_edges:
            w = 1
            for x,y in cyc_edges:
                w *= A[x][y]
            ans += w
    return ans

def contract(A, paths):
    used = {x for p in paths for x in p}
    objects = [tuple(p) for p in paths]
    objects += [(x,) for x in range(len(A)) if x not in used]
    return [[A[p[-1]][q[0]] for q in objects] for p in objects]

def beta(A):
    n = len(A)
    edges = [(i,j) for i in range(n) for j in range(i+1,n)
             if A[i][j] or A[j][i]]
    parent = list(range(n))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for x,y in edges:
        x,y = find(x),find(y)
        parent[x] = y
    c = len({find(x) for x in range(n)})
    return len(edges)-n+c

def detperm(A, sign):
    n = len(A)
    ans = 0
    for p in permutations(range(n)):
        w = 1
        for i in range(n):
            w *= A[i][p[i]]
        if sign and sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2:
            w = -w
        ans += w
    return ans

def minor(A, inds):
    return [[A[i][j] for j in inds] for i in inds]

def filter_value(A, d, root=0):
    n = len(A)
    others = [i for i in range(n) if i != root]
    ans = 0
    for k in range(n):
        for B in combinations(others,k):
            R = [i for i in range(n) if i not in B]
            red = minor(A,R)
            for i,v in enumerate(R):
                red[i][i] += d[v]
            ans += (-1)**k * detperm(minor(A,B),True)*detperm(red,False)
    return ans

def simple_cycles(A, d, root=0):
    n = len(A)
    others = [i for i in range(n) if i != root]
    ans = 0
    for k in range(n):
        for p in permutations(others,k):
            seq = (root,)+p
            w = weight(A,seq)*A[seq[-1]][root]
            used = set(seq)
            for v in range(n):
                if v not in used:
                    w *= d[v]
            ans += w
    # If the root itself is omitted, every vertex must be an inactive monomer.
    w = 1
    for x in d:
        w *= x
    return ans+w

def required_profile(A, root=0, paths=(), mandatory=()):
    n = len(A)
    forced = {(x,y) for p in paths for x,y in zip(p,p[1:])}
    mandatory = set(mandatory)
    out = [0]*(n+1)
    others = [i for i in range(n) if i != root]
    for k in range(n):
        for p in permutations(others,k):
            seq = (root,)+p
            edges = {(seq[i],seq[(i+1)%len(seq)]) for i in range(len(seq))}
            if not mandatory <= set(seq) or not forced <= edges:
                continue
            w = 1
            for x,y in edges:
                w *= A[x][y]
            out[len(seq)] += w
    return out

def feasible_cycles(A):
    n = len(A)
    out = []
    for p in permutations(range(1,n)):
        seq = (0,)+p
        if all(A[seq[i]][seq[(i+1)%n]] for i in range(n)):
            out.append(seq)
    return out

def prefix_count(A, p):
    return weight(A,p)*hc(contract(A,[p]))

def unrank(A,k):
    p = (0,)
    while len(p) < len(A):
        for v in range(len(A)):
            if v in p:
                continue
            c = prefix_count(A,p+(v,))
            if k >= c:
                k -= c
            else:
                p += (v,)
                break
        else:
            raise AssertionError("invalid rank")
    assert k == 0
    return p

def rank(A,p):
    ans = 0
    pref = (0,)
    for target in p[1:]:
        for v in range(target):
            if v not in pref:
                ans += prefix_count(A,pref+(v,))
        pref += (target,)
    return ans

for n in range(1,8):
    for trial in range(12):
        # Arbitrary signed sparse correction and small dense rank-two part.
        S = [[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1,n):
                if RNG.random() < 0.35:
                    S[i][j] = RNG.randrange(-2,3)
                    S[j][i] = RNG.randrange(-2,3)
        U = [[RNG.randrange(1,3) for _ in range(2)] for _ in range(n)]
        V = [[RNG.randrange(1,3) for _ in range(2)] for _ in range(n)]
        A = [[S[i][j]+sum(U[i][a]*V[j][a] for a in range(2))
              for j in range(n)] for i in range(n)]
        p = list(range(n))
        RNG.shuffle(p)
        for k in range(1,n+1):
            pref = p[:k]
            assert required_hc(A,[pref]) == weight(A,pref)*hc(contract(A,[pref]))
            COUNTS["prefix_identities"] += 1
            assert beta(contract(S,[pref])) <= beta(S)+(k>1)
            COUNTS["feedback_bounds"] += 1
            if k < n:
                assert prefix_count(A,pref) == sum(prefix_count(A,pref+[v])
                     for v in range(n) if v not in pref)
                COUNTS["prefix_partition_identities"] += 1
        # Split a permutation into disjoint forced paths.
        paths = []
        start = 0
        while start < n:
            stop = min(n,start+RNG.randrange(1,4))
            paths.append(p[start:stop])
            start = stop
        fixed = 1
        for path in paths:
            fixed *= weight(A,path)
        assert required_hc(A,paths) == fixed*hc(contract(A,paths))
        COUNTS["path_cover_identities"] += 1
        assert beta(contract(S,paths)) <= beta(S)+sum(len(p)>1 for p in paths)
        COUNTS["feedback_bounds"] += 1
        if n <= 6:
            d = [RNG.randrange(-2,3) for _ in range(n)]
            for t in [-2,0,1,3]:
                At = [[t*x for x in row] for row in A]
                assert filter_value(At,d) == simple_cycles(At,d)
                COUNTS["all_length_filters"] += 1
            mandatory = {i for i in range(n) if RNG.random()<0.35}
            for k in range(1,n+1):
                pref = p[:k]
                free = [i for i in range(n) if i not in pref]
                B = contract(A,[pref])
                required_objects = {j+1 for j,v in enumerate(free) if v in mandatory}
                reduced = required_profile(B,0,mandatory=required_objects)
                direct = required_profile(A,pref[0],[pref],mandatory)
                expected = [0]*(n+1)
                for ell in range(1,len(reduced)):
                    expected[ell+k-1] = weight(A,pref)*reduced[ell]
                assert direct == expected
                COUNTS["all_length_conditioned_profiles"] += 1
                partition = [0]*(n+1)
                if mandatory <= set(pref):
                    partition[k] = weight(A,pref)*A[pref[-1]][pref[0]]
                for v in free:
                    child = required_profile(A,pref[0],[pref+[v]],mandatory)
                    partition = [x+y for x,y in zip(partition,child)]
                assert direct == partition
                COUNTS["all_length_prefix_partitions"] += 1

for n in range(2,7):
    for trial in range(10):
        A = [[int(i!=j and RNG.random()<0.75) for j in range(n)] for i in range(n)]
        sols = feasible_cycles(A)
        for k,p in enumerate(sols):
            assert unrank(A,k) == p
            assert rank(A,p) == k
            COUNTS["rank_unrank"] += 1

print(json.dumps({"status":"PASS", "seed":20261201,"checks":COUNTS,
                  "scope":"Reduction identities only; no fast contraction backend."},indent=2))
