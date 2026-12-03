#!/usr/bin/env python3
"""Exact integer finite regression tests for the regular-factor reductions.

No dependencies beyond Python 3.10+. This is not a formal proof or a test of
large-scale PSD rank. The construction, slack identity, and parity repair are
checked using integer arithmetic only.
"""
from itertools import combinations, product
from collections import Counter
from random import Random
import json


def degrees(n, edges):
    ans = [0] * n
    for i, j in edges:
        assert 0 <= i < j < n
        ans[i] += 1
        ans[j] += 1
    return ans


def balanced_graph(target):
    """Simple graph with a prescribed almost-regular degree vector."""
    w = len(target)
    assert max(target)-min(target) <= 1 and sum(target) % 2 == 0
    edges = set(list(combinations(range(w), 2))[:sum(target)//2])
    deg = degrees(w, edges)
    changes = 0
    while max(deg)-min(deg) >= 2:
        u, v = deg.index(max(deg)), deg.index(min(deg))
        for z in range(w):
            if z not in (u,v) and tuple(sorted((u,z))) in edges and tuple(sorted((v,z))) not in edges:
                edges.remove(tuple(sorted((u,z))))
                edges.add(tuple(sorted((v,z))))
                deg[u] -= 1
                deg[v] += 1
                changes += 1
                break
        else:
            raise AssertionError('missing balancing transfer')
    assert Counter(deg) == Counter(target)
    perm = dict(zip(sorted(range(w), key=lambda j: (deg[j],j)),
                    sorted(range(w), key=lambda j: (target[j],j))))
    result = {tuple(sorted((perm[i],perm[j]))) for i,j in edges}
    assert degrees(w,result) == target
    return result, changes


def background(n, d):
    m = 2*(n//4)
    w = n-m
    assert 1 <= d <= (n-1)//2 and n*d%2==0
    r = d-1
    cross = {(i,m+(i*r+t)%w) for i in range(m) for t in range(r)}
    crossdeg = degrees(n,cross)
    internal, moves = balanced_graph([d-crossdeg[j] for j in range(m,n)])
    b = cross | {(i+m,j+m) for i,j in internal}
    assert degrees(n,b) == [d-1]*m+[d]*w
    assert all(j >= m for i,j in b)
    return m,b,moves


def perfect_matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    u = vertices[0]
    for k in range(1,len(vertices)):
        v = vertices[k]
        for rest in perfect_matchings(vertices[1:k]+vertices[k+1:]):
            yield rest | {(u,v)}


def cut(edges, s):
    return {e for e in edges if (e[0] in s) != (e[1] in s)}


def test_graphs():
    sizes = 0
    degree_instances = 0
    balancing_moves = 0
    identities = 0
    for n in range(4,61):
        sizes += 1
        all_edges = set(combinations(range(n),2))
        for d in range(1,n-1):
            if n*d%2:
                continue
            degree_instances += 1
            comp = d > (n-1)//2
            d0 = n-1-d if comp else d
            m,b,moves = background(n,d0)
            balancing_moves += moves
            canonical = frozenset((i,i+1) for i in range(0,m,2))
            g = b | canonical
            assert degrees(n,all_edges-g if comp else g) == [d]*n
            if n > 16:
                continue
            # Exhaustively check ALL matchings and odd sets in the free block.
            matchings = list(perfect_matchings(tuple(range(m))))
            gs = []
            for match in matchings:
                g = b | match
                g = all_edges-g if comp else g
                assert degrees(n,g)==[d]*n
                gs.append(g)
            for mask in range(1,1<<m):
                if mask.bit_count()%2==0:
                    continue
                s = {i for i in range(m) if (mask>>i)&1}
                delta = cut(all_edges,s)
                f = cut(b,s)
                if comp:
                    f = delta-f
                assert (d*len(s)+len(f))%2==1
                values = []
                for match,g in zip(matchings,gs):
                    mismatch = len((g&delta)^f)
                    expected = len(cut(match,s))
                    assert mismatch == expected and mismatch%2==1
                    values.append(mismatch)
                    # Every shifted entry is exactly the source entry since
                    # their common -1+rho offset cancels.
                    identities += 1
                assert min(values)==1
    return dict(graph_sizes=sizes, degree_instances=degree_instances,
                balancing_moves=balancing_moves, embedded_slack_identities=identities)


def parity_repair(z, p, scale, forbidden):
    """All coordinates are scaled by integer scale; exact L1 distance."""
    def dist(x,f):
        return sum(abs(a-b) for a,b in zip(x,f))
    t,f = min((dist(z,f),f) for f in forbidden)
    deficit = max(0,scale-t)
    y = list(z)
    remain = deficit
    for i,fi in enumerate(f):
        if not remain:
            break
        if fi == 0:
            take = min(remain,scale-y[i]); y[i] += take
        else:
            take = min(remain,y[i]); y[i] -= take
        remain -= take
    assert remain==0
    assert all(0<=a<=scale for a in y)
    assert dist(z,y)==deficit
    assert all(dist(y,g)>=scale for g in forbidden)
    # Membership follows from the forbidden inequalities (paper Lemma 4.1).
    return deficit


def test_parity():
    count = 0
    repaired = 0
    rng = Random(126131)
    scale = 4
    for q in range(1,9):
        for p in (0,1):
            forbidden = [v for v in product((0,scale),repeat=q) if (sum(v)//scale)%2!=p]
            if q<=5:
                grid = product(range(scale+1),repeat=q)
            else:
                grid = (tuple(rng.randrange(scale+1) for _ in range(q)) for _ in range(2000))
            for z in grid:
                repaired += parity_repair(z,p,scale,forbidden)>0
                count += 1
    return dict(parity_grid_points=count, positive_repairs=repaired)


if __name__=='__main__':
    out = {**test_graphs(), **test_parity(), 'status':'PASS'}
    print(json.dumps(out,indent=2,sort_keys=True))
