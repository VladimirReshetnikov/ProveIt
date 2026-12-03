#!/usr/bin/env python3
"""Finite sanity checks for paper.tex. Python 3 standard library only.

These checks validate parameter arithmetic, all small set partitions, and the
finite word/type and path identities. They are not a formal proof of the
analytic statements or the imported Euclidean spectral theorem.
"""
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, isqrt, log


def partitions(n):
    """Restricted-growth words representing each set partition once."""
    def go(prefix, largest):
        if len(prefix) == n:
            yield prefix
            return
        for v in range(largest + 2):
            yield from go(prefix + (v,), max(largest, v))
    yield from go((0,), 0)


def path_in_quotient(p):
    """Return a shortest quotient path as original edge indices (0-based)."""
    if p[0] == p[-1]:
        return []
    nbr = {i: [] for i in set(p)}
    for i, (u, v) in enumerate(zip(p, p[1:])):
        if u != v:
            nbr[u].append((v, i))
            nbr[v].append((u, i))
    queue = deque([(p[0], [])]); seen = {p[0]}
    while queue:
        u, path = queue.popleft()
        for v, i in nbr[u]:
            if v not in seen:
                if v == p[-1]:
                    return path + [i]
                seen.add(v)
                queue.append((v, path + [i]))
    raise AssertionError('quotient of a connected path disconnected')


def cut_capacity(weights, mask):
    return sum(w for (u, v), w in weights.items()
               if ((mask >> u) ^ (mask >> v)) & 1)


def mincut(weights, vertices, s, t):
    return min(cut_capacity(weights, mask) for mask in range(1 << vertices)
               if (mask >> s) & 1 and not (mask >> t) & 1)


def maxflow(weights, vertices, s, t):
    """Independent Edmonds--Karp check with integral residual capacities."""
    res = [[0]*vertices for _ in range(vertices)]
    for (u,v), w in weights.items():
        res[u][v] += w; res[v][u] += w
    value = 0
    while True:
        parent = {s: None}; queue = deque([s])
        while queue and t not in parent:
            u = queue.popleft()
            for v in range(vertices):
                if v not in parent and res[u][v] > 0:
                    parent[v] = u; queue.append(v)
        if t not in parent:
            return value
        v = t; route = []
        while v != s:
            u = parent[v]; route.append((u,v)); v = u
        delta = min(res[u][v] for u,v in route)
        for u,v in route:
            res[u][v] -= delta; res[v][u] += delta
        value += delta


def types(n, j):
    if j == 1:
        yield (n,)
    else:
        for a in range(n+1):
            for tail in types(n-a, j-1):
                yield (a,) + tail


def aggregate(graphs, counts):
    w = Counter()
    for g, n in zip(graphs, counts):
        for e, c in g.items():
            w[e] += n*c
    return w


def finite_wire_checks():
    graphs = [Counter({(0,1): 1,(1,3): 1}),
              Counter({(0,2): 2,(1,2): 1}),
              Counter({(2,3): 1})]
    q = 3
    print('General three-branch graph example (q=3; terminals 0,3):')
    for n in range(1, 8):
        a = 0
        for word in product(range(len(graphs)), repeat=n):
            counts = tuple(word.count(i) for i in range(len(graphs)))
            w = aggregate(graphs,counts)
            c = mincut(w,4,0,3)
            assert c == maxflow(w,4,0,3)
            a += q**c
        b = 0
        for count in types(n,len(graphs)):
            w = aggregate(graphs,count)
            multiplicity = factorial(n)
            denom = 1
            for c in count:
                denom *= factorial(c)
            multiplicity //= denom
            b += multiplicity*q**mincut(w,4,0,3)
        assert a == b
        print(f'  n={n}: L_n={a:>8}, log_q(L_n)/n={log(a,q)/n:.6f}')


def grouping_checks():
    checked = 0
    for m in range(2, 7):
        for s in range(1,m):
            for p in partitions(m+1):
                if len(set(p)) > s+1:
                    continue
                path = path_in_quotient(p)
                assert len(path) <= s and len(set(path)) == len(path)
                # Complete a quotient path to an available s-edge branch.
                branch = set(path)
                for e in range(m):
                    if len(branch) < s:
                        branch.add(e)
                assert len(branch) == s and set(path) <= branch
                checked += 1
    print(f'Path quotient branch witnesses: {checked} partitions checked.')
    checked = 0
    for d in range(1, 6):
        N = d+2; M = comb(N,2); ell = 2*(N-1); a = ell*M-1
        assert Fraction(ell,2*(N-1)) == 1
        assert Fraction(a,ell*M) + Fraction(N-1,N*ell*M) < 1
        for p in partitions(N):
            if len(set(p)) == N:
                continue
            C = sum(p[i] != p[j] for i,j in combinations(range(N),2))
            assert C <= M-1 and ell*C <= a
            checked += 1
    print(f'Consecutive-dimensional proper-grouping certificates: {checked}.')
    checked = 0
    for N in range(2, 8):
        for p in partitions(N):
            reps = [p.index(i) for i in sorted(set(p))]
            star = [(reps[0], v) for v in reps[1:]]
            assert len(star) == len(set(p))-1
            assert len({p[u] for e in star for u in e}) == len(reps) or len(reps)==1
            checked += 1
    print(f'Complete-graph star grouping certificates: {checked}.')


def path_rate_checks():
    checked = 0
    for m in range(2, 6):
        for s in range(1,m):
            subsets = list(combinations(range(m),s)); J = len(subsets)
            assert J == comb(m,s)
            assert all(sum(e in I for I in subsets) == comb(m-1,s-1)
                       for e in range(m))
            for n in range(1,5):
                q = 2
                total = 0
                for word in product(subsets, repeat=n):
                    cnt = [sum(e in I for I in word) for e in range(m)]
                    assert sum(cnt) == n*s
                    total += q**min(cnt)
                # L_n <= J^n q^(ns/m); raise to m to avoid real arithmetic.
                assert total**m <= J**(n*m)*q**(n*s)
                checked += 1
            # One occurrence of every subset gives exact balanced capacities.
            assert J*s == m*comb(m-1,s-1)
    print(f'Exact finite path sums / upper bounds: {checked} instances checked.')
    m,s,b = 4,1,8
    assert Fraction(s,m)+Fraction(1,b) == Fraction(3,8)
    print('Paper example: m=4, s=1, q=4^8; rate = 3/8 exactly.')


def cube_checks():
    # Ordered pairs at Hamming distance h: 2^D binom(D,h).
    for D in range(1,8):
        N = 1 << D
        counts = Counter((x^y).bit_count() for x,y in combinations(range(N),2))
        assert all(counts[h] == N*comb(D,h)//2 for h in range(1,D+1))
        assert sum(counts.values()) == comb(N,2)
    # Exact rational certificate using a perfect-square detecting dimension.
    k,d,eps = 3,2,Fraction(1,4)
    c = max(k-1, isqrt(2*d-1)+1)
    sqrt_D = 17; D = sqrt_D**2; b = 17
    bound = Fraction(c,b)+Fraction(c,sqrt_D)
    assert c*c >= 2*d and D > (2*c/eps)**2 and b > 2*c/eps
    assert bound < eps
    print('Cube distance multiplicities checked for D=1,...,7.')
    print(f'Explicit unbounded-gap certificate: k={k}, d={d}, c={c}, D={D}, b={b}, rate <= {bound} < {eps}.')
    print('  N=2^289, q=binom(N,2)^17 (symbolic; no dense tensor constructed).')


if __name__ == '__main__':
    grouping_checks()
    path_rate_checks()
    finite_wire_checks()
    cube_checks()
    print('All finite checks passed.')
