#!/usr/bin/env python3
"""Finite regression checks only; the asymptotic proofs are in paper.tex."""
from itertools import combinations, permutations
from math import factorial
from fractions import Fraction as F
from random import Random


def graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [0] * n
        for i, (a, b) in enumerate(edges):
            if mask >> i & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        yield tuple(adj)


def subsets(n):
    for mask in range(1 << n):
        yield tuple(i for i in range(n) if mask >> i & 1)


def bits(vertices):
    return sum(1 << i for i in vertices)


def clique(g, q):
    return all(g[i] >> j & 1 for i, j in combinations(q, 2))


def link(g, q):
    z = (1 << len(g)) - 1
    for v in q:
        z &= g[v]
    return z


def chordal(g):
    # Direct induced-cycle test, independent of elimination ordering.
    for q in subsets(len(g)):
        if len(q) < 4:
            continue
        z = bits(q)
        if not all((g[v] & z).bit_count() == 2 for v in q):
            continue
        reached = 1 << q[0]
        while True:
            new = reached
            for v in q:
                if reached >> v & 1:
                    new |= g[v] & z
            if new == reached:
                break
            reached = new
        if reached == z:
            return False
    return True


def rooted_order(g, root):
    alive = set(range(len(g)))
    removed = []
    while alive.difference(root):
        avail = [v for v in sorted(alive.difference(root))
                 if clique(g, [w for w in alive if g[v] >> w & 1])]
        assert avail, (g, root, alive)
        v = avail[0]
        removed.append(v)
        alive.remove(v)
    order = tuple(root) + tuple(reversed(removed))
    for i, v in enumerate(order):
        assert clique(g, [w for w in order[:i] if g[v] >> w & 1])
    return order


def inj(h, g):
    return sum(all(g[im[i]] >> im[j] & 1
                   for i, j in combinations(range(len(h)), 2)
                   if h[i] >> j & 1)
               for im in permutations(range(len(g)), len(h)))


def sample_identities(g):
    n = len(g)
    qs = [q for q in subsets(n) if clique(g, q)]
    counts = [sum(len(q) == k for q in qs) for k in range(n+1)]
    # Counting ordered extensions, including the empty prefix.
    for k in range(n):
        assert sum(link(g, q).bit_count() for q in qs if len(q) == k) == (k+1)*counts[k+1]
    # Every low-link extension set induces max degree below the threshold.
    for q in qs:
        z = link(g, q)
        for cap in range(n+1):
            bad = [v for v in range(n) if z >> v & 1 and
                   link(g, q+(v,)).bit_count() < cap]
            assert all((g[v] & bits(bad)).bit_count() < cap for v in bad)
    # Exact Bernoulli(1/3) expectations, denominator 3**n.
    numer = [0]*(n+1)
    link_numer = [0]*len(qs)
    for w in subsets(n):
        z = bits(w)
        weight = 2**(n-len(w))
        for i, q in enumerate(qs):
            if bits(q) & z == bits(q):
                numer[len(q)] += weight
            link_numer[i] += weight*(z & link(g, q)).bit_count()
    for k in range(n+1):
        assert F(numer[k], 3**n) == F(counts[k], 3**k)
    for q, v in zip(qs, link_numer):
        assert F(v, 3**n) == F(link(g, q).bit_count(), 3)


def main():
    tested = rooted = ch = 0
    hs = []
    hosts = []
    for n in range(6):
        for g in graphs(n):
            tested += 1
            sample_identities(g)
            hosts.append(g)
            if chordal(g):
                ch += 1
                hs.append(g)
                for q in subsets(n):
                    if clique(g, q):
                        rooted_order(g, q)
                        rooted += 1
    print(f'Exact clique/link identities and Bernoulli expectations: {tested} labelled graphs (0--5 vertices).')
    print(f'Rooted elimination: {ch} chordal graphs; {rooted} graph/root-clique pairs.')
    # Check upper bound via product of max link sizes for each rooted order.
    rng = Random(20261202)
    pairs = 0
    for _ in range(2500):
        h, g = rng.choice(hs), rng.choice(hosts)
        if len(h) > len(g):
            continue
        maxima = [max((link(g,q).bit_count() for q in subsets(len(g))
                       if len(q)==j and clique(g,q)), default=0)
                  for j in range(len(g)+1)]
        order = rooted_order(h, ())
        bound = 1
        for i,v in enumerate(order):
            j = sum(bool(h[v] >> w & 1) for w in order[:i])
            bound *= maxima[j]
        assert inj(h,g) <= bound
        pairs += 1
    print(f'Chordal embedding product upper bound: {pairs} seeded finite host/pattern pairs.')
    # Example from section 5.1: compare exponents using exact arithmetic.
    s=6
    deg = [(3,-2),(2,-1),(1,0),(F(1,2),0)]
    candidates=[(s-1,-(s-2))]+[(b+j,d-j) for j,(b,d) in enumerate(deg,1)]
    assert min(candidates)==(4,-3)
    k=3; z=k*(k-1)//2; u,v=9,-9
    candidates.append((F(u+z,k), F(v-z,k)))
    assert min(candidates)==(4,-4)
    print('Simultaneous budget example: (4,-3) -> (4,-4), exact rational exponent arithmetic.')
    print('All finite checks passed. They do not test or prove the imported asymptotic estimates.')

if __name__=='__main__':
    main()
