#!/usr/bin/env python3
"""Independent implementation of the catalog's cubic construction and probe ring.

Base vertices are integers. Host vertices are (block, base_vertex) pairs;
iter_host_edges streams the quadratic-size host without keeping it in memory.
Only the structural graph input is adapted from the cited theorem; see paper.tex.
"""
from collections import deque
from dataclasses import dataclass
from itertools import combinations
import argparse
import json


def edge(u, v):
    assert u != v
    return (u, v) if u < v else (v, u)


def add(adj, u, v):
    assert u != v and v not in adj[u]
    adj[u].add(v)
    adj[v].add(u)


def remove(adj, u, v):
    adj[u].remove(v)
    adj[v].remove(u)


def ball(adj, root, radius, skip=None):
    """All distances up to radius, optionally ignoring one undirected edge."""
    dist = {root: 0}
    q = deque([root])
    while q:
        u = q.popleft()
        if dist[u] >= radius:
            continue
        for v in adj[u]:
            if v not in dist and (skip is None or edge(u, v) != skip):
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


@dataclass
class Base:
    n: int
    g: int
    adj: list
    external: dict  # pairs of labels -> current pair of ports
    path_edges: tuple
    completion: tuple
    switches: int
    completion_switches: int

    @property
    def N(self):
        return len(self.adj)

    @property
    def edges(self):
        return tuple((u, v) for u, ns in enumerate(self.adj)
                     for v in sorted(ns) if u < v)


def path_skeleton(n):
    """Odd paths and their external port edges, before any switches."""
    assert n >= 4 and n % 2 == 0
    length = 2*n-3
    adj = [set() for _ in range(n*length)]
    path_edges = []
    ports = {}
    for i in range(n):
        offset = i*length
        for j in range(length-1):
            add(adj, offset+j, offset+j+1)
            path_edges.append((offset+j, offset+j+1))
        for slot, j in enumerate(k for k in range(n) if k != i):
            ports[i, j] = offset+2*slot
    ext = {}
    for i, j in combinations(range(n), 2):
        pq = edge(ports[i, j], ports[j, i])
        add(adj, *pq)
        ext[i, j] = pq
    return adj, ext, tuple(path_edges)


def build_base(n):
    assert n >= 32 and n % 2 == 0
    g = n.bit_length()-1-2
    adj, ext, paths = path_skeleton(n)
    switches = 0
    # The selected external edge witnesses a shortest h-cycle. The path
    # skeleton itself is acyclic, so every cycle contains an external edge.
    for h in range(3, g):
        while True:
            witness = None
            for key, (p, q) in sorted(ext.items()):
                if ball(adj, p, h-1, edge(p, q)).get(q) == h-1:
                    witness = (key, p, q)
                    break
            if witness is None:
                break
            (i, j), p, q = witness  # p belongs to path i, q to path j
            far = set(ball(adj, p, h)) | set(ball(adj, q, h))
            candidate = None
            for k in range(n):
                if k in (i, j):
                    continue
                key2 = tuple(sorted((i, k)))
                a, b = ext[key2]
                r, s = (a, b) if i < k else (b, a)
                if r not in far and s not in far:
                    candidate = key2, r, s
                    break
            assert candidate is not None
            key2, r, s = candidate
            remove(adj, p, q)
            remove(adj, r, s)
            add(adj, p, s)
            add(adj, r, q)
            # The labels (i,j) and (i,k) remain unchanged; swap their ports.
            ext[i, j] = edge(r, q)
            ext[key2] = edge(p, s)
            switches += 1
    uncovered = {u for u, ns in enumerate(adj) if len(ns) == 2}
    assert len(uncovered) == n*n
    added = set()
    comp_switches = 0
    while uncovered:
        u = min(uncovered)
        near = ball(adj, u, g-2)
        v = min((v for v in uncovered if v not in near), default=None)
        if v is not None:
            add(adj, u, v)
            added.add(edge(u, v))
        else:
            v = min(uncovered - {u})
            forbidden = set(ball(adj, u, g)) | set(ball(adj, v, g))
            old = min((e for e in added if not (set(e) & forbidden)),
                      default=None)
            assert old is not None
            x, y = old
            remove(adj, x, y)
            added.remove(old)
            add(adj, u, x)
            add(adj, v, y)
            added.update((edge(u, x), edge(v, y)))
            comp_switches += 1
        uncovered.remove(u)
        uncovered.remove(v)
    return Base(n, g, adj, ext, paths, tuple(sorted(added)),
                switches, comp_switches)


def iter_host_edges(base_edges):
    """Stream (endpoints, kind, original edge/block) for H(G). Last is probe."""
    es = tuple(sorted(edge(*e) for e in base_edges))
    m = len(es)
    assert m >= 3 and len(set(es)) == m
    for i, deleted in enumerate(es):
        for u, v in es:
            if (u, v) != deleted:
                yield ((i, u), (i, v), 'internal', (i, u, v))
    for i in range(m-1):
        yield ((i, es[i][1]), (i+1, es[i+1][0]), 'link', i)
    yield ((m-1, es[-1][1]), (0, es[0][0]), 'probe', None)


def verify_base(base):
    """Check finite structural properties (not asymptotic claims)."""
    N, g, adj = base.N, base.g, base.adj
    es = base.edges
    assert N == base.n*(2*base.n-3)
    assert len(es) == 3*N//2
    assert all(len(ns) == 3 for ns in adj)
    assert all(u in adj[v] and u != v for u, v in es)
    assert len(ball(adj, 0, N)) == N
    # A cycle of length <g iff an edge has an alternate path of length <g-1.
    for e in es:
        u, v = e
        assert v not in ball(adj, u, g-2, e)
    # Iterative DFS bridge test, via discovery and low-link values.
    disc = [-1]*N
    low = [-1]*N
    parent = [-1]*N
    disc[0] = low[0] = 0
    clock = 1
    stack = [(0, iter(adj[0]))]
    bridges = []
    while stack:
        u, it = stack[-1]
        try:
            v = next(it)
        except StopIteration:
            stack.pop()
            p = parent[u]
            if p >= 0:
                if low[u] > disc[p]:
                    bridges.append(edge(u, p))
                low[p] = min(low[p], low[u])
            continue
        if v == parent[u]:
            continue
        if disc[v] < 0:
            parent[v] = u
            disc[v] = low[v] = clock
            clock += 1
            stack.append((v, iter(adj[v])))
        else:
            low[u] = min(low[u], disc[v])
    assert clock == N and not bridges
    length = 2*base.n-3
    for (i, j), (u, v) in base.external.items():
        assert u//length == i and v//length == j
        assert (u % length) % 2 == (v % length) % 2 == 0
    orig = set(base.path_edges) | set(base.external.values())
    assert len(orig) == len(base.path_edges)+len(base.external)
    assert set(es) == orig | set(base.completion)
    assert not (orig & set(base.completion))
    return {'n': base.n, 'base_vertices': N, 'base_edges': len(es),
            'girth_lower_bound': g, 'bridges': len(bridges),
            'port_switches': base.switches,
            'completion_switches': base.completion_switches,
            'host_vertices': N*len(es), 'host_edges': len(es)**2}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('n', type=int, nargs='?', default=32)
    parser.add_argument('--base-json', help='optional file for complete base graph and projection')
    args = parser.parse_args()
    base = build_base(args.n)
    print(json.dumps(verify_base(base), indent=2))
    if args.base_json:
        data = {'n': base.n, 'g': base.g, 'edges': base.edges,
                'path_edges': base.path_edges, 'completion_edges': base.completion,
                'external_edges': [[i, j, u, v] for (i,j),(u,v) in sorted(base.external.items())]}
        with open(args.base_json, 'w', encoding='utf8') as fp:
            json.dump(data, fp, indent=2)
