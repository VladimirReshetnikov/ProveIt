#!/usr/bin/env python3
"""Exact finite checks for the series-parallel contraction parity law.

These checks verify graph schedules, contraction identities and rational
optimization. They do not verify the imported matrix multiplication theorem
or an asymptotic lower bound. The actual contraction uses ordinary arithmetic.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from math import prod
from pathlib import Path
import random
import networkx as nx
import numpy as np


def omega(a, b, c):
    """The accepted formula, evaluated exactly at nonnegative integer inputs."""
    x, y, z = sorted((a, b, c), reverse=True)
    if z == 0:
        return Fraction(x+y)
    q = max(0, (x+y)*z-x*y)
    return Fraction(x+y) + Fraction(q*q, 4*x*y*z)


def k4_minor(g):
    """Independent connected-branch-set enumeration, n <= 7.

    A K4 minor exists iff four disjoint connected nonempty vertex subsets
    have an edge between every pair. Ordered minimum vertices avoid repeats.
    """
    nodes = list(g)
    n = len(nodes)
    bit = {v: 1 << i for i, v in enumerate(nodes)}
    adj = [sum(bit[w] for w in g[v]) for v in nodes]
    connected = []
    boundary = {}
    for mask in range(1, 1 << n):
        reached = mask & -mask
        front = reached
        while front:
            i = (front & -front).bit_length()-1
            front &= front-1
            new = adj[i] & mask & ~reached
            reached |= new
            front |= new
        if reached == mask:
            connected.append(mask)
            boundary[mask] = 0
            for i in range(n):
                if mask >> i & 1:
                    boundary[mask] |= adj[i]
    connected.sort(key=lambda m: (m & -m, m))

    def go(chosen, used, lower):
        if len(chosen) == 4:
            return chosen
        for m in connected:
            first = m & -m
            if first <= lower or m & used:
                continue
            if all(boundary[m] & old for old in chosen):
                found = go(chosen+[m], used | m, first)
                if found:
                    return found
        return None

    return go([], 0, 0)


def contraction(g, dims, tensors=None):
    """Heavy-bundle contraction, keeping original edge names as tensor axes.

    Input: connected simple NetworkX graph with integer vertex labels;
    dims[(min(u,v),max(u,v))] is an integer at least two. An optional
    object array at v lists its axes in sorted-neighbor order. Returns
    (profiles, exact scalar), or None if the graph has a K4 minor.
    """
    edge_names = {tuple(sorted(e)): i for i, e in enumerate(sorted(g.edges))}
    dimensions = {edge_names[e]: dims[e] for e in edge_names}
    labels = {v: [edge_names[tuple(sorted((v,w)))] for w in sorted(g[v])]
              for v in g}
    links = defaultdict(dict)
    for (u,v), i in edge_names.items():
        links[u][v] = [i]
        links[v][u] = [i]
    arrays = None
    if tensors is not None:
        arrays = {v: tensors[v].copy() for v in g}
    live = set(g)
    start = {v: prod(dimensions[i] for i in labels[v]) for v in g}
    maximum = max(start.values(), default=1)
    total = sum(start.values())
    profiles = []
    while len(live) > 1:
        options = sorted(v for v in live if len(links[v]) <= 2)
        if not options:
            return None
        u = options[0]
        if not links[u]:
            raise ValueError('connected graph expected')
        v = max(links[u], key=lambda w: (prod(dimensions[i] for i in links[u][w]), -w))
        shared = links[u][v]
        b = prod(dimensions[i] for i in shared)
        p = prod(dimensions[i] for i in labels[u])
        q = prod(dimensions[i] for i in labels[v])
        new_labels = [i for i in labels[u] if i not in shared]
        new_labels += [i for i in labels[v] if i not in shared]
        r = prod(dimensions[i] for i in new_labels)
        assert b*b >= p
        assert r == p*q//(b*b) and r <= q <= maximum
        a, c = p//b, q//b
        assert max(a*b, b*c, a*c) <= maximum
        profiles.append({'u':u, 'v':v, 'a':a, 'b':b, 'c':c,
                         'input_p':p, 'input_q':q, 'output':r})
        if arrays is not None:
            axes_u = [labels[u].index(i) for i in shared]
            axes_v = [labels[v].index(i) for i in shared]
            arrays[v] = np.tensordot(arrays[u], arrays[v], axes=(axes_u, axes_v))
            del arrays[u]
        del links[v][u]
        for w, ids in list(links[u].items()):
            if w == v:
                continue
            del links[w][u]
            combined = links[v].get(w, []) + ids
            links[v][w] = combined
            links[w][v] = combined
        del links[u]
        del labels[u]
        labels[v] = new_labels
        live.remove(u)
        current = sum(prod(dimensions[i] for i in labels[w]) for w in live)
        assert current <= total
        total = current
    result = None if arrays is None else int(next(iter(arrays.values())).item())
    return profiles, result


def brute(g, dims, tensors):
    edges = sorted(tuple(sorted(e)) for e in g.edges)
    inc = {v: [edges.index(tuple(sorted((v,w)))) for w in sorted(g[v])] for v in g}
    out = 0
    for assignment in product(*(range(dims[e]) for e in edges)):
        term = 1
        for v in g:
            term *= int(tensors[v][tuple(assignment[i] for i in inc[v])])
        out += term
    return out


def random_arrays(g, dims, rng):
    out = {}
    for v in g:
        shape = tuple(dims[tuple(sorted((v,w)))] for w in sorted(g[v]))
        values = [rng.randint(-2,2) for _ in range(prod(shape))]
        out[v] = np.array(values, dtype=object).reshape(shape)
    return out


def witness(delta):
    k, ell = delta//2, (delta+1)//2
    g = nx.Graph()
    g.add_nodes_from((0,1,2))
    next_v = 3
    for u,v,count in ((0,1,ell),(1,2,k),(2,0,k)):
        for _ in range(count):
            g.add_edges_from(((u,next_v),(next_v,v)))
            next_v += 1
    return g


def main():
    rng = random.Random(20261202)
    optimum = []
    for delta in range(1, 101):
        k, ell = delta//2, (delta+1)//2
        expected = Fraction(delta) + Fraction(k*k, 4*ell)
        # Symmetry reduces every feasible triple to one sorted triple.
        profiles = [(x,y,z) for x in range(delta+1)
                    for y in range(min(x,delta-x)+1) for z in range(y+1)]
        actual = max(omega(*p) for p in profiles)
        assert actual == expected
        optimum.append({'delta':delta, 'W':str(actual),
                        'maximizer':[ell,k,k] if k else [1,0,0]})

    checked = []
    for atlas_index, g in enumerate(nx.graph_atlas_g()):
        if len(g) < 2 or not nx.is_connected(g):
            continue
        minor = k4_minor(g)
        dims = {tuple(sorted(e)):2 for e in g.edges}
        schedule = contraction(g,dims)
        # Successful elimination also supplies a treewidth-two witness;
        # compare with an independently enumerated K4 minor certificate.
        assert (schedule is not None) == (minor is None)
        if minor is not None:
            continue
        arrays = random_arrays(g,dims,rng)
        profiles, actual = contraction(g,dims,arrays)
        expected = brute(g,dims,arrays)
        assert actual == expected
        delta = max(dict(g.degree()).values())
        for p in profiles:
            # All dimensions are powers of 2; obtain integral wire counts.
            a,b,c = (p[z].bit_length()-1 for z in ('a','b','c'))
            assert max(a+b,b+c,a+c) <= delta
            assert omega(a,b,c) <= Fraction(delta)+Fraction((delta//2)**2,4*((delta+1)//2))
        checked.append({'atlas_index':atlas_index,'vertices':len(g),
                        'edges':len(g.edges),'delta':delta,
                        'value':actual,'merges':len(profiles)})

    weighted = []
    for delta in range(2,9):
        g = witness(delta)
        dims = {tuple(sorted(e)):rng.randint(2,7) for e in g.edges}
        prof,_ = contraction(g,dims)
        weighted.append({'delta':delta,'vertices':len(g), 'merges':len(prof),
                         'max_local_volume':max(prod(dims[tuple(sorted((v,w)))] for w in g[v]) for v in g)})
    # Numeric unequal-dimension examples at manageable brute-force size.
    numerical_weighted = []
    examples = [nx.cycle_graph(3), nx.complete_bipartite_graph(2,3),
                nx.ladder_graph(3), nx.star_graph(5)]
    for g in examples:
        dims = {tuple(sorted(e)):rng.randint(2,3) for e in g.edges}
        arrays = random_arrays(g,dims,rng)
        _,value = contraction(g,dims,arrays)
        assert value == brute(g,dims,arrays)
        numerical_weighted.append({'vertices':len(g),'edges':len(g.edges),'value':value})

    report = {'scope':'Finite identities and schedules only; imported exponents not verified.',
              'optimization':optimum, 'atlas_checks':checked,
              'weighted_schedules':weighted,'weighted_numeric':numerical_weighted}
    destination = Path(__file__).resolve().parent.parent / 'checks' / 'tensor_verification.json'
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print('Exact integer-profile optimization checked for Delta=1,...,100.')
    print(f'Compared independent K4-minor branch-set certificates on all connected atlas graphs with 2..7 vertices.')
    print(f'Exact contraction and degree invariants checked for {len(checked)} K4-minor-free atlas graphs.')
    print(f'Of these, {sum(x["delta"] >= 4 for x in checked)} have maximum degree at least four.')
    print(f'Unequal bond dimensions: {len(weighted)} sharp-family schedules and {len(numerical_weighted)} exact numeric examples passed.')
    print('All checks passed. No imported asymptotic algorithm is implemented or verified.')


if __name__ == '__main__':
    main()
