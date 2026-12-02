#!/usr/bin/env python3
"""Independent exact checks for subset partition profiles.

This uses elementary O(3^n) subset products, not the assumed fast backend.
Only Python's standard library is required.
"""

import json
from pathlib import Path
from random import Random


def conv(a, b, mod=None):
    z = [0] * len(a)
    for s in range(len(a)):
        t = s
        while True:
            z[s] += a[t] * b[s ^ t]
            if t == 0:
                break
            t = (t - 1) & s
        if mod:
            z[s] %= mod
    return z


def unit_inverse(a, mod=None):
    assert a[0] == 1
    if len(a) == 1:
        return [1]
    h = len(a) // 2
    b0 = unit_inverse(a[:h], mod)
    b1 = [-x for x in conv(conv(b0, a[h:], mod), b0, mod)]
    if mod:
        b1 = [x % mod for x in b1]
    return b0 + b1


def bell(f, mod=None):
    assert f[0] == 0
    if len(f) == 1:
        return [1]
    h = len(f) // 2
    g0 = bell(f[:h], mod)
    return g0 + conv(f[h:], g0, mod)


def cumulants(g, mod=None):
    assert g[0] == 1
    if len(g) == 1:
        return [0]
    h = len(g) // 2
    return cumulants(g[:h], mod) + conv(g[h:], unit_inverse(g[:h], mod), mod)


def transpose_conv(a, w, mod=None):
    # Complement addresses; for masks on [j], complement is N-1-mask.
    return conv(a, w[::-1], mod)[::-1]


def reverse_profiles(f, w, mod=None):
    """Return all block-count coefficients of sum_S w[S] E_phi(f)[S]."""
    n = len(f).bit_length() - 1
    assert len(f) == 1 << n and len(w) == len(f) and f[0] == 0
    layer = [w[:]]
    for j in range(n, 0, -1):
        half = 1 << (j - 1)
        a = f[half : 2 * half]
        nxt = [[0] * half for _ in range(len(layer) + 1)]
        for r, wr in enumerate(layer):
            upper = transpose_conv(a, wr[half:], mod)
            for s in range(half):
                nxt[r][s] += wr[s]
                nxt[r + 1][s] += upper[s]
        if mod:
            nxt = [[x % mod for x in row] for row in nxt]
        layer = nxt
    return [row[0] for row in layer]


def direct_partition_profiles(f, mod=None):
    n = len(f).bit_length() - 1
    table = [[0] * (n + 1) for _ in f]
    table[0][0] = 1
    for s in range(1, len(f)):
        first = s & -s
        rest = s ^ first
        t = rest
        while True:
            block = t | first
            rem = s ^ block
            for k in range(n):
                table[s][k + 1] += f[block] * table[rem][k]
            if t == 0:
                break
            t = (t - 1) & rest
        if mod:
            table[s] = [x % mod for x in table[s]]
    return table


def edge_subset_cluster(n, edges, mod=None):
    ans = [0] * (n + 1)
    for mask in range(1 << len(edges)):
        parents = list(range(n))

        def root(v):
            while parents[v] != v:
                v = parents[v]
            return v

        weight = 1
        for i, (u, v, x) in enumerate(edges):
            if mask & (1 << i):
                weight *= x
                a, b = root(u), root(v)
                if a != b:
                    parents[a] = b
        components = len({root(v) for v in range(n)})
        ans[components] += weight
    return [x % mod for x in ans] if mod else ans


def vertex_subset_cluster(n, edges, mod=None):
    a = [1] * (1 << n)
    for s in range(1 << n):
        for u, v, x in edges:
            if s & (1 << u) and s & (1 << v):
                a[s] *= 1 + x
        if mod:
            a[s] %= mod
    c = cumulants(a, mod)
    w = [0] * (1 << n)
    w[-1] = 1
    return reverse_profiles(c, w, mod)


def main():
    rng = Random(29123)
    profile_cases = 0
    inversion_cases = 0
    graph_cases = 0
    special_graphs = {}
    for mod in [None, 2, 3, 101]:
        for n in range(8):
            for rep in range(4):
                f = [0] + [rng.randrange(-3, 4) for _ in range((1 << n) - 1)]
                w = [rng.randrange(-3, 4) for _ in f]
                if mod:
                    f = [x % mod for x in f]
                    w = [x % mod for x in w]
                table = direct_partition_profiles(f, mod)
                expected = [sum(w[s] * table[s][k] for s in range(1 << n)) for k in range(n + 1)]
                if mod:
                    expected = [x % mod for x in expected]
                observed = reverse_profiles(f, w, mod)
                assert observed == expected, (mod, n, rep, observed, expected)
                profile_cases += 1
                g = bell(f, mod)
                assert cumulants(g, mod) == f, (mod, n, rep)
                assert conv(g, unit_inverse(g, mod), mod) == [1] + [0] * ((1 << n) - 1)
                inversion_cases += 1
        for n in range(6):
            for rep in range(10):
                edges = [(u, v, rng.randrange(-2, 4)) for u in range(n) for v in range(u + 1, n) if rng.randrange(2)]
                actual = vertex_subset_cluster(n, edges, mod)
                expected = edge_subset_cluster(n, edges, mod)
                assert actual == expected, (mod, n, edges, actual, expected)
                graph_cases += 1
    for n in range(1, 7):
        edges = [(u, v, -1) for u in range(n) for v in range(u + 1, n)]
        coeff = vertex_subset_cluster(n, edges)
        expected = [1]
        for r in range(n):
            shifted = [0] * (len(expected) + 1)
            for k, x in enumerate(expected):
                shifted[k + 1] += x
                shifted[k] -= r * x
            expected = shifted
        assert coeff == expected, (n, coeff, expected)
        special_graphs[f"K{n}"] = coeff
    report = {
        "status": "PASS",
        "profile_cases": profile_cases,
        "bell_inverse_and_unit_inverse_cases": inversion_cases,
        "random_cluster_graph_cases": graph_cases,
        "coefficient_domains": ["integers", "F2", "F3", "F101"],
        "complete_graph_chromatic_coefficients_in_ascending_order": special_graphs,
        "scope": "Exact algebraic-reduction checks; the source fast circuit backend is not implemented or benchmarked.",
    }
    path = Path(__file__).with_name("independent_histogram_results.json")
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
