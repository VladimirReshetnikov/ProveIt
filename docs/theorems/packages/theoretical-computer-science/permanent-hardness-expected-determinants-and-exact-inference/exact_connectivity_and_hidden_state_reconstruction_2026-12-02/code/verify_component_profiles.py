#!/usr/bin/env python3
"""Exact small-instance checks for exact_component_profiles.tex.

Uses exhaustive enumeration and a small DPLL counter, not the imported
asymptotically fast model-counting machine. No third-party dependencies.
Run: python3 verify_component_profiles.py --output verification_results.json
"""
from __future__ import annotations
import argparse
import itertools
import json
import math
import time
from fractions import Fraction
from functools import lru_cache


def graphs(n):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [e for i, e in enumerate(pairs) if mask >> i & 1]


def components(n, edges, selected):
    todo = set(selected)
    out = []
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    while todo:
        root = min(todo)
        todo.remove(root)
        comp = {root}
        stack = [root]
        while stack:
            v = stack.pop()
            for u in adjacency[v] & todo:
                todo.remove(u)
                comp.add(u)
                stack.append(u)
        out.append(comp)
    return out


def brute_profile(n, edges, accept=lambda s: True):
    profile = [[0] * (n + 1) for _ in range(n + 1)]
    for mask in range(1 << n):
        s = {v for v in range(n) if mask >> v & 1}
        if accept(s):
            profile[len(s)][len(components(n, edges, s))] += 1
    return profile


def color_profile(n, edges, q):
    """States are 0 (unselected), and 1,...,q (selected with that color)."""
    out = [0] * (n + 1)
    for states in itertools.product(range(q + 1), repeat=n):
        if all(not states[u] or not states[v] or states[u] == states[v]
               for u, v in edges):
            out[sum(bool(s) for s in states)] += 1
    return out


def interpolate_integer_nodes(values):
    """Exact monomial coefficients from P(0),...,P(a), via Newton differences."""
    m = len(values)
    result = [Fraction(0)] * m
    differences = list(map(Fraction, values))
    basis = [Fraction(1)]
    factorial = 1
    for j in range(m):
        if j:
            factorial *= j
        scale = differences[0] / factorial
        for i, b in enumerate(basis):
            result[i] += scale * b
        differences = [differences[i + 1] - differences[i]
                       for i in range(len(differences) - 1)]
        next_basis = [Fraction(0)] * (len(basis) + 1)
        for i, b in enumerate(basis):
            next_basis[i] -= j * b
            next_basis[i + 1] += b
        basis = next_basis
    assert all(v.denominator == 1 for v in result)
    return [int(v) for v in result]


class CNF:
    def __init__(self):
        self.n = 0
        self.clauses = []
        self.true = self.var()
        self.add(self.true)

    def var(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        self.clauses.append(tuple(lits))

    def gate(self, a, b, operation):
        z = self.var()
        for x, y in itertools.product((0, 1), repeat=2):
            expected = int(operation(x, y))
            # Forbid each wrong triple. a,b are signed literals.
            bad = 1 - expected
            self.add(a if not x else -a,
                     b if not y else -b,
                     z if not bad else -z)
        return z

    def AND(self, a, b):
        return self.gate(a, b, lambda x, y: x & y)

    def OR(self, a, b):
        return self.gate(a, b, lambda x, y: x | y)

    def XOR(self, a, b):
        return self.gate(a, b, lambda x, y: x ^ y)

    def less_than_constant(self, bits, q):
        """bits are least-significant first; unique comparator extension."""
        equal, less = self.true, -self.true
        for j in reversed(range(len(bits))):
            c = bits[j]
            if q >> j & 1:
                less = self.OR(less, self.AND(equal, -c))
                equal = self.AND(equal, c)
            else:
                equal = self.AND(equal, -c)
        self.add(less)

    def signed_counts(self, markers):
        if not markers:
            return count_cnf(self.n, self.clauses), 0
        parity = markers[0]
        for z in markers[1:]:
            parity = self.XOR(parity, z)
        return (count_cnf(self.n, self.clauses + [(-parity,)]),
                count_cnf(self.n, self.clauses + [(parity,)]))


def count_cnf(n, clauses):
    def canonical(cs):
        clean = []
        for c in cs:
            s = set(c)
            if any(-l in s for l in s):
                continue
            clean.append(tuple(sorted(s)))
        return tuple(sorted(set(clean), key=lambda c: (len(c), c)))

    @lru_cache(maxsize=None)
    def rec(cs, remaining):
        if cs and not cs[0]:
            return 0
        if not cs:
            return 1 << len(remaining)
        units = {c[0] for c in cs if len(c) == 1}
        if units:
            if any(-l in units for l in units):
                return 0
            rest = tuple(v for v in remaining if v not in {abs(l) for l in units})
            new = []
            for c in cs:
                if any(l in units for l in c):
                    continue
                new.append(tuple(l for l in c if -l not in units))
            return rec(canonical(new), rest)
        v = abs(cs[0][0])
        return rec(canonical(cs + ((v,),)), remaining) + \
               rec(canonical(cs + ((-v,),)), remaining)

    return rec(canonical(clauses), tuple(range(1, n + 1)))


def color_cnf(n, edges, q):
    assert q >= 1
    f = CNF()
    xs = [f.var() for _ in range(n)]
    b = (q - 1).bit_length()
    colors = [[f.var() for _ in range(b)] for _ in range(n)]
    for v in range(n):
        if q != 1 << b:
            f.less_than_constant(colors[v], q)
        for c in colors[v]:
            f.add(xs[v], -c)
    for u, v in edges:
        for a, c in zip(colors[u], colors[v]):
            f.add(-xs[u], -xs[v], -a, c)
            f.add(-xs[u], -xs[v], a, -c)
    assert max(map(len, f.clauses), default=0) <= 4
    return f, xs


def pattern_negation(bits, val):
    return tuple(-bit if val >> i & 1 else bit for i, bit in enumerate(bits))


def distance_cnf(n, edges, D, root):
    f = CNF()
    xs = [f.var() for _ in range(n)]
    b = D.bit_length()
    ds = [[f.var() for _ in range(b)] for _ in range(n)]
    f.add(xs[root])
    for v in range(root):
        f.add(-xs[v])
    for v in range(n):
        for val in range(D + 1, 1 << b):
            f.add(*pattern_negation(ds[v], val))
        for d in ds[v]:
            f.add(xs[v], -d)
        if v == root:
            for d in ds[v]:
                f.add(-d)
        else:
            f.add(-xs[v], *ds[v])
    for u, v in edges:
        for i, j in itertools.product(range(D + 1), repeat=2):
            if abs(i - j) > 1:
                f.add(-xs[u], -xs[v], *pattern_negation(ds[u], i),
                      *pattern_negation(ds[v], j))
    adjacency = [set() for _ in range(n)]
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    markers = []
    for v in range(n):
        if v == root:
            continue
        z = f.var()
        markers.append(z)
        f.add(-z, xs[v])
        for u in adjacency[v]:
            for t in range(1, D + 1):
                f.add(-z, -xs[u], *pattern_negation(ds[v], t),
                      *pattern_negation(ds[u], t - 1))
    assert max(map(len, f.clauses), default=0) <= max(3, 2 * b + 2)
    return f, markers


def distances(n, edges, selected, root):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    out = {root: 0}
    wave = [root]
    while wave:
        nxt = []
        for u in wave:
            for v in adj[u] & selected:
                if v not in out:
                    out[v] = out[u] + 1
                    nxt.append(v)
        wave = nxt
    return out


def valid_distance_maps(n, edges, selected, D):
    if not selected:
        return []
    root = min(selected)
    others = sorted(selected - {root})
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    out = []
    for values in itertools.product(range(1, D + 1), repeat=len(others)):
        d = {v: 0 for v in range(n)}
        d.update(zip(others, values))
        if not all(any(u in selected and d[u] == d[v] - 1 for u in adj[v])
                   for v in others):
            continue
        if not all(abs(d[u] - d[v]) <= 1 for u, v in edges
                   if u in selected and v in selected):
            continue
        out.append(d)
    return out


def run_checks():
    report = {
        "status": "PASS",
        "model": "Exact exhaustive enumeration and small DPLL; not AF-E01",
        "profile_graphs": 0,
        "color_evaluations": 0,
        "monomial_coefficient_checks": 0,
        "actual_color_cnf_counts": 0,
        "cobipartite_graphs": 0,
        "distance_certificate_cases": 0,
        "actual_signed_distance_counts": 0,
        "actual_signed_equality_counts": 0,
    }
    for n in range(0, 6):
        for edges in graphs(n):
            profile = brute_profile(n, edges)
            a = max((c for row in profile for c, v in enumerate(row) if v), default=0)
            # Direct independence number, independently of the component bound.
            alpha = max((len(s) for mask in range(1 << n)
                         for s in [{v for v in range(n) if mask >> v & 1}]
                         if all(not (u in s and v in s) for u, v in edges)), default=0)
            assert a == alpha
            vals = [color_profile(n, edges, q) for q in range(a + 1)]
            report["color_evaluations"] += a + 1
            for q in range(a + 1):
                for k in range(n + 1):
                    expected = sum(profile[k][c] * q ** c for c in range(n + 1))
                    assert vals[q][k] == expected
            for k in range(n + 1):
                coeff = interpolate_integer_nodes([vals[q][k] for q in range(a + 1)])
                assert coeff == profile[k][:a + 1]
                report["monomial_coefficient_checks"] += a + 1
            connected = sum(profile[k][1] for k in range(1, n + 1)) if n else 0
            extraction = sum(
                Fraction((-1) ** (j + 1) * math.comb(a, j), j)
                * (sum(vals[j]) - 1) for j in range(1, a + 1))
            assert extraction == connected
            if n <= 4:
                for q in range(1, a + 1):
                    f, xs = color_cnf(n, edges, q)
                    assert count_cnf(f.n, f.clauses) == sum(vals[q])
                    report["actual_color_cnf_counts"] += 1
            report["profile_graphs"] += 1

    for l in range(1, 4):
        for r in range(1, 4):
            n = l + r
            pairs = list(itertools.product(range(l), range(l, n)))
            for mask in range(1 << len(pairs)):
                h_edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
                g_edges = h_edges + list(itertools.combinations(range(l), 2)) + \
                          list(itertools.combinations(range(l, n), 2))
                independent = sum(
                    all(not (s >> u & 1 and s >> v & 1) for u, v in h_edges)
                    for s in range(1 << n))
                profile = brute_profile(n, g_edges)
                connected = sum(row[1] for row in profile)
                assert connected == 2 ** n + 2 ** l + 2 ** r - 2 - independent
                report["cobipartite_graphs"] += 1

    for n in range(1, 5):
        for graph_index, edges in enumerate(graphs(n)):
            for D in range(1, max(2, n)):
                expected_total = 0
                for mask in range(1, 1 << n):
                    s = {v for v in range(n) if mask >> v & 1}
                    real = distances(n, edges, s, min(s))
                    valid = len(real) == len(s) and max(real.values()) <= D
                    maps = valid_distance_maps(n, edges, s, D)
                    assert len(maps) == int(valid)
                    if valid:
                        assert {v: maps[0][v] for v in s} == real
                        expected_total += 1
                    report["distance_certificate_cases"] += 1
                if n <= 3 or graph_index % 8 == 0:
                    total = 0
                    for root in range(n):
                        f, markers = distance_cnf(n, edges, D, root)
                        even, odd = f.signed_counts(markers)
                        total += even - odd
                        report["actual_signed_distance_counts"] += 2
                    assert total == expected_total

    # Every Boolean function on two inputs, including constant predicates,
    # with both positive and complemented output literals.
    for truth_table in range(16):
        for complemented in (False, True):
            for xval, yval, output in itertools.product((0, 1), repeat=3):
                f = CNF()
                x, y, o, marker = [f.var() for _ in range(4)]
                predicate = []
                for a, b in itertools.product((0, 1), repeat=2):
                    if not (truth_table >> (2 * a + b) & 1):
                        predicate.append((x if not a else -x, y if not b else -y))
                literal = -o if complemented else o
                for clause in predicate:
                    f.add(-literal, *clause)
                    f.add(-marker, *clause)
                f.add(-marker, -literal)
                f.add(x if xval else -x)
                f.add(y if yval else -y)
                f.add(o if output else -o)
                even, odd = f.signed_counts([marker])
                expected = int((output ^ complemented) ==
                               (truth_table >> (2 * xval + yval) & 1))
                assert even - odd == expected
                report["actual_signed_equality_counts"] += 2
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--output")
    args = p.parse_args()
    start = time.perf_counter()
    results = run_checks()
    results["elapsed_seconds"] = round(time.perf_counter() - start, 4)
    output = json.dumps(results, indent=2, sort_keys=True)
    print(output)
    if args.output:
        with open(args.output, "w", encoding="utf-8") as stream:
            stream.write(output + "\n")

