#!/usr/bin/env python3
"""Independent exact checks of the virtual-tree identity and branching semantics.

This is a deliberately simple verifier, not the worst-case top-tree backend.
It explicitly rebuilds virtual trees and uses ordinary exact tree elimination.
Small instances are also compared with exhaustive assignment enumeration.
"""
from __future__ import annotations

import itertools
import json
import random
from dataclasses import dataclass
from pathlib import Path


def mm(a, b, p):
    d = len(a)
    return tuple(tuple(sum(a[i][t] * b[t][j] for t in range(d)) % p
                       for j in range(d)) for i in range(d))


def identity(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


@dataclass(frozen=True)
class Scenario:
    # Sorted immutable tuples intentionally copy in this reference model.
    unary: tuple = ()
    edges: tuple = ()

    @property
    def support(self):
        return len(self.unary) + len(self.edges)

    def set_unary(self, base, v, value):
        records = dict(self.unary)
        value = tuple(value)
        if value == base.h[v]:
            records.pop(v, None)
        else:
            records[v] = value
        return Scenario(tuple(sorted(records.items())), self.edges)

    def set_edge(self, base, v, value):
        if v == 0:
            raise ValueError('the root has no incoming model edge')
        records = dict(self.edges)
        value = tuple(map(tuple, value))
        if value == base.K[v]:
            records.pop(v, None)
        else:
            records[v] = value
        return Scenario(self.unary, tuple(sorted(records.items())))


class Base:
    def __init__(self, parents, unary, kernels, p):
        self.parents = tuple(parents)
        self.n = len(parents)
        self.h = tuple(map(tuple, unary))
        self.K = tuple(tuple(map(tuple, a)) for a in kernels)
        self.p = p
        self.d = len(unary[0])
        self.children = [[] for _ in parents]
        self.depth = [0] * self.n
        for v in range(1, self.n):
            u = parents[v]
            assert 0 <= u < v
            self.children[u].append(v)
            self.depth[v] = self.depth[u] + 1
        assert all(len(c) <= 2 for c in self.children)
        self.message = [None] * self.n
        self.down = [None] * self.n
        for v in reversed(range(self.n)):
            z = list(self.h[v])
            for c in self.children[v]:
                z = [x * y % p for x, y in zip(z, self.message[c])]
            self.down[v] = tuple(z)
            if v:
                self.message[v] = tuple(sum(self.K[v][i][j] * z[j]
                                            for j in range(self.d)) % p
                                        for i in range(self.d))
        self.B = [identity(self.d)] * self.n
        for c in range(1, self.n):
            v = self.parents[c]
            w = list(self.h[v])
            for sibling in self.children[v]:
                if sibling != c:
                    w = [x * y % p for x, y in zip(w, self.message[sibling])]
            self.B[c] = tuple(tuple(w[i] * self.K[c][i][j] % p
                                    for j in range(self.d))
                              for i in range(self.d))

    def ancestor(self, u, v):
        while self.depth[v] > self.depth[u]:
            v = self.parents[v]
        return u == v

    def lca(self, u, v):
        while self.depth[u] > self.depth[v]:
            u = self.parents[u]
        while self.depth[v] > self.depth[u]:
            v = self.parents[v]
        while u != v:
            u, v = self.parents[u], self.parents[v]
        return u

    def path(self, u, v):
        result = []
        while v != u:
            result.append(v)
            v = self.parents[v]
            if v < 0:
                raise ValueError('not an ancestor pair')
        return list(reversed(result))

    def virtual(self, scenario, query=()):
        hu, ke = dict(scenario.unary), dict(scenario.edges)
        marked = {0, *hu, *query}
        for v in ke:
            marked.update((v, self.parents[v]))
        kept = set(marked)
        for u, v in itertools.combinations(marked, 2):
            kept.add(self.lca(u, v))
        order = sorted(kept, key=lambda v: (self.depth[v], v))
        parent = {v: max((u for u in kept if u != v and self.ancestor(u, v)),
                         key=lambda u: self.depth[u]) for v in kept if v}
        children = {v: [] for v in kept}
        for v, u in parent.items():
            children[u].append(v)
        H, D = {}, {}
        for u in order:
            occupied = {self.path(u, v)[0] for v in children[u]}
            h = list(hu.get(u, self.h[u]))
            for c in self.children[u]:
                if c not in occupied:
                    h = [x * y % self.p for x, y in zip(h, self.message[c])]
            H[u] = tuple(h)
            for v in children[u]:
                leg = self.path(u, v)
                c = leg[0]
                a = ke.get(c, self.K[c])
                assert all(x not in hu for x in leg[:-1])
                for x in leg[1:]:
                    assert x not in ke
                    a = mm(a, self.B[x], self.p)
                D[v] = a
        assert len(kept) <= 4 * scenario.support + 2 * len(set(query)) + 1
        return order, parent, children, H, D

    def eliminate(self, scenario, query=(), virtual=False):
        # Return every entry of an unnormalized one-/two-site marginal.
        query = tuple(dict.fromkeys(query))
        if virtual:
            order, parent, children, H, D = self.virtual(scenario, query)
        else:
            order = list(range(self.n))
            parent = {v: self.parents[v] for v in range(1, self.n)}
            children = {v: self.children[v] for v in order}
            hu, ke = dict(scenario.unary), dict(scenario.edges)
            H = {v: hu.get(v, self.h[v]) for v in order}
            D = {v: ke.get(v, self.K[v]) for v in order if v}
        answers = {}
        for assignment in itertools.product(range(self.d), repeat=len(query)):
            pins = dict(zip(query, assignment))
            messages = {}
            for v in reversed(order):
                z = [H[v][a] if v not in pins or a == pins[v] else 0
                     for a in range(self.d)]
                for c in children[v]:
                    z = [x * y % self.p for x, y in zip(z, messages[c])]
                if v:
                    messages[v] = tuple(sum(D[v][a][b] * z[b]
                                            for b in range(self.d)) % self.p
                                        for a in range(self.d))
                else:
                    answers[assignment] = sum(z) % self.p
        return answers

    def exhaustive(self, scenario, query=()):
        query = tuple(dict.fromkeys(query))
        answers = {a: 0 for a in itertools.product(range(self.d), repeat=len(query))}
        hu, ke = dict(scenario.unary), dict(scenario.edges)
        for states in itertools.product(range(self.d), repeat=self.n):
            weight = 1
            for v in range(self.n):
                weight = weight * hu.get(v, self.h[v])[states[v]] % self.p
                if v:
                    weight = weight * ke.get(v, self.K[v])[states[self.parents[v]]][states[v]] % self.p
            address = tuple(states[v] for v in query)
            answers[address] = (answers[address] + weight) % self.p
        return answers


def run():
    rng = random.Random(20261203)
    small_states = large_states = table_checks = reversions = 0
    maximal_virtual = 0
    zero_partitions = 0
    for case in range(24):
        n = rng.randrange(2, 9)
        d = 2 + int(case % 6 == 0)
        p = 5
        parents = [-1]
        degree = [0] * n
        for v in range(1, n):
            u = rng.choice([u for u in range(v) if degree[u] < 2])
            degree[u] += 1
            parents.append(u)
        h = [tuple(rng.randrange(p) for _ in range(d)) for _ in range(n)]
        kernels = [tuple(tuple(rng.randrange(p) for _ in range(d)) for _ in range(d))
                   for _ in range(n)]
        # Force rank-one, zero, and identity edges in separate cases.
        if case % 3 == 0:
            kernels[1] = tuple([tuple(range(d))] * d)
        if case % 3 == 1:
            kernels[1] = tuple([tuple([0] * d)] * d)
        if case % 3 == 2:
            kernels[1] = identity(d)
        base = Base(parents, h, kernels, p)
        versions = [Scenario()]
        expected_old = [base.exhaustive(versions[0])]
        for step in range(35):
            old = rng.choice(versions)
            v = rng.randrange(n)
            if v == 0 or rng.randrange(2) == 0:
                value = base.h[v] if step % 4 == 0 else tuple(rng.randrange(p) for _ in range(d))
                current = old.set_unary(base, v, value)
            else:
                value = base.K[v] if step % 4 == 0 else tuple(tuple(rng.randrange(p) for _ in range(d)) for _ in range(d))
                current = old.set_edge(base, v, value)
            query = (rng.randrange(n), rng.randrange(n))
            for q in [(), query[:1], query]:
                exact = base.exhaustive(current, q)
                assert base.eliminate(current, q, True) == exact
                assert base.eliminate(current, q, False) == exact
                table_checks += 1
            maximal_virtual = max(maximal_virtual, len(base.virtual(current, query)[0]))
            z = base.exhaustive(current)
            zero_partitions += int(z[()] == 0)
            versions.append(current)
            expected_old.append(z)
            small_states += 1
        for old, expected in zip(versions, expected_old):
            assert base.eliminate(old, (), True) == expected
        # Explicit full restoration returns support zero, even after many edits.
        current = versions[-1]
        for v, _ in current.unary:
            current = current.set_unary(base, v, base.h[v])
            reversions += 1
        for v, _ in current.edges:
            current = current.set_edge(base, v, base.K[v])
            reversions += 1
        assert current.support == 0
        assert base.eliminate(current, (), True) == base.exhaustive(Scenario())

    # Larger binary trees, independent full-tree elimination comparison.
    for n in [63, 127, 511]:
        d, p = 3, 101
        parents = [-1] + [(v - 1) // 2 for v in range(1, n)]
        h = [tuple(rng.randrange(p) for _ in range(d)) for _ in range(n)]
        kernels = [tuple(tuple(rng.randrange(p) for _ in range(d)) for _ in range(d)) for _ in range(n)]
        base = Base(parents, h, kernels, p)
        versions = [Scenario()]
        for step in range(100):
            old = rng.choice(versions)
            v = rng.randrange(n)
            if step % 2 or v == 0:
                value = base.h[v] if step % 7 == 0 else tuple(rng.randrange(p) for _ in range(d))
                current = old.set_unary(base, v, value)
            else:
                value = base.K[v] if step % 7 == 0 else tuple(tuple(rng.randrange(p) for _ in range(d)) for _ in range(d))
                current = old.set_edge(base, v, value)
            query = (rng.randrange(n), rng.randrange(n))
            for q in [(), query[:1], query]:
                assert base.eliminate(current, q, True) == base.eliminate(current, q, False)
                table_checks += 1
            versions.append(current)
            large_states += 1

    result = {
        'seed': 20261203,
        'small_branch_states_checked_by_enumeration': small_states,
        'large_branch_states_checked_by_full_tree_elimination': large_states,
        'partition_and_marginal_table_checks': table_checks,
        'zero_partition_states': zero_partitions,
        'explicit_factor_restorations': reversions,
        'maximum_small_virtual_vertices': maximal_virtual,
        'status': 'passed',
        'scope': 'Exact virtual-tree semantics; this verifier rebuilds explicitly and does not implement worst-case top trees.'
    }
    output = Path(__file__).resolve().parents[1] / 'results' / 'tree_identity.json'
    output.parent.mkdir(exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    run()
