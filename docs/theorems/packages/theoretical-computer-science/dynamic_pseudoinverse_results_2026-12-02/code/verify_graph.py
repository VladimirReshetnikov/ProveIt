#!/usr/bin/env python3
"""Exact finite checks of the changing-anchor graph specialization.

Uses only Python's standard library and rational matrix utilities from
verify_psd.py. Dense elimination is a reference oracle: this script does not
implement, benchmark, or establish the fast dynamic-inverse running time.
"""
from __future__ import annotations

import copy
import itertools
import json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

from verify_psd import (
    add, characteristic_shift_coefficients, determinant, eye, inverse,
    mul, positive_definite, regularized, sub, submatrix, three_block,
    transpose, zeros,
)


def trace(a):
    return sum((a[i][i] for i in range(len(a))), F(0))


def component_partition(n, edges):
    """Independent DFS, returning vertex lists in deterministic order."""
    adjacency = [[] for _ in range(n)]
    for i, j in edges:
        adjacency[i].append(j)
        adjacency[j].append(i)
    seen, components = set(), []
    for start in range(n):
        if start in seen:
            continue
        seen.add(start)
        stack, component = [start], []
        while stack:
            i = stack.pop()
            component.append(i)
            for j in sorted(adjacency[i], reverse=True):
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
        components.append(tuple(sorted(component)))
    return components


def spanning_forest(n, edges):
    adjacency = [[] for _ in range(n)]
    for i, j in sorted(edges):
        adjacency[i].append(j)
        adjacency[j].append(i)
    seen, forest = set(), []
    for start in range(n):
        if start in seen:
            continue
        seen.add(start)
        stack = [start]
        while stack:
            i = stack.pop()
            for j in sorted(adjacency[i], reverse=True):
                if j not in seen:
                    seen.add(j)
                    forest.append(tuple(sorted((i, j))))
                    stack.append(j)
    return tuple(sorted(forest))


class CertificateTree:
    """Fixed potential-edge buckets, each with at most n pairs.

    Each of O(n) nodes stores a forest of at most n-1 edges. Rebuilding one
    root path uses O(n log n) worst-case time; construction uses O(n^2).
    The assertions below also recompute full partitions, for testing only.
    """
    def __init__(self, n, active):
        self.n = n
        pairs = list(itertools.combinations(range(n), 2))
        buckets = [pairs[i:i + n] for i in range(0, len(pairs), n)] or [[]]
        self.leaf_count = 1
        while self.leaf_count < len(buckets):
            self.leaf_count *= 2
        buckets += [[] for _ in range(self.leaf_count - len(buckets))]
        self.buckets = [set(bucket) for bucket in buckets]
        self.leaf_of = {edge: self.leaf_count + k
                        for k, bucket in enumerate(self.buckets) for edge in bucket}
        self.active = set(active)
        self.forests = [() for _ in range(2 * self.leaf_count)]
        self.rebuild_count = 0
        for node in range(2 * self.leaf_count - 1, 0, -1):
            self.rebuild(node)
        self.verify()

    def rebuild(self, node):
        if node >= self.leaf_count:
            edges = self.buckets[node - self.leaf_count] & self.active
        else:
            edges = self.forests[2 * node] + self.forests[2 * node + 1]
        self.forests[node] = spanning_forest(self.n, edges)
        self.rebuild_count += 1

    def toggle(self, edge, present):
        if present:
            assert edge not in self.active
            self.active.add(edge)
        else:
            assert edge in self.active
            self.active.remove(edge)
        node = self.leaf_of[edge]
        old_count = self.rebuild_count
        while node:
            self.rebuild(node)
            node //= 2
        assert self.rebuild_count - old_count == self.leaf_count.bit_length()
        self.verify()

    def components(self):
        return component_partition(self.n, self.forests[1])

    def verify(self):
        full = component_partition(self.n, self.active)
        assert self.components() == full
        assert set(self.forests[1]) <= self.active
        assert len(self.forests[1]) == self.n - len(full)
        for node in range(1, 2 * self.leaf_count):
            assert len(self.forests[node]) <= self.n - 1
            if node >= self.leaf_count:
                edges = self.buckets[node - self.leaf_count] & self.active
            else:
                edges = self.forests[2 * node] + self.forests[2 * node + 1]
            assert component_partition(self.n, edges) == component_partition(self.n, self.forests[node])


def laplacian(n, weights):
    a = zeros(n)
    for (i, j), weight in weights.items():
        assert weight > 0
        a[i][i] += weight
        a[j][j] += weight
        a[i][j] -= weight
        a[j][i] -= weight
    return a


def weighted_tree_sum(component, weights):
    """Independent explicit spanning-tree enumeration, for tiny test graphs."""
    if len(component) == 1:
        return F(1)
    vertices = set(component)
    edges = [edge for edge in weights if set(edge) <= vertices]
    total = F(0)
    positions = {vertex: i for i, vertex in enumerate(component)}
    for candidate in itertools.combinations(edges, len(component) - 1):
        renamed = [(positions[i], positions[j]) for i, j in candidate]
        if len(component_partition(len(component), renamed)) == 1:
            product = F(1)
            for edge in candidate:
                product *= weights[edge]
            total += product
    return total


class GraphReference:
    def __init__(self, n, weights, name):
        self.n, self.name = n, name
        self.weights = {tuple(sorted(edge)): F(value) for edge, value in weights.items() if value}
        self.tree = CertificateTree(n, self.weights)
        self.components = self.tree.components()
        # Choosing the largest vertex tests that the identity is not tied to
        # a canonical minimum root. Subsequent operations retain old roots.
        self.anchors = {max(component) for component in self.components}
        self.a = laplacian(n, self.weights)
        self.m = regularized(self.a, self.anchors)
        self.det_m = determinant(self.m)
        g = inverse(self.m)
        self.trace_g = trace(g)
        self.copies = [[row[:] for row in self.m] for _ in range(3)]
        self.correction = self.component_correction(self.components, mul(mul(g, g), g))
        self.counts = Counter()
        self.events = Counter()
        self.verify()

    def root(self, component):
        roots = set(component) & self.anchors
        assert len(roots) == 1
        return next(iter(roots))

    def component_correction(self, components, g3):
        return sum((g3[self.root(component)][self.root(component)] / len(component)
                    for component in components), F(0))

    def entry_change(self, i, j, value):
        if not value:
            return
        # All three copies agree at this boundary, so inverse powers are
        # available from the block inverse with the stated interpretation.
        assert all(a == self.m for a in self.copies)
        g = inverse(self.m)
        g2 = mul(g, g)
        denominator = 1 + value * g[j][i]
        assert denominator != 0
        self.det_m *= denominator
        self.trace_g -= value * g2[j][i] / denominator
        self.m[i][j] += value
        assert determinant(self.m) == self.det_m
        assert trace(inverse(self.m)) == self.trace_g
        sym = [[(self.m[i][j] + self.m[j][i]) / 2
                for j in range(self.n)] for i in range(self.n)]
        assert positive_definite(sym)
        if self.m != transpose(self.m):
            self.counts['nonsymmetric_scalar_states'] += 1
        for block in range(3):
            self.copies[block][i][j] += value
            assert all(determinant(a) != 0 for a in self.copies)
            self.counts['replicated_nonsingular_updates'] += 1
        assert all(a == self.m for a in self.copies)
        self.counts['scalar_determinant_trace_checks'] += 1
        self.counts['positive_symmetric_part_checks'] += 1

    def edge_change(self, i, j, delta):
        if delta > 0:
            changes = [(i, i, delta), (j, j, delta),
                       (i, j, -delta), (j, i, -delta)]
        else:
            changes = [(j, i, -delta), (i, j, -delta),
                       (j, j, delta), (i, i, delta)]
        for row, col, value in changes:
            self.entry_change(row, col, value)

    def update(self, i, j, weight):
        i, j = sorted((i, j))
        assert i != j
        weight = F(weight)
        assert weight >= 0
        old_weight = self.weights.get((i, j), F(0))
        delta = weight - old_weight
        if delta == 0:
            self.events['no_op'] += 1
            self.verify()
            return
        old_components = self.components[:]
        old_anchors = self.anchors.copy()
        old_i = next(c for c in old_components if i in c)
        old_j = next(c for c in old_components if j in c)
        affected_old = sorted({old_i, old_j})
        g = inverse(self.m)
        self.correction -= self.component_correction(affected_old, mul(mul(g, g), g))

        if weight:
            self.weights[(i, j)] = weight
        else:
            self.weights.pop((i, j))
        if bool(old_weight) != bool(weight):
            self.tree.toggle((i, j), bool(weight))
            self.counts['certificate_support_updates'] += 1
        self.components = self.tree.components()
        new_i = next(c for c in self.components if i in c)
        new_j = next(c for c in self.components if j in c)
        affected_new = sorted({new_i, new_j})

        if old_i != old_j:
            assert weight > 0 and not old_weight
            # Keep the root of i's old component; drop the other one only
            # after the edge insertion has made its component connected.
            drop = next(iter(set(old_j) & old_anchors))
            self.edge_change(i, j, delta)
            self.entry_change(drop, drop, F(-1))
            self.anchors.remove(drop)
            assert self.anchors == old_anchors - {drop}
            self.events['merge'] += 1
        elif new_i != new_j:
            assert old_weight > 0 and not weight
            old_root = next(iter(set(old_i) & old_anchors))
            new_root = j if old_root in new_i else i
            # Repair before deleting the bridge: singular Q is never used.
            self.entry_change(new_root, new_root, F(1))
            self.anchors.add(new_root)
            self.edge_change(i, j, delta)
            assert self.anchors == old_anchors | {new_root}
            self.events['split'] += 1
        else:
            self.edge_change(i, j, delta)
            assert self.anchors == old_anchors
            self.events['rank_preserving'] += 1

        self.a = laplacian(self.n, self.weights)
        assert self.m == regularized(self.a, self.anchors)
        g = inverse(self.m)
        self.correction += self.component_correction(affected_new, mul(mul(g, g), g))
        unaffected = [c for c in old_components if c not in affected_old]
        for c in unaffected:
            assert c in self.components
            assert (set(c) & self.anchors) == (set(c) & old_anchors)
        self.counts['root_retention_checks'] += 1
        self.verify()

    def verify(self):
        n = self.n
        self.tree.verify()
        assert self.components == component_partition(n, self.weights)
        assert len(self.anchors) == len(self.components)
        assert positive_definite(self.m)
        assert self.m == regularized(self.a, self.anchors)
        g = inverse(self.m)
        g2, g3 = mul(g, g), mul(mul(g, g), g)
        assert determinant(self.m) == self.det_m
        assert trace(g) == self.trace_g
        projector = zeros(n)
        formula = zeros(n)
        for component in self.components:
            r, size = self.root(component), len(component)
            for i in component:
                assert g[i][r] == 1
                for j in component:
                    projector[i][j] = F(1, size)
                    formula[i][j] = (g[i][j] - (g2[i][r] + g2[j][r]) / size
                                     + g3[r][r] / (size * size))
        # Independent full pseudoinverse identity for this known projector.
        independent = sub(inverse(add(self.a, projector)), projector)
        assert formula == independent
        self.counts['pseudoinverse_entries_checked'] += n * n
        assert self.correction == self.component_correction(self.components, g3)
        assert self.trace_g - self.correction == trace(independent)
        self.counts['trace_correction_checks'] += 1

        # Compare det(Q) to BOTH independent tree enumeration and cofactors.
        tree_product, cofactor_product, size_product = F(1), F(1), 1
        for component in self.components:
            tau = weighted_tree_sum(component, self.weights)
            minor_indices = list(component[:-1])
            cofactor = determinant(submatrix(self.a, minor_indices, minor_indices))
            assert tau == cofactor
            tree_product *= tau
            cofactor_product *= cofactor
            size_product *= len(component)
        assert self.det_m == tree_product == cofactor_product
        # Coefficient of t^nullity in det(tI+L) is pdet(L), including L=0.
        coefficients = characteristic_shift_coefficients(self.a)
        nullity = len(self.components)
        assert all(value == 0 for value in coefficients[:nullity])
        pdet = coefficients[nullity]
        assert pdet == self.det_m * size_product
        self.counts['pdet_charpoly_tree_cofactor_checks'] += 1

        # verify_psd uses +I superdiagonal blocks: G^2 appears with minus.
        block_inverse = inverse(three_block(self.m))
        expected = zeros(3 * n)
        for block in range(3):
            for i in range(n):
                for j in range(n):
                    expected[block * n + i][block * n + j] = g[i][j]
                    if block < 2:
                        expected[block * n + i][(block + 1) * n + j] = -g2[i][j]
                    if block == 0:
                        expected[i][2 * n + j] = g3[i][j]
        assert block_inverse == expected
        self.counts['three_block_inverse_checks'] += 1
        self.counts['verified_states'] += 1


def main():
    totals, events = Counter(), Counter()
    n = 4
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        weights = {edge: F(k + 2, k + 1) for k, edge in enumerate(pairs)
                   if mask & (1 << k)}
        base = GraphReference(n, weights, f'n4-mask-{mask}')
        totals.update(base.counts)
        for k, edge in enumerate(pairs):
            targets = [F(0)] if edge in weights else [F(k + 2, k + 1)]
            if edge in weights:
                targets += [weights[edge] / 2, weights[edge] * F(3, 2)]
            for target in targets:
                branch = copy.deepcopy(base)
                branch.counts.clear()
                branch.events.clear()
                branch.update(*edge, target)
                totals.update(branch.counts)
                events.update(branch.events)
    singleton = GraphReference(1, {}, 'singleton')
    totals.update(singleton.counts)

    # A sequential history also checks that prior anchor choices survive
    # multiple merges, rank-preserving changes, splits and return to zero.
    sequence = GraphReference(5, {}, 'five-vertex-history')
    history = [(0, 1, 2), (2, 3, 3), (1, 2, F(5, 2)), (3, 4, F(7, 3)),
               (0, 4, 1), (1, 2, 0), (0, 4, 0), (0, 1, F(1, 2)),
               (2, 3, 0), (3, 4, 0), (0, 1, 0), (0, 1, 0),
               (1, 4, F(11, 7)), (0, 2, F(4, 3)), (1, 4, 0), (0, 2, 0)]
    for i, j, value in history:
        sequence.update(i, j, value)
    assert not sequence.weights and len(sequence.anchors) == 5
    totals.update(sequence.counts)
    events.update(sequence.events)
    assert events['merge'] and events['split'] and events['rank_preserving']
    report = {
        'status': 'all exact rational assertions passed',
        'method': 'standard-library Fraction arithmetic and dense reference elimination',
        'scope': 'finite correctness checks; no implementation or empirical validation of fast asymptotic backend',
        'exhaustive_four_vertex_support_graphs': 64,
        'exhaustive_four_vertex_single_edge_toggles': 384,
        'positive_weight_changes_from_four_vertex_graphs': 384,
        'additional_sequential_updates': len(history),
        'events': dict(sorted(events.items())),
        'checks': dict(sorted(totals.items())),
        'verified_features': [
            'component-changing roots retained or repaired before singularity',
            'pseudoinverse formula versus (L+P)^(-1)-P for every matrix entry',
            'pseudo-determinant from characteristic polynomial, tree enumeration and cofactors',
            'safe scalar schedules, nonsingular replicated blocks and positive symmetric parts',
            'incremental determinant and inverse trace at every scalar update',
            'constant affected-component trace correction',
            'elementary fixed-bucket forest certificates and root-path rebuilds',
            'isolated vertices, edgeless graph, merges, bridge splits and positive weight changes',
        ],
    }
    destination = Path(__file__).resolve().parents[1] / 'verification' / 'graph_checks.json'
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
