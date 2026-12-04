"""Independent exact and adversarial verification of SchurPatch.

Run: python3 tests/test_schurpatch.py --json results/test_results.json
or:  python3 -m unittest discover -s tests -v

The dense oracle uses no LCA, sparse-boundary, Schur, or Woodbury formulas.
Random seeds are fixed and recorded; no floating-point tolerances are used.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import itertools
import json
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from schurpatch import ElectricalVersion, NotPositiveDefinite, TreePrecision, Work
from oracle import (add_symmetric_block, determinant, gaussian_tree_precision,
                    inverse, is_positive_definite, rational_matrix,
                    set_symmetric_entries)


METRICS = {
    "dense_inverse_entries_checked": 0,
    "dense_contrasts_checked": 0,
    "dense_bilinear_contrasts_checked": 0,
    "dense_determinants_checked": 0,
    "accepted_updates_checked": 0,
    "rejected_updates_checked": 0,
    "historical_snapshots_rechecked": 0,
    "electrical_networks_checked": 0,
    "spanning_tree_enumerations": 0,
    "hypothetical_resistances_checked": 0,
}
SEEDS = {"generic_branching": 0x5C4A2026, "electrical_branching": 0xE1EC2026}


def from_dense_tree(matrix, parents, root=0):
    return TreePrecision([matrix[i][i] for i in range(len(matrix))],
                         [(i, p, matrix[i][p]) for i, p in enumerate(parents)
                          if p is not None], root=root)


def make_baseline(parents, *, root=0, signs=True):
    n = len(parents)
    # Mixed signs and |lambda|>1 deliberately break naive assumptions about
    # nonnegative covariance, diagonal dominance, and electrical interpolation.
    choices = (F(-2), F(1, 3), F(3, 2), F(-1, 2)) if signs else (F(1, 2),)
    regression = [choices[i % len(choices)] for i in range(n)]
    precision = [F(2 + i % 4, 1 + i % 2) for i in range(n)]
    dense = gaussian_tree_precision(parents, regression, precision)
    return from_dense_tree(dense, parents, root), dense


def laplacian_anchor(n, edges, root=0):
    matrix = [[F(0) for _ in range(n)] for _ in range(n)]
    matrix[root][root] = F(1)
    for (u, v), value in edges.items():
        c = F(value)
        matrix[u][u] += c
        matrix[v][v] += c
        matrix[u][v] -= c
        matrix[v][u] -= c
    return rational_matrix(matrix)


def spanning_tree_enumerator(n, edges):
    """Enumerate edge subsets and test connectivity; independent of determinants."""
    if n == 1:
        return F(1)
    positive = [(u, v, F(c)) for (u, v), c in edges.items() if c > 0]
    total = F(0)
    for selected in itertools.combinations(positive, n - 1):
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x

        weight = F(1)
        acyclic = True
        for u, v, c in selected:
            a, b = find(u), find(v)
            if a == b:
                acyclic = False
                break
            parent[a] = b
            weight *= c
        if acyclic:
            total += weight
    return total


class SchurPatchTests(unittest.TestCase):
    def check_version(self, version, dense, *, all_contrasts=True):
        n = len(dense)
        self.assertTrue(is_positive_definite(dense))
        g = inverse(dense)
        self.assertEqual(version.dense_matrix(), [list(row) for row in dense])
        self.assertEqual(version.determinant, determinant(dense))
        METRICS["dense_determinants_checked"] += 1
        expected_changes = sum(dense[i][j] != version.tree.entry(i, j)
                               for i in range(n) for j in range(i, n))
        self.assertEqual(version.k, expected_changes)
        self.assertLessEqual(version.core_size, 4 * version.k + 1)
        self.assertEqual(version.core[0], version.tree.root)
        for i, vertex in enumerate(version.core):
            for j, other in enumerate(version.core):
                self.assertEqual(version.K[i][j], g[vertex][other])
        for x in range(n):
            self.assertLessEqual(len(version.attachment(x)), 2)
            for y in range(n):
                work = Work()
                self.assertEqual(version.covariance(x, y, work), g[x][y])
                METRICS["dense_inverse_entries_checked"] += 1
                self.assertLessEqual(work.core_reads, 4)
                self.assertLessEqual(work.lca_calls, 24)
                self.assertLessEqual(work.binary_steps,
                                     4 * (version.core_size.bit_length() + 1))
                if all_contrasts:
                    work = Work()
                    self.assertEqual(version.contrast(x, y, work),
                                     g[x][x] + g[y][y] - 2 * g[x][y])
                    METRICS["dense_contrasts_checked"] += 1
                    self.assertLessEqual(work.core_reads, 16)
                    self.assertLessEqual(work.lca_calls, 40)
        probes = [(0, n - 1, n // 2, 0),
                  (n - 1, 0, 0, n // 2),
                  (0, 0, n - 1, n - 1)]
        for a, b, s, t in probes:
            work = Work()
            expected = g[a][s] - g[a][t] - g[b][s] + g[b][t]
            self.assertEqual(version.bilinear_contrast(a, b, s, t, work), expected)
            METRICS["dense_bilinear_contrasts_checked"] += 1
            self.assertLessEqual(work.core_reads, 16)
        return g

    def check_electrical(self, version, edges, *, enumerate_trees=True):
        n = version.index.tree.n
        dense = laplacian_anchor(n, edges, version.index.tree.root)
        g = self.check_version(version.index, dense)
        METRICS["electrical_networks_checked"] += 1
        for u in range(n):
            for v in range(n):
                self.assertEqual(version.resistance(u, v),
                                 g[u][u] + g[v][v] - 2*g[u][v])
                if u != v:
                    self.assertEqual(version.conductance(u, v),
                                     F(edges.get(tuple(sorted((u, v))), 0)))
        for a, b, s, t in [(0, n-1, n//2, 0), (n-1, 0, 0, n-1)]:
            transfer = g[a][s] - g[a][t] - g[b][s] + g[b][t]
            self.assertEqual(version.transfer(a, b, s, t), transfer)
            if a != b:
                self.assertEqual(version.edge_current(a, b, s, t),
                                 version.conductance(a, b) * transfer)
        if enumerate_trees:
            self.assertEqual(version.spanning_tree_weight,
                             spanning_tree_enumerator(n, edges))
            METRICS["spanning_tree_enumerations"] += 1
        return dense, g

    def test_baselines_mixed_signs_and_all_root_choices(self):
        topologies = [(None,), (None, 0),
                      (None, 0, 1, 2, 3, 4, 5, 6),
                      (None, 0, 0, 0, 0, 0, 0, 0),
                      (None, 0, 0, 1, 1, 2, 2, 3, 6)]
        for parents in topologies:
            for root in sorted({0, len(parents)//2, len(parents)-1}):
                with self.subTest(topology=parents, root=root):
                    tree, dense = make_baseline(parents, root=root)
                    self.check_version(tree.empty(), dense)

    def test_non_spd_and_malformed_baselines_are_rejected(self):
        with self.assertRaises(NotPositiveDefinite):
            TreePrecision([1, 1], [(0, 1, 1)])
        with self.assertRaises(NotPositiveDefinite):
            TreePrecision([-1], [])
        with self.assertRaises(ValueError):
            TreePrecision([1, 1], [(0, 1, 0)])
        with self.assertRaises(ValueError):
            TreePrecision([5, 5, 5], [(0, 1, 1), (0, 1, 1)])
        with self.assertRaises(ValueError):
            TreePrecision([5, 5, 5, 5], [(0, 1, 1), (1, 2, 1), (2, 0, 1)])

    def test_scalar_boundary_and_failure_atomicity(self):
        v = TreePrecision([F(3, 2)], []).empty()
        self.check_version(v, rational_matrix(((F(3, 2),),)))
        updated = v.with_entry(0, 0, F(1, 1000003))
        self.check_version(updated, rational_matrix(((F(1, 1000003),),)))
        self.assertEqual(updated.restore_entry(0, 0).k, 0)
        for value in (0, -1):
            with self.assertRaises(NotPositiveDefinite):
                v.with_entry(0, 0, value)
            METRICS["rejected_updates_checked"] += 1
        self.assertEqual(v.covariance(0, 0), F(2, 3))
        self.assertIs(v.fork(), v)
        self.assertIs(v.with_entry(0, 0, F(3, 2)), v)
        self.assertIs(v.add_block((0,), ((0,),)), v)

    def test_rank_two_positive_determinant_does_not_imply_spd(self):
        tree, dense = make_baseline((None, 0, 1, 2, 2))
        v = tree.empty()
        vertices = (1, 4)
        g = inverse(dense)
        principal = [[g[u][w] for w in vertices] for u in vertices]
        local_inverse = inverse(principal)
        bad = [[-2*x for x in row] for row in local_inverse]
        proposed = add_symmetric_block(dense, vertices, bad)
        # Two negative directions preserve the determinant sign.
        self.assertGreater(determinant(proposed), 0)
        self.assertFalse(is_positive_definite(proposed))
        with self.assertRaises(NotPositiveDefinite):
            v.add_block(vertices, bad)
        METRICS["rejected_updates_checked"] += 1
        self.check_version(v, dense)

    def test_near_singular_downdate_and_singular_rejection(self):
        tree, dense = make_baseline((None, 0, 0, 1, 1, 2))
        v = tree.empty()
        g = inverse(dense)
        u = 4
        for scale in (F(1, 2), F(1000000, 1000001)):
            delta = -scale / g[u][u]
            current = v.add_block((u,), ((delta,),))
            proposed = add_symmetric_block(dense, (u,), ((delta,),))
            self.check_version(current, proposed)
            METRICS["accepted_updates_checked"] += 1
        for scale in (F(1), F(2)):
            with self.assertRaises(NotPositiveDefinite):
                v.add_block((u,), ((-scale/g[u][u],),))
            METRICS["rejected_updates_checked"] += 1

    def test_shrink_restore_reexpand_and_history(self):
        parents = tuple(None if i == 0 else (i - 1)//2 for i in range(15))
        tree, initial = make_baseline(parents, signs=False)
        v0 = tree.empty()
        v1 = v0.with_entry(7, 7, initial[7][7] + 2)
        d1 = set_symmetric_entries(initial, [(7, 7, initial[7][7] + 2)])
        v2 = v1.with_entry(8, 8, initial[8][8] + 3)
        d2 = set_symmetric_entries(d1, [(8, 8, initial[8][8] + 3)])
        self.assertIn(3, v2.core)
        v3 = v2.restore_entry(7, 7)
        d3 = set_symmetric_entries(d2, [(7, 7, initial[7][7])])
        self.assertNotIn(3, v3.core)
        v4 = v3.restore_entry(8, 8)
        self.assertEqual(v4.k, 0)
        self.assertEqual(v4.core_size, 1)
        v5 = v4.add_block((14, 11), ((F(1, 3), F(-1, 3)),
                                    (F(-1, 3), F(1, 3))))
        d5 = add_symmetric_block(initial, (14, 11),
                                 ((F(1, 3), F(-1, 3)), (F(-1, 3), F(1, 3))))
        for version, dense in ((v0, initial), (v1, d1), (v2, d2),
                               (v3, d3), (v4, initial), (v5, d5)):
            self.check_version(version, dense)
            METRICS["historical_snapshots_rechecked"] += 1
        self.assertEqual(v5.k, 3)

    def test_atomic_singular_block_and_reversed_endpoints(self):
        tree, dense = make_baseline((None, 0, 1, 2, 3, 4), signs=False)
        v = tree.empty()
        # Rank-one PSD block is singular as a block but a valid atomic update.
        block = ((F(3, 7), F(-3, 7)), (F(-3, 7), F(3, 7)))
        update = v.add_block((5, 1), block)
        proposed = add_symmetric_block(dense, (5, 1), block)
        self.check_version(update, proposed)
        restored = update.add_block((1, 5), tuple(tuple(-x for x in row) for row in block))
        self.check_version(restored, dense)
        self.assertEqual(restored.k, 0)
        with self.assertRaises(ValueError):
            v.add_block((1, 1), ((1, 0), (0, 1)))
        with self.assertRaises(ValueError):
            v.add_block((1, 2), ((1, 2), (3, 4)))
        with self.assertRaises(ValueError):
            v.add_block((1, 2, 3), ((1, 0, 0), (0, 1, 0), (0, 0, 1)))

    def test_random_branching_against_dense_exact_oracle(self):
        rng = random.Random(SEEDS["generic_branching"])
        parents = (None, 0, 0, 1, 1, 2, 5, 5)
        tree, dense = make_baseline(parents, root=6)
        versions = [(tree.empty(), dense)]
        for step in range(90):
            old, matrix = versions[rng.randrange(len(versions))]
            u, v = rng.sample(range(len(matrix)), 2)
            mode = step % 5
            if mode == 0:
                value = matrix[u][u] + rng.choice((F(-2), F(-1, 3), F(1, 2), F(3)))
                proposed = set_symmetric_entries(matrix, ((u, u, value),))
                invoke = lambda: old.with_entry(u, u, value)
            elif mode == 1:
                value = matrix[u][v] + rng.choice((F(-1), F(-1, 7), F(1, 5), F(2)))
                proposed = set_symmetric_entries(matrix, ((u, v, value),))
                invoke = lambda: old.with_entry(u, v, value)
            elif mode == 2:
                a, b = rng.choice((F(1, 3), F(1), F(2))), rng.choice((F(-1), F(1, 2)))
                block = ((a*a, a*b), (a*b, b*b))
                proposed = add_symmetric_block(matrix, (v, u), block)
                invoke = lambda: old.add_block((v, u), block)
            elif mode == 3:
                if old.changes:
                    u, v, _ = rng.choice(old.changes)
                value = tree.entry(u, v)
                proposed = set_symmetric_entries(matrix, ((u, v, value),))
                invoke = lambda: old.restore_entry(u, v)
            else:
                diagonal = rng.choice((F(-1, 2), F(1, 2), F(2)))
                off = rng.choice((F(-2, 3), F(0), F(2, 3)))
                block = ((diagonal, off), (off, diagonal))
                proposed = add_symmetric_block(matrix, (u, v), block)
                invoke = lambda: old.add_block((u, v), block)
            if is_positive_definite(proposed):
                new = invoke()
                self.check_version(new, proposed)
                versions.append((new, proposed))
                METRICS["accepted_updates_checked"] += 1
            else:
                with self.assertRaises(NotPositiveDefinite):
                    invoke()
                METRICS["rejected_updates_checked"] += 1
            if step % 9 == 0:
                historical, reference = versions[rng.randrange(len(versions))]
                self.check_version(historical, reference)
                METRICS["historical_snapshots_rechecked"] += 1
        self.check_version(versions[0][0], versions[0][1])
        self.assertGreater(len(versions), 40)

    def test_electrical_triangle_and_baseline_edge_deletion(self):
        edges = {(0, 1): F(2), (1, 2): F(3)}
        v0 = ElectricalVersion.from_tree(3, [(u, v, c) for (u, v), c in edges.items()])
        self.check_electrical(v0, edges)
        v1 = v0.with_conductance(0, 2, F(5))
        triangle = {**edges, (0, 2): F(5)}
        self.check_electrical(v1, triangle)
        self.assertEqual(v1.spanning_tree_weight, 2*3 + 2*5 + 3*5)
        v2 = v1.with_conductance(0, 1, 0)
        removed = {**triangle, (0, 1): F(0)}
        self.check_electrical(v2, removed)
        with self.assertRaises(NotPositiveDefinite):
            v2.with_conductance(0, 2, 0)
        with self.assertRaises(NotPositiveDefinite):
            v0.with_conductance(0, 1, 0)
        with self.assertRaises(ValueError):
            v0.with_conductance(0, 2, -1)
        self.check_electrical(v0, edges)
        restored = v2.restore_edge(0, 1).restore_edge(0, 2)
        self.check_electrical(restored, edges)
        self.assertEqual(restored.index.k, 0)

    def test_electrical_hypothetical_queries_and_currents(self):
        edges = {(0, 1): F(2), (1, 2): F(1, 3), (1, 3): F(3),
                 (3, 4): F(5, 2)}
        current = ElectricalVersion.from_tree(5, [(u, v, c) for (u, v), c in edges.items()], root=3)
        current = current.with_conductance(0, 4, F(4, 3))
        edges[(0, 4)] = F(4, 3)
        self.check_electrical(current, edges)
        for u, v, c in ((0, 2, F(2)), (1, 3, F(0)), (0, 4, F(0)),
                        (2, 4, F(1, 100)), (0, 1, F(7))):
            proposed_edges = {**edges, tuple(sorted((u, v))): c}
            matrix = laplacian_anchor(5, proposed_edges, 3)
            if not is_positive_definite(matrix):
                with self.assertRaises(NotPositiveDefinite):
                    current.hypothetical_resistance(0, 4, u, v, c)
                continue
            g = inverse(matrix)
            for x in range(5):
                for y in range(5):
                    self.assertEqual(current.hypothetical_resistance(x, y, u, v, c),
                                     g[x][x] + g[y][y] - 2*g[x][y])
                    METRICS["hypothetical_resistances_checked"] += 1
        self.check_electrical(current, edges)

    def test_electrical_random_branching_and_tree_enumeration(self):
        rng = random.Random(SEEDS["electrical_branching"])
        edges = {(0, 1): F(1), (0, 2): F(3, 2), (1, 3): F(2),
                 (1, 4): F(1, 2), (2, 5): F(3)}
        initial = ElectricalVersion.from_tree(6, [(u, v, c) for (u, v), c in edges.items()])
        versions = [(initial, edges)]
        for step in range(40):
            old, old_edges = versions[rng.randrange(len(versions))]
            u, v = sorted(rng.sample(range(6), 2))
            c = rng.choice((F(0), F(1, 3), F(1), F(2), F(5, 2)))
            proposed = {**old_edges, (u, v): c}
            matrix = laplacian_anchor(6, proposed)
            if is_positive_definite(matrix):
                new = old.with_conductance(u, v, c)
                self.check_electrical(new, proposed)
                versions.append((new, proposed))
                METRICS["accepted_updates_checked"] += 1
            else:
                with self.assertRaises(NotPositiveDefinite):
                    old.with_conductance(u, v, c)
                METRICS["rejected_updates_checked"] += 1
            if step % 8 == 0:
                old, old_edges = versions[rng.randrange(len(versions))]
                self.check_electrical(old, old_edges)
                METRICS["historical_snapshots_rechecked"] += 1

    def test_electrical_single_vertex(self):
        v = ElectricalVersion.from_tree(1, [])
        self.assertEqual(v.resistance(0, 0), 0)
        self.assertEqual(v.spanning_tree_weight, 1)
        self.assertIs(v.fork(), v)
        with self.assertRaises(ValueError):
            v.with_conductance(0, 0, 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--json", type=Path, help="optional machine-readable result file")
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SchurPatchTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    summary = {"suite": "independent_exact_schurpatch", "tests_run": result.testsRun,
               "failures": len(result.failures), "errors": len(result.errors),
               "passed": result.wasSuccessful(), "seeds": SEEDS,
               "verification_counts": METRICS,
               "oracle": "Fraction dense Gauss-Jordan, dense determinants, Sylvester criterion; electrical spanning-tree subset enumeration"}
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))
    sys.exit(0 if result.wasSuccessful() else 1)
