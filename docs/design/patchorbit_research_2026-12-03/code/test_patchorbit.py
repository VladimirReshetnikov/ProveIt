"""Independent correctness tests for PatchOrbit and its weighted kernel.

The reference model follows raw successor pointers until the first repeated
state. It does not use LCA, virtual trees, compressed arcs, or dynamic trees.
Kernel tests expand every weighted arc into unit-length private states.

Run from any working directory:
    python3 code/test_patchorbit.py

The JSON report counts explicit assertions in this test program. An expensive
library invariant audit is counted once per invocation; assertions inside the
implementation are not included in the assertion total.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import random
import sys
import time
import unittest

from patchorbit import PatchOrbit
from link_cut import FunctionalKernel


SUMMARY = {
    "assertions": 0,
    "assertions_by_kind": {},
    "invariant_audits": 0,
    "exhaustive_baselines": 0,
    "exhaustive_states": 0,
    "exhaustive_transitions": 0,
    "random_patch_edits": 0,
    "weighted_kernel_edits": 0,
    "random_seeds": [],
}
HUGE = (1 << 4096) + 10**500 + 987654321


def slow_orbit(successor, start):
    """Return the finite walk, tail length, and period by raw pointer chasing."""
    seen, walk = {}, []
    v = start
    while v not in seen:
        seen[v] = len(walk)
        walk.append(v)
        v = successor[v]
    mu = seen[v]
    return walk, mu, len(walk) - mu


def slow_jump(walk, mu, period, t):
    return walk[t] if t < len(walk) else walk[mu + (t - mu) % period]


def slow_hit(walk, target):
    try:
        return walk.index(target)
    except ValueError:
        return None


def expanded_arcs(out):
    """A unit-edge graph whose labels are (original arc tail, interior offset)."""
    graph = {}
    for u, (v, weight) in out.items():
        for offset in range(weight):
            graph[(u, offset)] = (u, offset + 1) if offset + 1 < weight else (v, 0)
    return graph


class CountedTests(unittest.TestCase):
    def eq(self, actual, expected, kind, context=None):
        SUMMARY["assertions"] += 1
        counts = SUMMARY["assertions_by_kind"]
        counts[kind] = counts.get(kind, 0) + 1
        self.assertEqual(actual, expected, context)

    def yes(self, condition, kind, context=None):
        SUMMARY["assertions"] += 1
        counts = SUMMARY["assertions_by_kind"]
        counts[kind] = counts.get(kind, 0) + 1
        self.assertTrue(condition, context)

    def audit(self, ds, context=None):
        SUMMARY["invariant_audits"] += 1
        self.yes(ds.check_invariants(), "invariant_return", context)

    def check_state(self, ds, model, starts=None, targets=None, steps=None, audit=True, context=None):
        n = len(model)
        starts = list(range(n)) if starts is None else list(starts)
        targets = list(range(n)) if targets is None else list(targets)
        steps = [0, 1, n, 2*n+1, HUGE] if steps is None else list(steps)
        expected_patches = {u: v for u, v in enumerate(model) if v != ds.base.successor[u]}
        self.eq(ds.patches, expected_patches, "patch_map", context)
        self.eq(ds.support, len(expected_patches), "support", context)
        for u in starts:
            self.eq(ds.successor(u), model[u], "successor", context)
            walk, mu, period = slow_orbit(model, u)
            self.eq(ds.orbit(u), (mu, period, walk[mu]), "orbit", (context, u))
            for t in steps:
                self.eq(ds.jump(u, t), slow_jump(walk, mu, period, t), "jump", (context, u, str(t)[:30]))
            for v in targets:
                self.eq(ds.first_hit(u, v), slow_hit(walk, v), "first_hit", (context, u, v))
        # Queries may restructure the backend but must preserve the logical overlay.
        self.eq(ds.patches, expected_patches, "query_preserves_patches", context)
        if audit:
            self.audit(ds, context)

    def assert_empty_overlay(self, ds):
        for name in ["patches", "refs", "active", "parent", "children", "by_tin"]:
            self.eq(len(getattr(ds, name)), 0, "empty_" + name)
        self.eq(list(ds.order.keys()), [], "empty_order")
        self.eq(ds.order.size, 0, "empty_order_size")
        for name in ["nodes", "out", "extra"]:
            self.eq(len(getattr(ds.kernel, name)), 0, "empty_kernel_" + name)
        self.audit(ds)


class PatchOrbitTests(CountedTests):
    def test_01_exhaustive_small_baselines_states_and_transitions(self):
        # Every f0, every f, every next assignment for n <= 3.
        # States share one mutable instance per baseline, exercising long histories.
        for n in range(1, 4):
            functions = list(itertools.product(range(n), repeat=n))
            for baseline in functions:
                SUMMARY["exhaustive_baselines"] += 1
                ds, model = PatchOrbit(baseline), list(baseline)
                for state_index, state in enumerate(functions):
                    SUMMARY["exhaustive_states"] += 1
                    order = list(range(n))
                    if state_index % 2:
                        order.reverse()
                    for u in order:
                        ds.set_successor(u, state[u])
                        model[u] = state[u]
                    context = ("all-small", baseline, state)
                    self.check_state(ds, model, steps=list(range(2*n+3)) + [10**80 + 7, HUGE], context=context)
                    for u, v in itertools.product(range(n), repeat=2):
                        SUMMARY["exhaustive_transitions"] += 1
                        old = model[u]
                        before_changes = ds.kernel.arc_changes
                        ds.set_successor(u, v)
                        model[u] = v
                        if old == v:
                            self.eq(ds.kernel.arc_changes, before_changes, "noop_arc_changes", (context, u, v))
                        self.check_state(ds, model, context=(context, "edit", u, v))
                        ds.set_successor(u, old)
                        model[u] = old
                        self.check_state(ds, model, starts=[u], targets=[v], steps=[0, n+1, HUGE], context=(context, "undo", u, old))
                for u in reversed(range(n)):
                    ds.restore(u)
                self.assert_empty_overlay(ds)

    def test_02_randomized_online_edits_and_restorations(self):
        sizes = [4, 8, 17, 31, 64, 127, 257, 509, 73, 191, 29, 97]
        for case, n in enumerate(sizes):
            seed = 0x0B170000 + case
            SUMMARY["random_seeds"].append(seed)
            rng = random.Random(seed)
            baseline = [rng.randrange(n) for _ in range(n)]
            ds, model = PatchOrbit(baseline), list(baseline)
            for step in range(320):
                u = rng.randrange(n)
                coin = rng.randrange(10)
                if coin < 3:
                    ds.restore(u)
                    model[u] = baseline[u]
                else:
                    # Frequent shared targets force reference counts above one.
                    v = rng.randrange(min(n, 5)) if coin < 6 else rng.randrange(n)
                    if coin == 9:
                        v = model[u]
                    ds.set_successor(u, v)
                    model[u] = v
                SUMMARY["random_patch_edits"] += 1
                starts = {u, rng.randrange(n), rng.randrange(n)}
                targets = {model[u], rng.randrange(n), rng.randrange(n)}
                self.check_state(
                    ds, model, starts, targets,
                    steps=[0, 1, rng.randrange(3*n+1), HUGE + step],
                    audit=(step % 19 == 0),
                    context=("random", seed, step, u),
                )
            sources = list(ds.patches)
            rng.shuffle(sources)
            for i, u in enumerate(sources):
                ds.restore(u)
                model[u] = baseline[u]
                if i % 17 == 0:
                    self.check_state(ds, model, starts=[u, rng.randrange(n)], targets=[u], audit=True)
            self.assert_empty_overlay(ds)
            # Temporarily activating query vertices must leave no tombstones.
            for _ in range(8):
                u, v = rng.randrange(n), rng.randrange(n)
                self.check_state(ds, model, starts=[u], targets=[v], steps=[HUGE])
                self.assert_empty_overlay(ds)

    def test_03_cross_component_target_multiplicities_and_anchors(self):
        # Ten components, each an 8-cycle plus 8 inbound tails.
        n = 160
        baseline = []
        for c in range(10):
            off = 16*c
            baseline.extend([off + ((j+1) % 8) for j in range(8)])
            baseline.extend([off + (j-8)//2 for j in range(8,16)])
        ds, model = PatchOrbit(baseline), list(baseline)
        assignments = []
        # Many different sources share target 145 in the last component.
        assignments += [(16*c + 12 + d, 145) for c in range(8) for d in [0, 1]]
        # Edit selected roots and their baseline cycle successors.
        assignments += [(16*c, 16*((c+1) % 10) + 1) for c in range(10)]
        assignments += [(16*c + 1, 16*((c+3) % 10) + 14) for c in range(10)]
        assignments += [(145, 145), (145, 0), (0, 145), (145, 0)]
        for step, (u, v) in enumerate(assignments):
            ds.set_successor(u, v)
            model[u] = v
            self.check_state(ds, model, starts=[u, v, (u+9) % n], targets=[u, v, 145, 0], context=("multiplicity", step))
        for u in reversed(list(ds.patches)):
            ds.restore(u)
            model[u] = baseline[u]
            self.check_state(ds, model, starts=[u, 145, 0], targets=[u, 145], steps=[0, 1, HUGE])
        self.assert_empty_overlay(ds)

    def test_04_high_indegree_star_live_support_shrink(self):
        n = 1024
        baseline = [0] * n
        ds, model = PatchOrbit(baseline), list(baseline)
        for round_no in range(4):
            sources = list(range(1+round_no, 80+round_no))
            for u in sources:
                ds.set_successor(u, n-1)
                model[u] = n-1
            ds.set_successor(n-1, sources[0])
            model[n-1] = sources[0]
            ds.set_successor(0, n-1)
            model[0] = n-1
            self.check_state(ds, model, starts=[0, 1, sources[0], sources[-1], n-2, n-1], targets=[0, sources[0], n-1])
            # Interleave cancellation and query-only LCA/terminal insertions.
            for i, u in enumerate(sources[::2] + sources[1::2] + [0, n-1]):
                ds.restore(u)
                model[u] = baseline[u]
                if i % 7 == 0:
                    self.check_state(ds, model, starts=[u, n-2], targets=[0, n-1], steps=[0, 2, HUGE])
            self.assert_empty_overlay(ds)

    def test_05_long_cycle_and_compressed_edge_interiors(self):
        n = 4097
        baseline = list(range(1, n)) + [0]
        ds, model = PatchOrbit(baseline), list(baseline)
        assignments = [
            (0, n-1), (1, n//2), (n//2, 17),
            (n-1, n-1), (17, n-2), (n-1, 0), (0, 1),
            (33, 2081), (2081, 33), (33, 34), (2081, 2082),
        ]
        for step, (u, v) in enumerate(assignments):
            ds.set_successor(u, v)
            model[u] = v
            self.check_state(
                ds, model,
                starts=[0, 1, 7, 17, 32, 33, 2080, 2081, n//2, n-2, n-1],
                targets=[0, 8, 17, 33, 2081, n-2, n-1],
                steps=[0, 1, 2, n//2, n-1, n, n+1, 17*n+9, HUGE],
                context=("long-cycle", step),
            )
        for u in list(ds.patches):
            ds.restore(u)
        self.assert_empty_overlay(ds)

    def test_06_deep_tree_and_query_creates_cycle_entry(self):
        # A long spine with side branches; queries can join a compressed cycle
        # strictly inside a formerly compressed baseline path.
        n = 800
        baseline = [0] + list(range(399)) + [20 + (j % 380) for j in range(400)]
        ds, model = PatchOrbit(baseline), list(baseline)
        operations = [(20, 390), (10, 700), (700, 25), (0, 799), (799, 400), (25, 25)]
        for step, (u, v) in enumerate(operations):
            ds.set_successor(u, v)
            model[u] = v
            starts = [0, 5, 10, 20, 24, 25, 100, 200, 399, 400, 511, 700, 799]
            self.check_state(ds, model, starts, [0, 20, 25, 100, 390, 700], context=("deep", step))
        for u in [25, 10, 20, 0, 700, 799]:
            ds.restore(u)
            model[u] = baseline[u]
            self.check_state(ds, model, [u, 511, 799], [u, 0], steps=[0, 1, HUGE])
        self.assert_empty_overlay(ds)

    def test_07_noop_and_rejected_input_leave_state_valid(self):
        ds = PatchOrbit([1, 2, 0, 2])
        ds.set_successor(3, 1)
        model = [1, 2, 0, 1]
        for _ in range(20):
            before = ds.kernel.arc_changes
            ds.set_successor(3, 1)
            self.eq(ds.kernel.arc_changes, before, "explicit_noop")
            self.check_state(ds, model)
        for call in [
            lambda: ds.set_successor(-1, 0),
            lambda: ds.set_successor(0, 4),
            lambda: ds.restore(4),
            lambda: ds.jump(0, -1),
            lambda: ds.jump(0, 0.5),
            lambda: ds.orbit(4),
            lambda: ds.first_hit(4, 0),
        ]:
            try:
                call()
            except ValueError:
                self.yes(True, "rejected_input")
            else:
                self.fail("expected ValueError")
            self.check_state(ds, model, steps=[0, HUGE])


class WeightedKernelTests(CountedTests):
    def check_kernel(self, kernel, out, starts, targets, context):
        self.eq(kernel.out, out, "kernel_arcs", context)
        graph = expanded_arcs(out)
        cycle_keys = set()
        for u in out:
            walk, mu, period = slow_orbit(graph, (u, 0))
            cycle_keys.add(frozenset(walk[mu:]))
        self.eq(len(kernel.extra), len(cycle_keys), "kernel_cycle_count", context)
        for u, edge in kernel.extra.items():
            self.eq(edge, out[u], "kernel_extra_arc", context)
        for u in starts:
            walk, mu, period = slow_orbit(graph, (u, 0))
            entry = walk[mu]
            self.eq(entry[1], 0, "expanded_cycle_entry", context)
            self.eq(kernel.orbit(u), (mu, period, entry[0]), "weighted_orbit", (context, u))
            for t in [0, 1, 2, len(graph)//2, len(graph), 2*len(graph)+3, HUGE + u]:
                self.eq(kernel.jump(u, t), slow_jump(walk, mu, period, t), "weighted_jump", (context, u, str(t)[:30]))
            for v in targets:
                self.eq(kernel.first_hit(u, v), slow_hit(walk, (v, 0)), "weighted_first_hit", (context, u, v))
        # Splay pointers may change, but they must never reference a removed node.
        live = set(kernel.nodes.values())
        for node in live:
            for other in [node.left, node.right, node.parent]:
                self.yes(other is None or other in live, "live_backend_pointer", context)

    def test_08_weighted_kernel_randomized_against_expansion(self):
        for case, n in enumerate([1, 2, 3, 7, 16, 31]):
            seed = 0xC1C1E000 + case
            SUMMARY["random_seeds"].append(seed)
            rng = random.Random(seed)
            kernel = FunctionalKernel()
            for u in range(n):
                kernel.add_node(u)
            out = {u: (rng.randrange(n), rng.randrange(1, 10)) for u in range(n)}
            for u, (v, w) in out.items():
                kernel.set_arc(u, v, w)
            self.check_kernel(kernel, out, range(n), range(n), ("kernel-initial", seed))
            for step in range(420):
                u = rng.randrange(n)
                v, w = rng.randrange(n), rng.randrange(1, 12)
                # Exercise temporary missing arcs as well as direct replacements.
                if step % 7 == 0:
                    kernel.set_arc(u)
                kernel.set_arc(u, v, w)
                out[u] = (v, w)
                SUMMARY["weighted_kernel_edits"] += 1
                starts = {u, rng.randrange(n), rng.randrange(n)}
                targets = {v, rng.randrange(n), rng.randrange(n)}
                self.check_kernel(kernel, out, starts, targets, ("kernel", seed, step))
            # Remove every edge and then every vertex in adversarial orders.
            order = list(range(n))
            rng.shuffle(order)
            for u in order:
                kernel.set_arc(u)
            self.eq(kernel.out, {}, "kernel_teardown_arcs")
            self.eq(kernel.extra, {}, "kernel_teardown_extras")
            rng.shuffle(order)
            for u in order:
                kernel.remove_node(u)
            self.eq(kernel.nodes, {}, "kernel_teardown_nodes")

    def test_09_weighted_cycle_boundaries_and_component_merges(self):
        kernel = FunctionalKernel()
        n = 8
        for u in range(n):
            kernel.add_node(u)
        out = {0: (1,7), 1:(2,2), 2:(0,5), 3:(1,4),
               4:(5,9), 5:(4,3), 6:(4,2), 7:(7,11)}
        for u, (v,w) in out.items():
            kernel.set_arc(u,v,w)
        changes = [(2,4,6),(7,3,8),(5,6,1),(6,7,2),
                   (0,0,17),(0,1,7),(7,7,13),(2,0,5)]
        for step,(u,v,w) in enumerate(changes):
            kernel.set_arc(u,v,w)
            out[u]=(v,w)
            graph=expanded_arcs(out)
            for start in range(n):
                walk,mu,period=slow_orbit(graph,(start,0))
                for t in range(3*len(graph)+1):
                    self.eq(kernel.jump(start,t),slow_jump(walk,mu,period,t),
                            "weighted_boundary_jump",(step,start,t))
            self.check_kernel(kernel,out,range(n),range(n),("weighted-boundary",step))


if __name__ == "__main__":
    started = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {
        "status": "passed" if result.wasSuccessful() else "failed",
        "tests_run": result.testsRun,
        "elapsed_seconds": round(time.perf_counter() - started, 6),
        "counts": SUMMARY,
        "count_semantics": (
            "Explicit test assertions attempted; each implementation invariant audit "
            "counts once. Assertions inside library code are not counted."
        ),
        "oracle": "Raw successor walk until repetition; weighted arcs explicitly expanded to unit edges.",
        "coverage": [
            "All baseline/current functional graphs and all one-edge assignments for 1 <= n <= 3",
            "Arbitrary online edits, cancellations, no-op updates, repeated shared targets",
            "Cross-component merges/splits, anchor edits, high-indegree stars, long cycles, compressed interiors",
            "Jump including >4000-bit counts; exact tail, period, entry, first-hit distance",
            "Overlay reclamation after returning to baseline and after query-only activation",
            "Independent weighted-kernel tests and complete integer cycle-boundary scans",
        ],
        "failures": [
            {"test": str(test), "traceback": tb} for test, tb in result.failures + result.errors
        ],
    }
    target = Path(__file__).resolve().parents[1] / "results" / "test_patchorbit.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print("PATCHORBIT_SUMMARY=" + json.dumps(report, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)

