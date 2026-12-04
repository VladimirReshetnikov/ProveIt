"""Independent tests of weighted pointer-following, below compression.

The oracle follows the raw successor dictionary until it finds a cycle.
It shares no path decomposition, parent pointers, or cycle choices with
the link-cut implementation.  Edge weights are arbitrary positive
integers, so this also checks selection inside omitted cycle edges.
"""

from __future__ import annotations

import json
import random
import sys
import unittest

from link_cut import FunctionalKernel


SUMMARY = {
    "weighted_updates": 0,
    "weighted_jumps": 0,
    "weighted_orbits": 0,
    "weighted_first_hits": 0,
}


def raw_orbit(arcs, start):
    seen = {}
    sequence = []
    total = 0
    u = start
    while u not in seen:
        seen[u] = (len(sequence), total)
        sequence.append(u)
        u, weight = arcs[u]
        total += weight
    _, tail = seen[u]
    return sequence, tail, total - tail, u, seen


def raw_jump(arcs, start, steps):
    sequence, tail, period, _, seen = raw_orbit(arcs, start)
    if steps >= tail:
        steps = tail + (steps - tail) % period
    for u in sequence:
        arrival = seen[u][1]
        if arrival <= steps < arrival + arcs[u][1]:
            return u, steps - arrival
    raise AssertionError("raw orbit did not cover a reduced step count")


class WeightedKernelTests(unittest.TestCase):
    def test_independent_weighted_orbits(self):
        rng = random.Random(0xA0D17)
        for n in [1, 2, 3, 4, 7, 11, 19, 31, 53, 97]:
            kernel = FunctionalKernel()
            arcs = {}
            for i in range(n):
                kernel.add_node(i)
            for i in range(n):
                arcs[i] = (i, rng.randrange(1, 23))
                kernel.set_arc(i, *arcs[i])
            for operation in range(500):
                u = rng.randrange(n)
                arcs[u] = (rng.randrange(n), rng.randrange(1, 23))
                kernel.set_arc(u, *arcs[u])
                SUMMARY["weighted_updates"] += 1
                for _ in range(2):
                    start = rng.randrange(n)
                    steps = (
                        rng.getrandbits(80)
                        if operation % 7 == 0
                        else rng.randrange(2000)
                    )
                    self.assertEqual(
                        kernel.jump(start, steps), raw_jump(arcs, start, steps)
                    )
                    SUMMARY["weighted_jumps"] += 1
                    _, tail, period, entry, seen = raw_orbit(arcs, start)
                    self.assertEqual(kernel.orbit(start), (tail, period, entry))
                    SUMMARY["weighted_orbits"] += 1
                    target = rng.randrange(n)
                    expected = seen[target][1] if target in seen else None
                    self.assertEqual(kernel.first_hit(start, target), expected)
                    SUMMARY["weighted_first_hits"] += 1

    def test_isolated_node_lifecycle(self):
        kernel = FunctionalKernel()
        for i in range(6):
            kernel.add_node(i)
            kernel.set_arc(i, i, 1)
        for i in range(5):
            kernel.set_arc(i, i + 1, 3 + i)
        # Only call remove_node after rerouting all incoming edges and
        # removing its outgoing edge: isolation is a caller precondition.
        for removed in [2, 4, 0, 5, 1, 3]:
            incoming = [u for u, (v, _) in kernel.out.items() if v == removed]
            for u in incoming:
                if u != removed:
                    kernel.set_arc(u, u, 1)
            kernel.set_arc(removed)
            kernel.remove_node(removed)
            self.assertNotIn(removed, kernel.nodes)
        self.assertFalse(kernel.out)
        self.assertFalse(kernel.extra)
        for i in range(6):
            kernel.add_node(i)
            kernel.set_arc(i, i, i + 1)
            self.assertEqual(kernel.jump(i, 10 * (i + 1)), (i, 0))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    print("WEIGHTED_KERNEL_SUMMARY=" + json.dumps(SUMMARY, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)
