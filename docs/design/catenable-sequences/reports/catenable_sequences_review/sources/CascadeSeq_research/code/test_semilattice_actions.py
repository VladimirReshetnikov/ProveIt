"""Exhaustive small-model checks against explicit scans, with no tree code."""
import itertools
import math
import unittest

from semilattice_actions import LatticeTag, SemilatticeActions, materialized_action


def summarize(policy, values):
    if not values:
        return None
    total = policy.identity
    for value in values:
        total = policy.meet(total, value)
    from semilattice_actions import LatticeSummary
    return LatticeSummary(len(values), total, values[0], values[-1])


class SemilatticeAlgebraTests(unittest.TestCase):
    def test_exhaustive_min_actions(self):
        policy = SemilatticeActions(min, math.inf, "minimum")
        tags = [LatticeTag(mode, cap) for mode in "IPSCK"
                for cap in (0, 1, math.inf)]
        checked = 0
        for n in range(1, 6):
            for data in itertools.product(range(3), repeat=n):
                values = list(data)
                summary = summarize(policy, values)
                for tag in tags:
                    expected = materialized_action(policy, tag, values)
                    self.assertEqual(policy.apply_summary(tag, summary),
                                     summarize(policy, expected))
                    revtag = policy.reverse_tag(tag, summary)
                    self.assertEqual(materialized_action(policy, revtag, values[::-1]),
                                     expected[::-1])
                    for cut in range(1, n):
                        left, right = values[:cut], values[cut:]
                        lt, rt = policy.restrict(tag, summarize(policy, left),
                                                 summarize(policy, right))
                        self.assertEqual(materialized_action(policy, lt, left)
                                         + materialized_action(policy, rt, right), expected)
                    for newer in tags:
                        composed = policy.compose(newer, tag, n)
                        self.assertEqual(materialized_action(policy, composed, values),
                                         materialized_action(policy, newer, expected))
                        checked += 1
        self.assertEqual(checked, 81675)

    def test_other_semilattices(self):
        policies = [
            (SemilatticeActions(max, -math.inf, "maximum"), [2, 1, 4, 0, 3]),
            (SemilatticeActions(math.gcd, 0, "gcd"), [30, 42, 21, 35, 14]),
            (SemilatticeActions(lambda a, b: a | b, 0, "bitwise-or"), [1, 4, 2, 8, 3]),
            (SemilatticeActions(lambda a, b: a & b, 255, "bitwise-and"), [15, 7, 14, 6, 3]),
        ]
        for policy, values in policies:
            summary = summarize(policy, values)
            for mode in "IPSCK":
                for cap in values + [policy.identity]:
                    tag = LatticeTag(mode, cap)
                    expected = materialized_action(policy, tag, values)
                    self.assertEqual(policy.apply_summary(tag, summary),
                                     summarize(policy, expected))
                    self.assertEqual(policy.reverse_summary(summary),
                                     summarize(policy, values[::-1]))
                    for cut in range(1, len(values)):
                        lt, rt = policy.restrict(tag, summarize(policy, values[:cut]),
                                                 summarize(policy, values[cut:]))
                        self.assertEqual(materialized_action(policy, lt, values[:cut])
                                         + materialized_action(policy, rt, values[cut:]),
                                         expected)

    def test_scan_snapshot_semantics(self):
        policy = SemilatticeActions(min, math.inf)
        values = [9, 5, 8]
        scanned = materialized_action(policy, policy.prefix(), values)
        self.assertEqual(scanned, [9, 5, 5])
        # Editing the resulting sequence changes only that position; it does
        # not rerun an earlier scan over a subsequently changed source.
        scanned[0] = 1
        self.assertEqual(scanned, [1, 5, 5])
        self.assertEqual(values, [9, 5, 8])


if __name__ == "__main__":
    unittest.main(verbosity=2)
