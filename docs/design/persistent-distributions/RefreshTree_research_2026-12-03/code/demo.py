"""Reproducible RefreshTree API demonstration; run from any directory."""
from fractions import Fraction
from random import Random
import json

from ratio_bridge import RatioBridge, WeightTree
from refreshtree import RefreshTree, Stats


def main():
    rng = Random(20261203)
    n, size = 1024, 10000
    source = WeightTree([1] * n).initial
    old_pool = RefreshTree.from_distribution(source, size, rng)
    target = source.scale(0, n // 2, Fraction(size + 2, size - 2))
    stats = Stats()
    new_pool, changes = old_pool.refresh(target, rng, stats=stats)
    for slot, old_key, new_key in changes:
        assert old_key != new_key
        assert old_pool.get(slot) == old_key
        assert new_pool.get(slot) == new_key
    bridge = RatioBridge(source, target)
    assert bridge.tv == Fraction(1, size)
    report = {
        "keys": n,
        "sample_slots": size,
        "total_variation": str(bridge.tv),
        "unconditional_expected_changed_slots": 1,
        "realized_changes": changes,
        "old_pool_retained": True,
        "structural_counters": vars(stats),
        "note": "One seeded draw; the expected count is a theorem, not this observation."
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
