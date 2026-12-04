"""A small, exactly reproducible traffic-reweighting example."""

from fractions import Fraction as F
import json
import random

from ratio_bridge import RatioBridge, Stats, WeightTree


def main():
    rng = random.Random(20261203)
    old = WeightTree(range(1, 9)).initial
    update_stats = Stats()
    new = old.scale(2, 6, 2, update_stats)
    build_stats = Stats()
    bridge = RatioBridge(old, new, build_stats)
    spectrum = bridge.spectrum()
    assert bridge.overlap == F(5, 6)
    assert bridge.tv == F(1, 6)
    assert bridge.triangular == F(2, 35)
    assert old.to_list() == list(map(F, range(1, 9)))

    fresh_pairs = [bridge.sample_pair(rng) for _ in range(12)]
    # The chosen source and target are fixed before the source samples are drawn.
    old_assignments = [old.sample(rng) for _ in range(12)]
    moved_assignments = [bridge.recouple_certified(x, rng) for x in old_assignments]
    answer = {
        "old_weights": [str(x) for x in old.to_list()],
        "new_weights": [str(x) for x in new.to_list()],
        "overlap": str(bridge.overlap),
        "minimum_change_probability": str(bridge.tv),
        "triangular_discrimination": str(bridge.triangular),
        "runs": [
            {"interval": [r.lo, r.hi], "P_mass": str(r.p_mass),
             "Q_mass": str(r.q_mass), "P_over_Q": str(r.ratio)}
            for r in bridge.runs
        ],
        "structural_counters": {
            "new_cores_for_range_scale": update_stats.core_allocations,
            "comparison_visits": build_stats.compare_visits,
            "frontier_blocks": bridge.frontier_size,
            "retained_runs": bridge.run_count,
        },
        "fresh_maximal_pairs": fresh_pairs,
        "old_assignments": old_assignments,
        "recoupled_assignments": moved_assignments,
        "hockey_stick_at_1": str(spectrum.hockey_stick(F(1))),
        "minimum_error_at_prior_1_over_3": str(spectrum.bayes_risk(F(1, 3))),
        "half_mixture_TV": str(bridge.mixture_tv(F(1, 4), F(3, 4))),
        "mixture_pair_example": bridge.sample_mixture_pair(F(1, 4), F(3, 4), rng),
    }
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
