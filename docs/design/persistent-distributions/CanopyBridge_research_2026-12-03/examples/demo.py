"""A small exact transport comparison with two persistent scenario branches."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from canopybridge import CanopyBridge, QueryStats, TreeGeometry, UpdateStats


def main():
    geometry = TreeGeometry([-1, 0, 0, 1, 1, 2, 2], [0, 2, 3, 1, 1, 1, 1])
    index = CanopyBridge(geometry)
    base = index.build([0, 0, 0, 1, 1, 1, 1])
    update = UpdateStats()
    scenario = base.scale_subtree(1, 2, stats=update)
    query = QueryStats()
    cost = index.distance(base, scenario, stats=query)
    assert cost == Fraction(7, 6)
    print("Base local weights:", base.weights())
    print("Scenario local weights:", scenario.weights())
    print("Exact normalized W1:", cost)
    print("Normalized weighted UniFrac:", index.weighted_unifrac(base, scenario))
    print("Primitive interval actions:", update.primitive_intervals)
    print("Query structural visits:", query.total_visits)
    alternative = base.set_weight(6, 4)
    print("Distance between sibling scenarios:", index.distance(scenario, alternative))
    regrown = scenario.scale_all(0).set_weight(6, 1)
    print("Regrowth after zero scaling:", regrown.weights())
    assert base.weights() == (0, 0, 0, 1, 1, 1, 1)


if __name__ == "__main__":
    main()
