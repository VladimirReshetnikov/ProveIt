"""Meaningful exhaustive/regression tests for the reduction, not its fast oracle."""

import json
import random
from fractions import Fraction
from math import inf
from pathlib import Path

from reference_index import BoundedWitnessIndex, coordinate_selectors, geometric_caps


def expected_labels(mask: int, d: int) -> tuple[int, ...]:
    return tuple(label + 1 for label in range(d) if mask & (1 << label))


def verify_all():
    summary = {"scope": "Correctness of selector, recovery, overflow, adaptivity and dynamic weights; no asymptotic runtime validation",
               "selector_subsets": 0, "exhaustive_pair_queries": 0,
               "adaptive_queries": 0, "dynamic_weight_steps": 0,
               "stale_queue_skips": 0, "oracle_calls": 0}
    # Every bounded subset, not just randomly selected intersections.
    for d in range(1, 7):
        for cap in range(1, d + 1):
            family = coordinate_selectors(d, cap)
            for mask in range(1 << d):
                if mask.bit_count() > cap:
                    continue
                for label in expected_labels(mask, d):
                    target = 1 << (label - 1)
                    assert any(selector & mask == target for selector in family)
                summary["selector_subsets"] += 1
            all_masks = tuple(range(1 << d))
            index = BoundedWitnessIndex(all_masks, all_masks, d, cap)
            for row, left in enumerate(all_masks):
                for col, right in enumerate(all_masks):
                    common = left & right
                    result = index.query(row, col)
                    assert result.cardinality == common.bit_count()
                    assert result.overflow == (common.bit_count() > cap)
                    if not result.overflow:
                        assert result.witnesses == expected_labels(common, d)
                    summary["exhaustive_pair_queries"] += 1
            summary["stale_queue_skips"] += index.statistics["stale_queue_skips"]
            summary["oracle_calls"] += index.oracle.calls
    assert summary["stale_queue_skips"] > 0
    assert geometric_caps(7) == (1, 2, 4, 7)
    # The next query is a deterministic function of the previous output.
    d = 8
    masks = tuple(range(1 << d))
    index = BoundedWitnessIndex(masks, masks, d, 3)
    row, col = 91, 174
    for turn in range(512):
        result = index.query(row, col)
        assert result.cardinality == (row & col).bit_count()
        if not result.overflow:
            assert result.witnesses == expected_labels(row & col, d)
        signature = sum(result.witnesses or ())
        row = (17 * row + 7 * result.cardinality + signature + turn) % (1 << d)
        col = (31 * col + 11 * signature + result.cardinality + turn) % (1 << d)
        summary["adaptive_queries"] += 1
    # Signed cancellation does not hide witnesses.
    dynamic = BoundedWitnessIndex((0b0011, 0b0101, 0b1000),
                                  (0b0011, 0b0111, 0), 4, 2)
    dynamic.update_left(0, 1, 3)
    dynamic.update_left(0, 2, -3)
    dynamic.update_right(1, 0, 2)
    dynamic.update_right(2, 0, 2)
    result, value = dynamic.sum_product(0, 0)
    assert result.witnesses == (1, 2) and value == 0
    dynamic.update_left(0, 1, 0)
    result, value = dynamic.sum_product(0, 0)
    assert result.witnesses == (1, 2) and value == -6
    dynamic.update_left(0, 2, 0)
    result, value = dynamic.sum_product(0, 0)
    assert result.cardinality == 2 and value == 0
    assert dynamic.sum_product(0, 2)[1] == 0
    assert dynamic.min_plus(0, 2)[1] == inf
    try:
        dynamic.update_left(0, 4, 1)
        raise AssertionError("Outside-envelope update was accepted")
    except ValueError:
        pass
    # Exact rational updates followed by both ring and tropical queries.
    rng = random.Random(20261201)
    dynamic = BoundedWitnessIndex((0b1111, 0b0111, 0b1100),
                                  (0b0011, 0b1100, 0b1001, 0), 4, 2)
    for step in range(1000):
        if rng.randrange(2):
            row = rng.randrange(len(dynamic.left_masks))
            label = rng.choice(expected_labels(dynamic.left_masks[row], 4))
            dynamic.update_left(row, label, Fraction(rng.randint(-9, 9), rng.randint(1, 5)))
        else:
            col = rng.randrange(3)
            label = rng.choice(expected_labels(dynamic.right_masks[col], 4))
            dynamic.update_right(label, col, Fraction(rng.randint(-9, 9), rng.randint(1, 5)))
        row = rng.randrange(len(dynamic.left_masks))
        col = rng.randrange(len(dynamic.right_masks))
        labels = expected_labels(dynamic.left_masks[row] & dynamic.right_masks[col], 4)
        ring_expected = sum(dynamic.left_weights[row][label - 1]
                            * dynamic.right_weights[label - 1][col] for label in labels)
        tropical_expected = min((dynamic.left_weights[row][label - 1]
                                 + dynamic.right_weights[label - 1][col] for label in labels),
                                default=inf)
        result, ring_value = dynamic.sum_product(row, col)
        _, tropical_value = dynamic.min_plus(row, col)
        assert result.witnesses == labels
        assert ring_value == ring_expected and tropical_value == tropical_expected
        summary["dynamic_weight_steps"] += 1
    # Zero in the tropical semiring is +infinity, not the number 0.
    dynamic.update_left(0, 1, inf)
    dynamic.update_left(0, 2, inf)
    assert dynamic.min_plus(0, 0)[1] == inf
    # Sparse actual weights do not circumvent a dense-envelope overflow.
    dense = BoundedWitnessIndex((15,), (15,), 4, 2)
    for label in range(1, 5):
        dense.update_left(0, label, 0)
    result, value = dense.sum_product(0, 0)
    assert result.overflow and result.cardinality == 4 and value is None
    # Ordered multiplication also works in a noncommutative matrix semiring.
    def matrix_add(x, y):
        return tuple(xi + yi for xi, yi in zip(x, y))

    def matrix_multiply(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return (a * e + b * g, a * f + b * h,
                c * e + d * g, c * f + d * h)

    matrix_index = BoundedWitnessIndex((1,), (1,), 1, 1)
    matrix_index.update_left(0, 1, (0, 1, 0, 0))
    matrix_index.update_right(1, 0, (0, 0, 1, 0))
    _, value = matrix_index.aggregate(0, 0, matrix_add, matrix_multiply, (0, 0, 0, 0))
    assert value == (1, 0, 0, 0)
    assert value != matrix_multiply((0, 0, 1, 0), (0, 1, 0, 0))
    summary["noncommutative_semiring_check"] = "PASS"
    summary["status"] = "PASS"
    return summary


if __name__ == "__main__":
    result = verify_all()
    destination = Path(__file__).resolve().parents[1] / "outputs" / "verification.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
