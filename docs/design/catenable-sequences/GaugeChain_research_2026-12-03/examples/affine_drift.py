"""Exact state-frame drift example from the paper, with a singular reset."""
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from gauge_chain import Context, GaugeChain


def main():
    ctx = Context(m=2, r=2, modulus=None)
    gains = (2, 0, 3, 1)
    biases = (1, -2, 4, 5)
    matrices = [((1, b), (0, f)) for f, b in zip(gains, biases)]
    original = GaugeChain.from_matrices(ctx, matrices)
    h = ctx.gauge({(0, 1): (0, 0, 1)})  # p(t) = t^2
    ctx.reset_stats()
    corrected = original.gauge(h)
    work = ctx.stats.snapshot()
    expected_biases = tuple(b + (i + 1)**2 - i**2 * f
                            for i, (f, b) in enumerate(zip(gains, biases)))
    assert expected_biases == (2, 2, 1, 12)
    assert tuple(a[0][1] for a in corrected) == expected_biases
    assert original.product == ((1, 3), (0, 0))
    assert corrected.product == ((1, 19), (0, 0))
    assert original.to_list() == [ctx.matrix(a) for a in matrices]

    # Existing transformations are frozen in the values before a splice.
    left, right = corrected.split(2)
    inserted = GaugeChain.from_matrices(ctx, [((1, 7), (0, 1))])
    spliced = left.concat(inserted).concat(right)
    assert spliced.to_list() == corrected.to_list()[:2] + [((1, 7), (0, 1))] + corrected.to_list()[2:]
    corrected.validate()
    spliced.validate()
    report = {
        "original_biases": biases,
        "corrected_biases": expected_biases,
        "original_product": original.product,
        "corrected_product": corrected.product,
        "whole_action_work": work,
        "retained_original_unchanged": True,
        "insertion_preserves_old_action_coordinates": True,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
