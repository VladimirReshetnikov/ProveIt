"""Run from the artifact root with: python3 src/example.py."""

from fractions import Fraction

from clampindex import Action, ClampIndex, Stats


def main() -> None:
    original = ClampIndex.from_values([-5, 4, 12, 20])
    work = Stats()
    clipped = original.transform_all(Action(lo=0, hi=10), stats=work)

    # A cap changes the values at the time of that action.  It does not become
    # a permanent constraint on later point assignments.
    corrected = clipped.set(2, 37)
    calibrated = corrected.transform_all(Action(a=Fraction(1, 2), b=1, hi=12))

    assert original.values() == [-5, 4, 12, 20]
    assert clipped.values() == [0, 4, 10, 10]
    assert corrected.values() == [0, 4, 37, 10]
    assert calibrated.values() == [1, 3, 12, 6]
    assert corrected.range_moments(1, 4) == (3, 51, 1485)
    assert corrected.range_count_le(1, 4, 10) == 2
    assert corrected.quantile(2) == 10
    assert corrected.range_quantile(1, 4, 1) == 10
    assert corrected.sum_smallest(3) == 14
    assert corrected.total == 51 and corrected.total_sq == 1485
    for snapshot in (original, clipped, corrected, calibrated):
        assert snapshot.validate()

    print("original:  ", original.values())
    print("clipped:   ", clipped.values())
    print("corrected: ", corrected.values())
    print("calibrated:", calibrated.values())
    print("corrected range [1,4), count/sum/sum_sq:", corrected.range_moments(1, 4))
    print("corrected third-smallest value:", corrected.quantile(2))
    print("corrected sum of three smallest:", corrected.sum_smallest(3))
    print("global clipping structural counts:", work.as_dict())
    print("All four retained versions validated.")


if __name__ == "__main__":
    main()
