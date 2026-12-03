"""Exercise the arbitrary-order index and epoch wrapper against direct coefficient DP."""

from itertools import product
from random import Random

from any_order import EpochIndex, StridedCheckpoint


def direct_coefficients(roots, prime):
    """Descending in-place recurrence for multiplying one more linear factor."""
    coefficients = [1] + [0] * len(roots)
    for degree, root in enumerate(roots):
        for i in range(degree + 1, 0, -1):
            coefficients[i] = (coefficients[i - 1] - root * coefficients[i]) % prime
        coefficients[0] = -root * coefficients[0] % prime
    return coefficients


def exhaustive():
    count = windows = prefixes = 0
    # Two characteristics; multiplicities may exceed the characteristic.
    for prime, n in [(2, 4), (3, 3)]:
        vectors = list(product(range(prime), repeat=n))
        for roots in vectors:
            for stride in (1, 2, n + 2):
                index = StridedCheckpoint(roots, stride, prime)
                for changed in vectors:
                    patch = {i: y for i, y in enumerate(changed) if y != roots[i]}
                    coefficients = direct_coefficients(changed, prime)
                    for k, expected in enumerate(coefficients):
                        assert index.coefficient(k, patch) == expected
                        assert index.prefix_sum(k, patch) == sum(coefficients[:k + 1]) % prime
                        count += 1
                        prefixes += 1
                        for low in range(k + 1):
                            assert index.window(low, k, patch) == coefficients[low:k + 1]
                            windows += 1
    return count, prefixes, windows


def interleaved():
    rng = Random(921407)
    count = 0
    for prime, n, stride, epoch_size in [
        (2, 12, 5, 4),
        (5, 9, 3, 6),
        (101, 15, 7, 1),
        (1009, 17, 32, 11),
    ]:
        roots = [i % 2 for i in range(n)]
        index = EpochIndex(roots, stride, epoch_size, prime)
        for step in range(160):
            slot = 0 if step % 3 == 0 else rng.randrange(n)
            value = [rng.randrange(-prime, 2 * prime), roots[slot], 0][step % 3]
            index.replace(slot, value)
            roots[slot] = value % prime
            expected = direct_coefficients(roots, prime)
            for k in (0, n, rng.randrange(n + 1), rng.randrange(n + 1)):
                assert index.coefficient(k) == expected[k]
                assert index.prefix_sum(k) == sum(expected[:k + 1]) % prime
                low = rng.randrange(k + 1)
                assert index.window(low, k) == expected[low:k + 1]
                count += 1
    return count


def edge_cases():
    assert StridedCheckpoint([], 3, 2).coefficient(0) == 1
    assert EpochIndex([], 1, 4, 3).coefficient(0) == 1
    # Reductions occur at the boundary, so congruent integers can be no-ops.
    index = StridedCheckpoint([4, 4, 0, 3], 3, 7)
    patch = [(0, 11), (1, -4), (2, 9), (3, 4)]
    for k, value in enumerate(direct_coefficients([11, -4, 9, 4], 7)):
        assert index.coefficient(k, patch) == value
    for order, patch, exception in [
        (-1, {}, IndexError),
        (5, {}, IndexError),
        (4, {4: 0}, IndexError),
        (4, [(1, 0), (1, 1)], ValueError),
    ]:
        try:
            index.coefficient(order, patch)
        except exception:
            continue
        raise AssertionError("malformed input was accepted")
    # Force a reversion and a fresh root within the same epoch.
    live = EpochIndex([0, 0, 1], stride=2, epoch_size=3, prime=11)
    for slot, value in [(1, 7), (1, 0), (2, 8), (0, 6)]:
        live.replace(slot, value)
    assert [live.coefficient(k) for k in range(4)] == direct_coefficients([6, 0, 8], 11)


if __name__ == "__main__":
    edge_cases()
    single, prefixes, windows = exhaustive()
    print(f"Exhaustive coefficient comparisons passed: {single}")
    print(f"Exhaustive prefix sums passed: {prefixes}")
    print(f"Exhaustive contiguous windows passed: {windows}")
    print(f"Interleaved updates with coefficient, prefix, and window checks passed: {interleaved()}")
    print("Empty products, repeated factors, reversions, and validation cases passed.")
