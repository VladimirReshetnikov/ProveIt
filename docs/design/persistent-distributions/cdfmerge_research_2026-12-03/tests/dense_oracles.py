"""Independent exact, dense CDFMerge oracles and adversarial fixtures.

No implementation code is imported.  Every scalar is an int or Fraction;
floating-point inputs are rejected.  Every input distribution has positive
total mass and is normalized independently, including inputs assigned zero
importance.  Input importance weights and order-statistic/rank weights are
different concepts and cannot be supplied together.

`cdf_merge` returns normalized atom masses, not cumulative masses.
`rank_weights` weight the ASCENDING pointwise order statistics of the input
CDFs and are normalized to sum to one.  For quantiles, positive-importance
inputs alone define the support; q=0/1 returns its minimum/maximum.  Ties at
interior probabilities choose the lower quantile.  This matches weighted
median selection at q=1/2.

The gap convention is length n: gaps[i] follows atom i, with a final zero
on the line.  Internal zero gaps are permitted by integral oracles.  A
separate greedy monotone-coupling oracle works directly with coordinates,
providing a transport computation independent of the prefix-sum formula.

These are deliberately dense reference algorithms, not implementations of
the proposed asymptotic bounds.  Finite simplex enumeration is validation
evidence, not a replacement for the mathematical optimality proof.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Iterator, Sequence


Exact = int | Fraction
ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)


def exact(value: Exact) -> Fraction:
    if not isinstance(value, (int, Fraction)):
        raise TypeError("Use int or Fraction; floating-point inputs are not exact")
    return Fraction(value)


def _vector(values: Iterable[Exact], *, nonnegative: bool = True) -> tuple[Fraction, ...]:
    result = tuple(exact(x) for x in values)
    if nonnegative and any(x < 0 for x in result):
        raise ValueError("Values must be nonnegative")
    return result


def normalized_weights(weights: Iterable[Exact]) -> tuple[Fraction, ...]:
    values = _vector(weights)
    total = sum(values, ZERO)
    if not values or total <= 0:
        raise ValueError("A distribution needs nonempty, positive total mass")
    return tuple(value / total for value in values)


def cdf(weights: Iterable[Exact]) -> tuple[Fraction, ...]:
    result: list[Fraction] = []
    running = ZERO
    for value in normalized_weights(weights):
        running += value
        result.append(running)
    assert result[-1] == 1
    return tuple(result)


def _distributions(
    weight_vectors: Iterable[Iterable[Exact]],
) -> tuple[tuple[Fraction, ...], ...]:
    vectors = tuple(normalized_weights(values) for values in weight_vectors)
    if not vectors:
        raise ValueError("At least one input distribution is required")
    if any(len(values) != len(vectors[0]) for values in vectors):
        raise ValueError("Every distribution must have the same atom count")
    return vectors


def _importance(count: int, weights: Iterable[Exact] | None) -> tuple[Fraction, ...]:
    result = (ONE,) * count if weights is None else _vector(weights)
    if len(result) != count or sum(result, ZERO) <= 0:
        raise ValueError("Importance weights need matching length and positive total")
    return result


def weighted_quantile(
    values: Sequence[Exact], weights: Sequence[Exact], probability: Exact = HALF,
) -> Fraction:
    x, w = _vector(values, nonnegative=False), _vector(weights)
    tau = exact(probability)
    if len(x) != len(w) or not ZERO <= tau <= ONE:
        raise ValueError("Mismatched lengths or probability outside [0,1]")
    # Stable input indices break ties; their ordering cannot affect the scalar.
    entries = sorted((value, i, weight) for i, (value, weight) in enumerate(zip(x, w)) if weight > 0)
    if not entries:
        raise ValueError("A weighted quantile needs positive total importance")
    if tau == 0:
        return entries[0][0]
    target = tau * sum((weight for _, _, weight in entries), ZERO)
    running = ZERO
    for value, _, weight in entries:
        running += weight
        if running >= target:
            return value
    raise AssertionError("The accumulated weight must reach the target")


def cdf_merge(
    weight_vectors: Iterable[Iterable[Exact]],
    input_weights: Iterable[Exact] | None = None,
    rank_weights: Iterable[Exact] | None = None,
    quantile: Exact = HALF,
) -> tuple[Fraction, ...]:
    """Dense CDF quantile/OWA merge, returned as normalized atom masses.

    For rank weights, quantile is ignored; rank weights select the OWA
    operation.  The input_weights/rank_weights combination is rejected.
    """
    vectors = _distributions(weight_vectors)
    m, n = len(vectors), len(vectors[0])
    if rank_weights is not None and input_weights is not None:
        raise ValueError("input_weights and rank_weights are mutually exclusive")
    tau = exact(quantile)
    if not ZERO <= tau <= ONE:
        raise ValueError("Quantile must lie in [0,1]")
    importance = _importance(m, input_weights) if rank_weights is None else None
    ranks = normalized_weights(rank_weights) if rank_weights is not None else None
    if ranks is not None and len(ranks) != m:
        raise ValueError("One rank weight is required per input distribution")
    cumulative = [ZERO] * m
    previous_output = ZERO
    output: list[Fraction] = []
    for index in range(n):
        for j, vector in enumerate(vectors):
            cumulative[j] += vector[index]
        if ranks is None:
            assert importance is not None
            next_output = weighted_quantile(cumulative, importance, tau)
        else:
            next_output = sum((weight * value for weight, value in zip(ranks, sorted(cumulative))), ZERO)
        mass = next_output - previous_output
        assert mass >= 0, "A coordinatewise monotone aggregate must remain a CDF"
        output.append(mass)
        previous_output = next_output
    assert previous_output == 1 and sum(output, ZERO) == 1
    return tuple(output)


def prefix_differences(p: Iterable[Exact], q: Iterable[Exact]) -> tuple[Fraction, ...]:
    pc, qc = cdf(p), cdf(q)
    if len(pc) != len(qc):
        raise ValueError("Distributions must have the same atom count")
    return tuple(a - b for a, b in zip(pc, qc))


def gaps_from_coordinates(coordinates: Iterable[Exact]) -> tuple[Fraction, ...]:
    values = _vector(coordinates, nonnegative=False)
    if not values or any(a > b for a, b in zip(values, values[1:])):
        raise ValueError("Coordinates must be a nonempty nondecreasing sequence")
    return tuple(b - a for a, b in zip(values, values[1:])) + (ZERO,)


def dense_w1(
    p: Iterable[Exact], q: Iterable[Exact], gaps: Iterable[Exact],
) -> Fraction:
    d, g = prefix_differences(p, q), _vector(gaps)
    if len(d) != len(g):
        raise ValueError("gaps must have one entry per atom")
    return sum((length * abs(value) for value, length in zip(d, g)), ZERO)


def monotone_coupling_cost(
    p: Iterable[Exact], q: Iterable[Exact], coordinates: Iterable[Exact],
) -> Fraction:
    """Greedy primal transport oracle independent of CDF integration."""
    a, b = list(normalized_weights(p)), list(normalized_weights(q))
    x = _vector(coordinates, nonnegative=False)
    if len(a) != len(b) or len(a) != len(x):
        raise ValueError("Distributions and coordinates need equal lengths")
    if any(left > right for left, right in zip(x, x[1:])):
        raise ValueError("Coordinates must be nondecreasing")
    i = j = 0
    total = ZERO
    while i < len(a) and j < len(b):
        if a[i] == 0:
            i += 1
            continue
        if b[j] == 0:
            j += 1
            continue
        moved = min(a[i], b[j])
        total += moved * abs(x[i] - x[j])
        a[i] -= moved
        b[j] -= moved
    assert not any(a) and not any(b)
    return total


def merge_objective(
    candidate: Iterable[Exact], weight_vectors: Iterable[Iterable[Exact]],
    gaps: Iterable[Exact], input_weights: Iterable[Exact] | None = None,
) -> Fraction:
    """Sum of input-importance-weighted W1 distances to the candidate.

    Importance weights are not normalized in this objective.  Their common
    scale changes the objective value but never changes its minimizers.
    """
    candidate_values = normalized_weights(candidate)
    vectors = _distributions(weight_vectors)
    importance = _importance(len(vectors), input_weights)
    lengths = tuple(gaps)
    return sum((weight * dense_w1(candidate_values, vector, lengths)
                for weight, vector in zip(importance, vectors)), ZERO)


def quantile_objective(
    candidate: Iterable[Exact], weight_vectors: Iterable[Iterable[Exact]],
    gaps: Iterable[Exact], input_weights: Iterable[Exact] | None = None,
    quantile: Exact = HALF,
) -> Fraction:
    """Integrated pinball loss minimized by the pointwise CDF quantile.

    For u = F_input - F_candidate, rho_q(u) is q*u for u >= 0 and
    (q-1)*u otherwise.  At q=1/2 this equals merge_objective/2.
    """
    candidate_cdf = cdf(candidate)
    vectors = _distributions(weight_vectors)
    importance = _importance(len(vectors), input_weights)
    lengths = _vector(gaps)
    tau = exact(quantile)
    if not ZERO <= tau <= ONE or len(lengths) != len(candidate_cdf):
        raise ValueError("Invalid quantile or gap length")
    total = ZERO
    for weight, vector in zip(importance, vectors):
        input_cdf = cdf(vector)
        if len(input_cdf) != len(candidate_cdf):
            raise ValueError("Candidate and inputs need equal atom counts")
        for source, target, length in zip(input_cdf, candidate_cdf, lengths):
            u = source - target
            total += weight * length * (tau * u if u >= 0 else (tau - 1) * u)
    return total


def enumerate_small_simplex(n: int, denominator: int) -> Iterator[tuple[Fraction, ...]]:
    """Enumerate every n-atom probability vector on the given rational grid.

    There are binomial(denominator+n-1,n-1) outputs.  Intended for small
    independent optimality tests, not production-size computations.
    """
    if not isinstance(n, int) or not isinstance(denominator, int) or n < 1 or denominator < 1:
        raise ValueError("n and denominator must be positive integers")

    def compositions(parts: int, remaining: int, prefix: tuple[int, ...]) -> Iterator[tuple[Fraction, ...]]:
        if parts == 1:
            yield tuple(Fraction(value, denominator) for value in prefix + (remaining,))
            return
        for value in range(remaining + 1):
            yield from compositions(parts - 1, remaining - value, prefix + (value,))

    yield from compositions(n, denominator, ())


def brute_force_optimum(
    weight_vectors: Iterable[Iterable[Exact]], gaps: Iterable[Exact],
    denominator: int, input_weights: Iterable[Exact] | None = None,
    *, quantile: Exact | None = None,
) -> tuple[Fraction, tuple[tuple[Fraction, ...], ...]]:
    """Return the exact grid optimum and every minimizing grid point.

    quantile=None uses the weighted sum of W1 distances.  A supplied
    quantile selects the integrated pinball objective instead.
    """
    vectors = _distributions(weight_vectors)
    importance = _importance(len(vectors), input_weights)
    lengths = tuple(gaps)
    best: Fraction | None = None
    minimizers: list[tuple[Fraction, ...]] = []
    for candidate in enumerate_small_simplex(len(vectors[0]), denominator):
        value = (merge_objective(candidate, vectors, lengths, importance)
                 if quantile is None else
                 quantile_objective(candidate, vectors, lengths, importance, quantile))
        if best is None or value < best:
            best, minimizers = value, [candidate]
        elif value == best:
            minimizers.append(candidate)
    assert best is not None
    return best, tuple(minimizers)


@dataclass(frozen=True)
class MergeCase:
    name: str
    inputs: tuple[tuple[Exact, ...], ...]
    gaps: tuple[Exact, ...]
    expected: tuple[Exact, ...]
    input_weights: tuple[Exact, ...] | None = None
    rank_weights: tuple[Exact, ...] | None = None
    quantile: Exact = HALF


def adversarial_cases() -> tuple[MergeCase, ...]:
    F = Fraction
    return (
        MergeCase("one_atom", ((3,), (F(1, 17),), (9,)), (0,), (1,)),
        MergeCase("switching_two_inputs_creates_new_mass", ((2, 0, 1), (1, 2, 0)), (2, 3, 0), (F(1, 3), F(1, 3), F(1, 3))),
        MergeCase("three_way_switch_nonpower2", ((3, 0, 0, 1, 0), (0, 3, 0, 0, 1), (1, 0, 3, 0, 0)), (1, F(7, 3), 0, F(9, 5), 0), (F(1, 4), F(1, 2), 0, F(1, 4), 0)),
        MergeCase("equal_weight_lower_tie", ((0, 1), (1, 0)), (7, 0), (0, 1)),
        MergeCase("positive_cdf_plateau_tie", ((1, 0, 1), (1, 1, 0)), (2, 5, 0), (F(1, 2), 0, F(1, 2))),
        MergeCase("weighted_majority", ((1, 2, 0), (0, 0, 10)), (3, F(1, 5), 0), (F(1, 3), F(2, 3), 0), input_weights=(2, 1)),
        MergeCase("zero_importance_ignored", ((1, 0, 0), (0, 1, 0), (0, 0, 1)), (4, 11, 0), (0, 1, 0), input_weights=(0, 1, 0)),
        MergeCase("proportional_inputs", ((1, 0, 2), (7, 0, 14), (F(1, 7), 0, F(2, 7))), (F(1, 10**18 + 3), F(10**24 + 7, 19), 0), (F(1, 3), 0, F(2, 3))),
        MergeCase("owa_equal_ranks", ((1, 0, 0), (0, 1, 0), (0, 0, 1)), (2, 9, 0), (F(1, 3), F(1, 3), F(1, 3)), rank_weights=(1, 1, 1)),
        MergeCase("owa_middle_rank", ((1, 0, 0), (0, 1, 0), (0, 0, 1)), (2, 9, 0), (0, 1, 0), rank_weights=(0, 1, 0)),
        MergeCase("owa_unequal_ranks", ((2, 0, 1), (1, 2, 0)), (2, 3, 0), (F(7, 12), F(1, 3), F(1, 12)), rank_weights=(1, 3)),
        MergeCase("quantile_zero", ((2, 0, 1), (1, 2, 0)), (2, 3, 0), (F(1, 3), F(1, 3), F(1, 3)), quantile=0),
        MergeCase("quantile_one", ((2, 0, 1), (1, 2, 0)), (2, 3, 0), (F(2, 3), F(1, 3), 0), quantile=1),
        MergeCase("quantile_zero_ignores_zero_importance", ((1, 0, 0), (0, 1, 0), (0, 0, 1)), (2, 3, 0), (0, 1, 0), input_weights=(1, 1, 0), quantile=0),
        MergeCase("rational_importance_exact_tie", ((0, 1, 0), (1, 0, 0), (0, 0, 1)), (F(1, 97), F(999999999, 13), 0), (0, 1, 0), input_weights=(F(1, 7), F(1, 7), 0)),
        MergeCase("all_gap_lengths_zero", ((2, 0, 1), (1, 2, 0)), (0, 0, 0), (F(1, 3), F(1, 3), F(1, 3))),
        MergeCase("seven_atoms_zero_plateaus", ((0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0), (0, 0, 0, 1, 0, 0, 0)), (0, F(1, 2), 0, F(7, 3), 0, 5, 0), (0, 0, 0, 1, 0, 0, 0)),
    )


def self_test() -> None:
    for case in adversarial_cases():
        result = cdf_merge(case.inputs, case.input_weights, case.rank_weights, case.quantile)
        expected = tuple(exact(value) for value in case.expected)
        assert result == expected, (case.name, result, expected)
        # Derive coordinates and independently compare primal transport with
        # the prefix formula.  The final gap is zero in every fixture.
        coordinates: list[Fraction] = [ZERO]
        for gap in case.gaps[:-1]:
            coordinates.append(coordinates[-1] + exact(gap))
        assert gaps_from_coordinates(coordinates) == tuple(exact(value) for value in case.gaps)
        for vector in case.inputs:
            assert dense_w1(result, vector, case.gaps) == monotone_coupling_cost(result, vector, coordinates)
        if case.rank_weights is None:
            median = cdf_merge(case.inputs, case.input_weights)
            assert quantile_objective(median, case.inputs, case.gaps, case.input_weights) * 2 == merge_objective(median, case.inputs, case.gaps, case.input_weights)

    # This atom is formed by switching input CDFs, not by selecting or
    # averaging their corresponding input masses.
    switched = cdf_merge(((2, 0, 1), (1, 2, 0)))
    assert switched[1] == Fraction(1, 3)
    assert switched[1] not in (normalized_weights((2, 0, 1))[1], normalized_weights((1, 2, 0))[1])

    grid_cases = (
        (((2, 0, 1), (1, 2, 0)), (2, 3, 0), None, 3),
        (((1, 0, 3), (0, 3, 1), (2, 1, 1)), (Fraction(1, 3), 7, 0), (2, 1, 2), 4),
        (((1, 0, 0, 1), (0, 1, 1, 0), (1, 1, 0, 0)), (1, 0, 3, 0), None, 4),
    )
    for inputs, gaps, importance, denominator in grid_cases:
        merged = cdf_merge(inputs, importance)
        optimum, minimizers = brute_force_optimum(inputs, gaps, denominator, importance)
        assert merge_objective(merged, inputs, gaps, importance) == optimum
        assert merged in minimizers
        for tau in (ZERO, Fraction(1, 3), HALF, Fraction(2, 3), ONE):
            selected = cdf_merge(inputs, importance, quantile=tau)
            optimum, _ = brute_force_optimum(inputs, gaps, denominator, importance, quantile=tau)
            assert quantile_objective(selected, inputs, gaps, importance, tau) == optimum

    assert len(tuple(enumerate_small_simplex(3, 4))) == 15
    invalid = (
        ((), None, None),
        (((0, 0),), None, None),
        (((1, -1),), None, None),
        (((1,), (1, 0)), None, None),
        (((1, 0), (0, 1)), (0, 0), None),
        (((1, 0), (0, 1)), (1,), None),
        (((1, 0), (0, 1)), (1, 1), (1, 1)),
        (((1, 0), (0, 1)), None, (0, 0)),
        (((1, 0), (0, 1)), None, (1,)),
        (((1, 0), (0, 0)), (1, 0), None),
    )
    for vectors, importance, ranks in invalid:
        try:
            cdf_merge(vectors, importance, ranks)
        except ValueError:
            pass
        else:
            raise AssertionError(("Invalid merge accepted", vectors, importance, ranks))


if __name__ == "__main__":
    self_test()
    print(f"dense_oracles: {len(adversarial_cases())} exact fixtures, primal transport, and simplex optima passed")
