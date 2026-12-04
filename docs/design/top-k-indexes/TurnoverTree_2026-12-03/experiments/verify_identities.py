#!/usr/bin/env python3
"""Independent finite checks for two mathematical ingredients of TurnoverTree.

This script imports no implementation code.  It enumerates finite ordered
instances to check the crossing/boundary-repair/heap-overselection identities,
then differentiates Plackett--Luce probabilities with exact fractions and
compares the derivative to the exponential-race crossing-flux expression.

The heapq enumeration is a semantic oracle, NOT an implementation of the
linear-time heap-selection theorem used in the sharper theoretical bound.
Finite verification is evidence for the formulas, not a substitute for proof.

Run from any directory:
    python3 experiments/verify_identities.py
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import heapq
from itertools import permutations
import json
from pathlib import Path
from random import Random
import sys
from time import perf_counter


def ancestor_budget(n_padded: int, count: int) -> int:
    """Exact upper bound sum_depth min(2**depth, count)."""
    height = n_padded.bit_length() - 1
    return sum(min(1 << depth, count) for depth in range(height + 1))


def overselect_leaves(
    priorities: tuple[int, ...], category: set[int], count: int, reverse: bool
) -> tuple[list[int], int]:
    """Enumerate B_N(count) smallest virtual heap nodes with heapq.

    Tuple entries are (winner score, winner identifier, node heap-index).
    Reversed score/identifier order handles largest-selected extraction.
    """
    n = len(priorities)
    padded = 1 << (n - 1).bit_length()
    winner: list[tuple[float | int, int]] = [(float("inf"), 0)] * (2 * padded)
    for ident in range(n):
        if ident in category:
            pair = (priorities[ident], ident)
            winner[padded + ident] = (-pair[0], -pair[1]) if reverse else pair
    for node in range(padded - 1, 0, -1):
        winner[node] = min(winner[2 * node], winner[2 * node + 1])

    budget = ancestor_budget(padded, count)
    queue = [(*winner[1], 1)]
    eligible_leaves: list[int] = []
    for _ in range(budget):
        _, _, node = heapq.heappop(queue)
        if node < padded:
            for child in (2 * node, 2 * node + 1):
                heapq.heappush(queue, (*winner[child], child))
        elif node - padded in category:
            eligible_leaves.append(node - padded)

    key = lambda ident: (priorities[ident], ident)
    answer = sorted(eligible_leaves, key=key, reverse=reverse)[:count]
    expected = sorted(category, key=key, reverse=reverse)[:count]
    assert answer == expected, (priorities, category, count, reverse, answer, expected)
    return answer, budget


def verify_selection(max_n: int) -> dict[str, object]:
    ordered_instances = 0
    nonzero_turnover = 0
    heap_calls = 0
    heap_nodes = 0
    exhaustions = 0
    for n in range(1, max_n + 1):
        universe = set(range(n))
        for priorities in permutations(range(n)):
            key = lambda ident: (priorities[ident], ident)
            for k in range(n + 1):
                selected = set(range(k))
                unselected = universe - selected
                target = set(sorted(universe, key=key)[:k])
                churn = len(selected - target)
                descending_in = sorted(selected, key=key, reverse=True)
                ascending_out = sorted(unselected, key=key)
                crossings = sum(
                    key(outside) < key(inside)
                    for inside, outside in zip(descending_in, ascending_out)
                )
                assert churn == crossings

                if churn:
                    nonzero_turnover += 1
                    limit = min(k, n - k)
                    count = 1
                    while (
                        count < limit
                        and key(ascending_out[count - 1])
                        < key(descending_in[count - 1])
                    ):
                        count = min(2 * count, limit)
                    assert count <= 2 * churn
                    exhaustions += int(count == limit)

                    incoming_boundary, budget_out = overselect_leaves(
                        priorities, unselected, count, False
                    )
                    outgoing_boundary, budget_in = overselect_leaves(
                        priorities, selected, count, True
                    )
                    heap_calls += 2
                    heap_nodes += budget_out + budget_in
                    a = set(outgoing_boundary)
                    b = set(incoming_boundary)
                    repaired = (selected - a) | set(sorted(a | b, key=key)[:count])
                    assert repaired == target
                ordered_instances += 1

    return {
        "maximum_n": max_n,
        "ordered_instances": ordered_instances,
        "nonzero_turnover_instances": nonzero_turnover,
        "terminal_exhaustion_cases": exhaustions,
        "heap_overselection_calls": heap_calls,
        "virtual_heap_nodes_enumerated": heap_nodes,
        "crossing_identity_passed": True,
        "doubling_bound_passed": True,
        "boundary_repair_identity_passed": True,
        "heap_overselection_identity_passed": True,
    }


def rational_statistics(weights: list[int], cohort: set[int], k: int) -> dict[str, Fraction]:
    """Compute f, f', flux, and moment inequalities by ordered-tuple enumeration."""
    n = len(weights)
    mean = Fraction(0)
    derivative = Fraction(0)
    flux = Fraction(0)
    moment_a = Fraction(0)
    moment_b = Fraction(0)
    total_probability = Fraction(0)
    for sequence in permutations(range(n), k):
        remaining = set(range(n))
        probability = Fraction(1)
        conditional_expected_time = Fraction(0)
        log_derivative = Fraction(0)
        count_a = 0
        for position, ident in enumerate(sequence):
            rate_a = sum(weights[j] for j in remaining if j in cohort)
            rate_b = sum(weights[j] for j in remaining if j not in cohort)
            total_rate = rate_a + rate_b
            probability *= Fraction(weights[ident], total_rate)
            conditional_expected_time += Fraction(1, total_rate)
            log_derivative += int(ident in cohort) - Fraction(rate_a, total_rate)
            count_a += int(ident in cohort)
            if position == k - 1:
                flux_factor = conditional_expected_time * Fraction(
                    rate_a * rate_b, total_rate
                )
                factor_a = conditional_expected_time * rate_a
                factor_b = conditional_expected_time * rate_b
            remaining.remove(ident)
        total_probability += probability
        mean += probability * count_a
        derivative += probability * count_a * log_derivative
        flux += probability * flux_factor
        moment_a += probability * factor_a
        moment_b += probability * factor_b
    assert total_probability == 1
    return {
        "mean": mean,
        "derivative": derivative,
        "flux": flux,
        "moment_a": moment_a,
        "moment_b": moment_b,
        "logistic_upper_bound": mean * (k - mean) / k,
    }


def verify_flux(seed: int, repetitions: int) -> dict[str, object]:
    random = Random(seed)
    checks = 0
    strict_logistic_cases = 0
    for n in range(2, 7):
        for _ in range(repetitions):
            weights = [random.randint(1, 9) for _ in range(n)]
            cohort = {i for i in range(n) if random.randrange(2)}
            for k in range(1, n):
                stats = rational_statistics(weights, cohort, k)
                assert stats["derivative"] == stats["flux"], (weights, cohort, k, stats)
                assert stats["moment_a"] <= stats["mean"]
                assert stats["moment_b"] <= k - stats["mean"]
                assert 0 <= stats["derivative"] <= stats["logistic_upper_bound"]
                strict_logistic_cases += int(
                    stats["derivative"] < stats["logistic_upper_bound"]
                )
                checks += 1

    example_weights = [3, 1, 4, 2]
    example_cohort = {0, 2}
    example_k = 2
    example = rational_statistics(example_weights, example_cohort, example_k)
    return {
        "seed": seed,
        "repetitions_per_universe_size": repetitions,
        "maximum_n": 6,
        "cases": checks,
        "strict_logistic_cases": strict_logistic_cases,
        "exact_derivative_equals_flux": True,
        "moment_inequalities_passed": True,
        "logistic_inequality_passed": True,
        "example": {
            "weights": example_weights,
            "cohort": sorted(example_cohort),
            "k": example_k,
            **{name: str(value) for name, value in example.items()},
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--flux-repetitions", type=int, default=10)
    parser.add_argument("--seed", type=int, default=871)
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "results" / "identity_checks.json",
    )
    args = parser.parse_args()
    if not 1 <= args.max_n <= 8:
        parser.error("--max-n must lie in [1,8]; enumeration is factorial")
    if args.flux_repetitions < 1:
        parser.error("--flux-repetitions must be positive")
    started = perf_counter()
    report = {
        "all_checks_passed": True,
        "scope_note": (
            "Finite exact checks support the formulas but do not replace proofs. "
            "The heapq extractor is a semantic oracle, not the linear-time heap selector."
        ),
        "selection": verify_selection(args.max_n),
        "crossing_flux": verify_flux(args.seed, args.flux_repetitions),
        "python_version": sys.version.split()[0],
    }
    report["elapsed_seconds"] = round(perf_counter() - started, 6)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
