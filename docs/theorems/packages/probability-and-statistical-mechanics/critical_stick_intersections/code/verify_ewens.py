#!/usr/bin/env python3
"""Independent exact enumeration checks and optional Ewens experiment.

The finite enumeration checks identities (E12) for all permutations up to
order seven and three rational Ewens parameters.  The optional Monte Carlo
section is illustrative only; it neither proves nor estimates an asymptotic
constant in the critical theorem.
"""

from fractions import Fraction
from itertools import permutations
import argparse
import json
import math
from pathlib import Path


def cycle_lengths(perm):
    seen = set()
    lengths = []
    for v in range(len(perm)):
        if v in seen:
            continue
        cur, length = v, 0
        while cur not in seen:
            seen.add(cur)
            length += 1
            cur = perm[cur]
        lengths.append(length)
    return lengths


def invariant_counts(lengths, n):
    coeff = [1] + [0] * n
    for length in lengths:
        for m in range(n, length - 1, -1):
            coeff[m] += coeff[m - length]
    return coeff


def rising(theta, n):
    out = Fraction(1)
    for j in range(n):
        out *= theta + j
    return out


def exact_checks():
    cases, checked_permutations = 0, 0
    for n in range(1, 8):
        aggregate = {}
        for perm in permutations(range(n)):
            lengths = cycle_lengths(perm)
            coeff = invariant_counts(lengths, n)
            bucket = aggregate.setdefault(len(lengths), [0] * (n + 1))
            for m, count in enumerate(coeff):
                bucket[m] += count
            checked_permutations += 1
        for theta in map(Fraction, ("1/2", "1", "3/2")):
            normalizer = rising(theta, n)
            for m in range(n + 1):
                enumerated = sum(
                    theta**cycles * coeff[m]
                    for cycles, coeff in aggregate.items()
                ) / normalizer
                formula = (
                    math.comb(n, m)
                    * rising(theta, m)
                    * rising(theta, n - m)
                    / normalizer
                )
                assert enumerated == formula, (n, theta, m)
                cases += 1
    return {
        "status": "passed",
        "permutations_enumerated": checked_permutations,
        "exact_rational_identity_cases": cases,
        "n_range": [1, 7],
        "theta_values": ["1/2", "1", "3/2"],
    }


def sample_ewens_lengths(n, theta, rng):
    """Regenerative exact law, sampled with finite-precision RNG primitives.

The cycle containing the least unused label has length
1 + Binomial(n-1, V), V~Beta(1,theta).  Conditional on its set, the
remaining permutation is independent Ewens(theta).
"""
    lengths = []
    remaining = n
    while remaining:
        fraction = rng.beta(1.0, theta)
        length = 1 + int(rng.binomial(remaining - 1, fraction))
        lengths.append(length)
        remaining -= length
    return lengths


def attainable_bitset(lengths):
    bits = 1
    for length in lengths:
        bits |= bits << length
    return bits


def experiment(trials, seed=20261201):
    import numpy as np

    rng = np.random.default_rng(seed)
    theta = 1.0 / (2.0 * math.log(2.0))
    output = []
    for n in [100, 1000, 10000, 100000, 1000000]:
        lower, upper = math.ceil(n / 10), math.floor(9 * n / 10)
        mask = ((1 << (upper + 1)) - 1) ^ ((1 << lower) - 1)
        successes = 0
        for _ in range(trials):
            first = attainable_bitset(sample_ewens_lengths(n, theta, rng))
            second = attainable_bitset(sample_ewens_lengths(n, theta, rng))
            successes += bool(first & second & mask)
        rate = successes / trials
        output.append({
            "n": n,
            "successes": successes,
            "trials": trials,
            "empirical_probability": rate,
            "binomial_standard_error": math.sqrt(rate * (1 - rate) / trials),
            "probability_times_sqrt_log_n": rate * math.sqrt(math.log(n)),
        })
    return {
        "warning": "Finite-sample Monte Carlo illustration; not proof or fitted asymptotics.",
        "event": "Two permutations have a common invariant size in [0.1n,0.9n].",
        "theta": theta,
        "theta_definition": "1/(2 log 2)",
        "seed": seed,
        "rows": output,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--trials", type=int, default=0)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1]
                        / "data" / "ewens_verification.json")
    args = parser.parse_args()
    result = {"exact_checks": exact_checks()}
    if args.trials:
        result["experiment"] = experiment(args.trials)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
