#!/usr/bin/env python3
"""Exact finite checks for the generic-group information-law manuscript.

This is independent verification code, not a formal proof.  The simulated
strategies use only equality of handles.  Canonical first-occurrence labels
therefore remove irrelevant randomness from a random injective encoding.

Checks:
  * all affine congruences modulo B for 2 <= B <= 128;
  * real versus formal/genie transcripts, exhaustively over every exponent;
  * exact transcript entropy and the coupling-based information bound;
  * Pohlig--Hellman digit extraction, through an opaque handle oracle, on
    several non-squarefree orders, exhaustively over every exponent.

Run with Python 3.9+:
    python3 code/check_generic_model.py --output checks/generic_model.json
"""

from __future__ import annotations

import argparse
import json
import math
from collections import Counter
from pathlib import Path


def factor(n: int) -> dict[int, int]:
    result: dict[int, int] = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            result[q] = result.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def smooth_part(n: int, cutoff: int) -> int:
    return math.prod(q**e for q, e in factor(n).items() if q <= cutoff)


def entropy(histogram: Counter) -> float:
    total = sum(histogram.values())
    return -sum((count / total) * math.log(count / total)
                for count in histogram.values() if count)


def binary_entropy(p: float) -> float:
    if p == 0.0 or p == 1.0:
        return 0.0
    return -p * math.log(p) - (1.0 - p) * math.log1p(-p)


def check_affine_congruences() -> dict:
    equations = 0
    moduli = 0
    prime_power_moduli = 0
    sharp_examples = []
    for b in range(2, 129):
        primes = factor(b)
        least_prime = min(primes)
        moduli += 1
        if len(primes) == 1 and next(iter(primes.values())) > 1:
            prime_power_moduli += 1
        for coefficient in range(b):
            counts = Counter((coefficient * x) % b for x in range(b))
            for target in range(b):
                if coefficient == 0 and target == 0:
                    continue  # Identical affine functions: deliberately excluded.
                roots = counts[target]
                equations += 1
                assert roots * least_prime <= b, (b, coefficient, target, roots)
                if coefficient:
                    divisor = math.gcd(coefficient, b)
                    expected = divisor if target % divisor == 0 else 0
                    assert roots == expected
        # On q^e the test q^(e-1) X = 0 has exactly q^(e-1) roots.
        if len(primes) == 1 and next(iter(primes.values())) > 1:
            q, e = next(iter(primes.items()))
            coefficient = q ** (e - 1)
            roots = sum(coefficient * x % b == 0 for x in range(b))
            assert roots * q == b
            sharp_examples.append({"B": b, "q": q, "coefficient": coefficient,
                                   "roots": roots, "probability": roots / b})
    return {"status": "passed", "moduli": moduli,
            "nontrivial_equations": equations,
            "non_squarefree_prime_power_moduli": prime_power_moduli,
            "sharp_prime_power_examples": sharp_examples}


def next_query(kind: str, step: int, labels: list[int]) -> tuple[int, int, int]:
    """Adaptive choices inspect equality only, never numerical label values."""
    last = len(labels) - 1
    hit_zero = labels[last] == labels[0]
    hit_one = labels[last] == labels[1]
    hit_secret = labels[last] == labels[2]
    if kind == "prime_power_projection":
        # For N=2*257^2, produce (N/257)X=514X using ten queries.
        # The equality with zero has probability 1/257, not 1/257^2.
        if step < 8:
            return (last, last, 1)
        if step == 8:
            return (last, 2, 1)
        return (last, last, 1)
    if kind == "ladder":
        if hit_zero:
            return (2, 1, -1)
        if hit_one and step:
            return (2, 2, 1)
        return (last, 1, 1)
    if kind == "mixed":
        if hit_zero:
            return (2, 1, 1)
        if hit_one:
            return (2, 1, -1)
        if hit_secret:
            return (2, 2, 1)
        schedule = ((last, 1, -1), (last, last, 1),
                    (last, 2, 1), (1, last, -1))
        return schedule[step % len(schedule)]
    if kind == "collision_branch":
        repeated = any(labels[last] == labels[j] for j in range(last))
        if repeated:
            return (2, (step % 2), -1)
        if step % 3 == 0:
            return (last, last, 1)
        if step % 3 == 1:
            return (last, 1, -1)
        return (last, 2, 1)
    raise ValueError(kind)


def transcript(n: int, x: int, budget: int, kind: str,
               a: int | None = None) -> tuple[tuple, list[tuple[int, int]], list[int]]:
    """Return canonical transcript, affine forms, and handle labels.

    For a=None, equality is evaluation at x modulo n.
    Otherwise this is the ideal oracle conditional on X modulo a.  The
    complementary factor b=n/a is retained symbolically.
    A form is (coefficient of X, constant), with coefficients reduced modulo n.
    """
    b = n // a if a is not None else None
    known_residue = x % a if a is not None else None
    forms: list[tuple[int, int]] = []
    labels: list[int] = []
    seen: dict[object, int] = {}

    def add_form(form: tuple[int, int]) -> None:
        coefficient, constant = form
        if a is None:
            key = (coefficient * x + constant) % n
        else:
            key = ((coefficient * known_residue + constant) % a,
                   coefficient % b, constant % b)
        if key not in seen:
            seen[key] = len(seen)
        forms.append(form)
        labels.append(seen[key])

    for form in ((0, 0), (0, 1), (1, 0)):
        add_form(form)
    events = [("initial", *labels)]
    for step in range(budget):
        left, right, sign = next_query(kind, step, labels)
        c1, d1 = forms[left]
        c2, d2 = forms[right]
        add_form(((c1 + sign * c2) % n, (d1 + sign * d2) % n))
        events.append((left, right, sign, labels[-1]))
    return tuple(events), forms, labels


def has_accidental_collision(n: int, x: int, forms: list[tuple[int, int]],
                             labels: list[int]) -> bool:
    evaluated = [(coefficient * x + constant) % n for coefficient, constant in forms]
    return any(labels[i] != labels[j] and evaluated[i] == evaluated[j]
               for i in range(len(forms)) for j in range(i))


def check_one_transcript_case(n: int, cutoff: int, budget: int, kind: str) -> dict:
    a = smooth_part(n, cutoff)
    b = n // a
    assert math.gcd(a, b) == 1 and b > 1
    least_prime = min(factor(b))
    ideals = {residue: transcript(n, residue, budget, kind, a=a)
              for residue in range(a)}
    real_histogram: Counter = Counter()
    conditional_histograms = {residue: Counter() for residue in range(a)}
    mismatches = Counter()
    for x in range(n):
        real, _, _ = transcript(n, x, budget, kind)
        ideal, ideal_forms, ideal_labels = ideals[x % a]
        mismatch = real != ideal
        accidental = has_accidental_collision(n, x, ideal_forms, ideal_labels)
        # The first accidental equality is exactly where the coupled paths part.
        assert mismatch == accidental, (n, x, cutoff, budget, kind)
        real_histogram[real] += 1
        conditional_histograms[x % a][real] += 1
        mismatches[x % a] += mismatch
    pairs = math.comb(budget + 3, 2)
    epsilon_bound = pairs / least_prime
    for residue in range(a):
        assert mismatches[residue] * least_prime <= pairs * b
    epsilon = sum(mismatches.values()) / n
    if kind == "prime_power_projection":
        assert n == 2 * 257**2 and budget == 10
        assert epsilon + 1e-12 >= 1 / 257
    information = entropy(real_histogram)  # Deterministic transcript: I(X;Z)=H(Z).
    conditional_information = sum(entropy(h) for h in conditional_histograms.values()) / a
    actual_error_entropy_bound = binary_entropy(epsilon) + epsilon * math.log(b)
    assert conditional_information <= actual_error_entropy_bound + 1e-10
    assert information <= math.log(a) + actual_error_entropy_bound + 1e-10
    ceiling_bound_checked = epsilon_bound <= 0.5
    if ceiling_bound_checked:
        ceiling_information_bound = (math.log(a) + binary_entropy(epsilon_bound)
                                     + epsilon_bound * math.log(b))
        assert information <= ceiling_information_bound + 1e-10
        assert conditional_information <= ceiling_information_bound - math.log(a) + 1e-10
    else:
        ceiling_information_bound = None
    return {"N": n, "cutoff": cutoff, "A": a, "B": b,
            "least_prime_of_B": least_prime, "query_budget": budget,
            "strategy": kind, "exponents_checked": n,
            "actual_mismatch_fraction": epsilon,
            "union_bound_fraction": epsilon_bound,
            "mutual_information_nats": information,
            "conditional_information_nats": conditional_information,
            "actual_error_conditional_bound_nats": actual_error_entropy_bound,
            "ceiling_bound_checked": ceiling_bound_checked,
            "ceiling_information_bound_nats": ceiling_information_bound,
            "status": "passed"}


class GenericOracle:
    """Only this oracle implementation sees group elements as integers."""

    def __init__(self, order: int, secret: int):
        self.order = order
        self.operations = 0
        self._elements: list[int] = []
        self._encoding: dict[int, int] = {}
        self.zero = self._encode(0)
        self.generator = self._encode(1)
        self.target = self._encode(secret)

    def _encode(self, element: int) -> int:
        element %= self.order
        if element not in self._encoding:
            self._encoding[element] = len(self._elements)
            self._elements.append(element)
        return self._encoding[element]

    def add(self, left: int, right: int) -> int:
        self.operations += 1
        return self._encode(self._elements[left] + self._elements[right])

    def subtract(self, left: int, right: int) -> int:
        self.operations += 1
        return self._encode(self._elements[left] - self._elements[right])


def scalar_multiply(oracle: GenericOracle, handle: int, scalar: int) -> int:
    assert scalar >= 0
    result = oracle.zero
    power = handle
    while scalar:
        if scalar & 1:
            result = oracle.add(result, power)
        scalar >>= 1
        if scalar:
            power = oracle.add(power, power)
    return result


def baby_step_giant_step(oracle: GenericOracle, base: int, target: int, order: int) -> int:
    width = math.isqrt(order - 1) + 1
    babies: dict[int, int] = {}
    current = oracle.zero
    for j in range(width):
        babies[current] = j  # Handle equality only.
        current = oracle.add(current, base)
    stride = current  # width times base.
    current = target
    for i in range(width + 1):
        if current in babies:
            return (i * width + babies[current]) % order
        current = oracle.subtract(current, stride)
    raise AssertionError("No logarithm found in the promised cyclic subgroup")


def pohlig_hellman_smooth_residue(oracle: GenericOracle, cutoff: int) -> tuple[int, int]:
    """Return X modulo the whole prime-power part with prime bases <= cutoff."""
    residue, modulus = 0, 1
    for q, exponent in factor(oracle.order).items():
        if q > cutoff:
            continue
        q_power = q**exponent
        projection = oracle.order // q_power
        base = scalar_multiply(oracle, oracle.generator, projection)
        target = scalar_multiply(oracle, oracle.target, projection)
        digit_base = scalar_multiply(oracle, base, q ** (exponent - 1))
        prefix = 0
        for j in range(exponent):
            corrected = oracle.subtract(target, scalar_multiply(oracle, base, prefix))
            digit_target = scalar_multiply(oracle, corrected, q ** (exponent - 1 - j))
            digit = baby_step_giant_step(oracle, digit_base, digit_target, q)
            prefix += digit * q**j
        # CRT on pairwise coprime whole prime powers, using known integers only.
        adjustment = ((prefix - residue) * pow(modulus, -1, q_power)) % q_power
        residue += modulus * adjustment
        modulus *= q_power
        residue %= modulus
    return residue, modulus


def check_pohlig_hellman() -> dict:
    cases = [(8, 2), (9, 3), (12, 2), (18, 3), (25, 5), (27, 3),
             (36, 3), (49, 7), (72, 2), (72, 3), (100, 5), (225, 3),
             (225, 5), (343, 7), (864, 3), (1800, 3), (1800, 5)]
    report = []
    for n, cutoff in cases:
        expected_modulus = smooth_part(n, cutoff)
        counts = []
        for x in range(n):
            oracle = GenericOracle(n, x)
            residue, modulus = pohlig_hellman_smooth_residue(oracle, cutoff)
            assert modulus == expected_modulus
            assert residue == x % modulus, (n, cutoff, x, residue, modulus)
            counts.append(oracle.operations)
        report.append({"N": n, "cutoff": cutoff, "recovered_modulus": expected_modulus,
                       "exponents_checked": n, "min_group_operations": min(counts),
                       "max_group_operations": max(counts), "status": "passed"})
    return {"status": "passed", "cases": report,
            "total_exponents_checked": sum(n for n, _ in cases)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the JSON report to this path")
    args = parser.parse_args()
    cases = [(6, 2, 2), (12, 2, 3), (36, 2, 3), (72, 2, 3),
             (72 * 17, 3, 1), (9 * 31, 3, 3), (6 * 101, 3, 6),
             (2 * 31**2, 2, 3), (2 * 101**2, 2, 6)]
    transcript_reports = [check_one_transcript_case(n, cutoff, budget, kind)
                          for n, cutoff, budget in cases
                          for kind in ("ladder", "mixed", "collision_branch")]
    transcript_reports.append(check_one_transcript_case(
        2 * 257**2, 2, 10, "prime_power_projection"))
    report = {
        "status": "passed",
        "scope": "Exact finite verification; these computations are not a proof of the asymptotic theorem.",
        "encoding_note": "Strategies inspect handle equality only; canonical labels preserve their full information.",
        "affine_congruences": check_affine_congruences(),
        "transcript_checks": transcript_reports,
        "total_transcript_exponents_checked": sum(r["exponents_checked"] for r in transcript_reports),
        "transcript_cases_with_small_error_ceiling": sum(r["ceiling_bound_checked"] for r in transcript_reports),
        "pohlig_hellman": check_pohlig_hellman(),
    }
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
        print(json.dumps({"status": report["status"], "report": str(args.output),
                          "transcript_exponents": report["total_transcript_exponents_checked"],
                          "PH_exponents": report["pohlig_hellman"]["total_exponents_checked"],
                          "affine_equations": report["affine_congruences"]["nontrivial_equations"]},
                         sort_keys=True))
    else:
        print(rendered, end="")


if __name__ == "__main__":
    main()
