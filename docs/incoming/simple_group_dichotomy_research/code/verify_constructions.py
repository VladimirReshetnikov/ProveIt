#!/usr/bin/env python3
"""Exact, deterministic consistency checks accompanying the mathematical paper.

This program uses only the Python standard library and integer arithmetic.
It checks selected algebraic identities in the bicyclic monoid algebra
    (Z/qZ)<a,b | a*b = 1>,
whose normal-form basis is b**i * a**j, i,j >= 0.  This algebra is a convenient
test model for a one-sided inverse: b*a != 1 by its normal-form basis.

These are consistency checks, NOT a proof of the recent input theorems,
NOT a construction or word-problem solver for the group S, and NOT Lean
verification.  In particular the bicyclic monoid is not a group, and its
algebra must not be confused with a group algebra.  The accompanying paper
proves the identities for arbitrary unital rings algebraically.

Run from any directory:
    python3 code/verify_constructions.py
The default report is evidence/computational_checks.json beside the code
directory.  An alternative destination can be set with --output PATH.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Optional, Tuple


Basis = Tuple[int, int]
Element = Dict[Basis, int]
ASSERTIONS = Counter()


def require(condition: bool, category: str, message: str) -> None:
    """Unlike an assert statement, this check remains active under python -O."""
    ASSERTIONS[category] += 1
    if not condition:
        raise AssertionError(f"{category}: {message}")


def basis_product(left: Basis, right: Basis) -> Basis:
    """Reduce b^i a^j b^k a^ell using a*b=1, without commuting a and b."""
    i, j = left
    k, ell = right
    cancelled = min(j, k)
    return i + k - cancelled, j + ell - cancelled


@dataclass(frozen=True)
class BicyclicAlgebra:
    modulus: int

    def __post_init__(self) -> None:
        if self.modulus < 2:
            raise ValueError("The modulus must be at least two.")

    def clean(self, coefficients: Element) -> Element:
        return {
            key: value % self.modulus
            for key, value in coefficients.items()
            if value % self.modulus
        }

    def basis(self, i: int, j: int, coefficient: int = 1) -> Element:
        if min(i, j) < 0:
            raise ValueError("Normal-form exponents must be nonnegative.")
        return self.clean({(i, j): coefficient})

    def add(self, *terms: Element) -> Element:
        result: Element = {}
        for term in terms:
            for key, coefficient in term.items():
                result[key] = result.get(key, 0) + coefficient
        return self.clean(result)

    def scale(self, scalar: int, term: Element) -> Element:
        return self.clean({key: scalar * value for key, value in term.items()})

    def sub(self, left: Element, right: Element) -> Element:
        return self.add(left, self.scale(-1, right))

    def mul(self, left: Element, right: Element) -> Element:
        result: Element = {}
        for left_key, left_coefficient in left.items():
            for right_key, right_coefficient in right.items():
                key = basis_product(left_key, right_key)
                result[key] = (
                    result.get(key, 0) + left_coefficient * right_coefficient
                )
        return self.clean(result)

    def power(self, term: Element, exponent: int) -> Element:
        if exponent < 0:
            raise ValueError("Only nonnegative powers are used.")
        result = self.basis(0, 0)
        for _ in range(exponent):
            result = self.mul(result, term)
        return result


def reduce_word(word: str) -> str:
    """Independent literal-word reduction for the single rule 'ab' -> ''."""
    stack = []
    for letter in word:
        if letter not in "ab":
            raise ValueError("Only a and b are valid letters.")
        if letter == "b" and stack and stack[-1] == "a":
            stack.pop()
        else:
            stack.append(letter)
    return "".join(stack)


def check_normal_forms() -> dict:
    cases = 0
    for i in range(5):
        for j in range(5):
            for k in range(5):
                for ell in range(5):
                    product = basis_product((i, j), (k, ell))
                    literal = reduce_word("b" * i + "a" * j + "b" * k + "a" * ell)
                    expected = "b" * product[0] + "a" * product[1]
                    require(literal == expected, "normal_forms", "product mismatch")
                    cases += 1
    return {"status": "passed", "products_checked": cases, "exponents": [0, 4]}


def check_one_sided_identities() -> dict:
    reports = []
    for modulus in (2, 3, 5, 4, 9):
        ring = BicyclicAlgebra(modulus)
        one, a, b = ring.basis(0, 0), ring.basis(0, 1), ring.basis(1, 0)
        e = ring.sub(one, ring.mul(b, a))
        require(ring.mul(a, b) == one, "one_sided_identities", f"ab, mod {modulus}")
        require(ring.mul(b, a) != one, "one_sided_identities", f"ba, mod {modulus}")
        require(ring.mul(e, e) == e, "one_sided_identities", f"e^2, mod {modulus}")
        require(ring.mul(a, e) == {}, "one_sided_identities", f"ae, mod {modulus}")
        require(ring.mul(e, b) == {}, "one_sided_identities", f"eb, mod {modulus}")
        require(
            ring.add(ring.mul(b, a), e) == one,
            "one_sided_identities",
            f"ba+e, mod {modulus}",
        )

        units = {
            (i, j): ring.mul(ring.mul(ring.power(b, i), e), ring.power(a, j))
            for i in range(4)
            for j in range(4)
        }
        for i in range(4):
            for j in range(4):
                require(units[i, j] != {}, "matrix_units", "a matrix unit vanished")
                for k in range(4):
                    for ell in range(4):
                        expected = units[i, ell] if j == k else {}
                        require(
                            ring.mul(units[i, j], units[k, ell]) == expected,
                            "matrix_units",
                            f"E_({i},{j})E_({k},{ell}), mod {modulus}",
                        )

        for n in range(9):
            total: Element = {}
            for i in range(n):
                total = ring.add(
                    total, ring.mul(ring.mul(ring.power(b, i), e), ring.power(a, i))
                )
            target = ring.sub(one, ring.mul(ring.power(b, n), ring.power(a, n)))
            require(total == target, "telescoping", f"n={n}, mod {modulus}")
            require(
                ring.mul(total, total) == total,
                "telescoping",
                f"telescoping sum not idempotent, n={n}, mod {modulus}",
            )

        reports.append(
            {
                "modulus": modulus,
                "basic_identities": 6,
                "nonzero_matrix_units": 16,
                "matrix_unit_products": 256,
                "telescoping_cases": 9,
                "telescoping_idempotence_cases": 9,
                "status": "passed",
            }
        )
    return {"status": "passed", "coefficient_rings": reports}


def perturbation_list(ring: BicyclicAlgebra) -> list[Element]:
    one, a, b = ring.basis(0, 0), ring.basis(0, 1), ring.basis(1, 0)
    return [
        {},
        one,
        a,
        b,
        ring.mul(b, a),
        ring.add(ring.power(a, 2), b),
        ring.add(ring.power(b, 2), a),
        ring.sub(one, ring.mul(b, a)),
        ring.add(ring.basis(1, 2), ring.basis(2, 1, 2), ring.scale(-1, one)),
    ]


def check_characteristic_lifts() -> dict:
    """Check the paper's A=C*A0, B=B0 and also the alternative B=B0*C."""
    reports = []
    for prime in (2, 3, 5):
        for exponent in (2, 3):
            modulus = prime ** exponent
            ring = BicyclicAlgebra(modulus)
            residue = BicyclicAlgebra(prime)
            one, a, b = ring.basis(0, 0), ring.basis(0, 1), ring.basis(1, 0)
            perturbations = perturbation_list(ring)
            cases = wrong_left_order_failures = wrong_right_order_failures = 0
            largest_support = 0

            for c in perturbations:
                for d in perturbations:
                    a0 = ring.add(a, ring.scale(prime, c))
                    b0 = ring.add(b, ring.scale(prime, d))
                    error = ring.sub(one, ring.mul(a0, b0))
                    require(
                        residue.clean(error) == {},
                        "characteristic_lifts",
                        "multiplication error does not lie in pR",
                    )
                    require(
                        ring.power(error, exponent) == {},
                        "characteristic_lifts",
                        "nilpotence E^r=0 failed",
                    )
                    correction: Element = {}
                    for index in range(exponent):
                        correction = ring.add(correction, ring.power(error, index))

                    # Primary normalization used in the paper: A=C*A0, B=B0.
                    corrected_a = ring.mul(correction, a0)
                    require(
                        ring.mul(corrected_a, b0) == one,
                        "characteristic_lifts",
                        f"left-normalized AB != 1, p={prime}, r={exponent}",
                    )
                    reverse = ring.mul(b0, corrected_a)
                    require(
                        residue.clean(reverse) == residue.basis(1, 1),
                        "characteristic_lifts",
                        "reverse product changed modulo p",
                    )
                    require(
                        reverse != one,
                        "characteristic_lifts",
                        "reverse defect disappeared",
                    )
                    # Also valid: A=A0, B=B0*C.  Keep this check separate.
                    corrected_b = ring.mul(b0, correction)
                    require(
                        ring.mul(a0, corrected_b) == one,
                        "characteristic_lifts_alternative",
                        "right-normalized AB != 1",
                    )
                    alternative_reverse = ring.mul(corrected_b, a0)
                    require(
                        residue.clean(alternative_reverse) == residue.basis(1, 1),
                        "characteristic_lifts_alternative",
                        "right-normalized reverse product changed modulo p",
                    )
                    require(
                        alternative_reverse != one,
                        "characteristic_lifts_alternative",
                        "right-normalized reverse defect disappeared",
                    )
                    largest_support = max(
                        largest_support,
                        len(corrected_a),
                        len(reverse),
                        len(corrected_b),
                        len(alternative_reverse),
                    )

                    # Negative controls: A0*C and C*B0 are wrong orders in general.
                    wrong_a = ring.mul(a0, correction)
                    if ring.mul(wrong_a, b0) != one:
                        wrong_left_order_failures += 1
                    wrong_b = ring.mul(correction, b0)
                    if ring.mul(a0, wrong_b) != one:
                        wrong_right_order_failures += 1
                    cases += 1

            require(
                wrong_left_order_failures > 0,
                "characteristic_lifts_negative_control",
                f"left-order test was vacuous, p={prime}, r={exponent}",
            )
            require(
                wrong_right_order_failures > 0,
                "characteristic_lifts_negative_control",
                f"right-order test was vacuous, p={prime}, r={exponent}",
            )
            reports.append(
                {
                    "prime": prime,
                    "exponent": exponent,
                    "modulus": modulus,
                    "perturbation_pairs_checked": cases,
                    "checks_per_pair": 8,
                    "wrong_left_order_failures_detected": wrong_left_order_failures,
                    "wrong_right_order_failures_detected": wrong_right_order_failures,
                    "largest_intermediate_support_recorded": largest_support,
                    "status": "passed",
                }
            )

    return {
        "status": "passed",
        "primary_formula_used_in_paper": "E=1-A0*B0; C=sum(E^j,j=0..r-1); A=C*A0; B=B0",
        "alternative_formula_also_checked": "A=A0; B=B0*C",
        "perturbations": "A0=a+p*c and B0=b+p*d, with nine specified choices for each c,d",
        "cases": reports,
    }


def power_two_difference(difference: int) -> Optional[Tuple[int, int]]:
    """Find the unique i,j>=0 with 2^i-2^j=d!=0, or return None.

    The sign decides which exponent is larger.  For d>0, the 2-adic
    valuation is j, and the odd part must have the form 2^(i-j)-1.
    d=0 is excluded because it has infinitely many representations.
    """
    if difference == 0:
        raise ValueError("Zero has infinitely many equal-exponent representations.")
    if difference < 0:
        solution = power_two_difference(-difference)
        return None if solution is None else (solution[1], solution[0])
    low_bit = difference & -difference
    smaller = low_bit.bit_length() - 1
    candidate_power = difference // low_bit + 1
    if candidate_power & (candidate_power - 1):
        return None
    return smaller + candidate_power.bit_length() - 1, smaller


def check_power_two_supports() -> dict:
    maximum_exponent = 12
    powers = [1 << i for i in range(maximum_exponent + 1)]
    brute: dict[int, list[Tuple[int, int]]] = {}
    for i, left in enumerate(powers):
        for j, right in enumerate(powers):
            if i != j:
                brute.setdefault(left - right, []).append((i, j))
    for difference, pairs in brute.items():
        require(len(pairs) == 1, "power_two_uniqueness", f"d={difference}")

    limit = (1 << maximum_exponent) - 1
    difference_cases = 0
    for difference in range(-limit, limit + 1):
        if difference == 0:
            continue
        expected = brute.get(difference, [None])[0]
        require(
            power_two_difference(difference) == expected,
            "power_two_solver",
            f"solver and brute-force list disagree at {difference}",
        )
        difference_cases += 1

    zero_rejected = False
    try:
        power_two_difference(0)
    except ValueError:
        zero_rejected = True
    require(zero_rejected, "power_two_solver", "d=0 was not rejected")

    shift_cases = overlaps = 0
    for shift in range(-8, 9):
        for other_shift in range(-8, 9):
            if shift == other_shift:
                continue
            actual = {shift + power for power in powers}.intersection(
                other_shift + power for power in powers
            )
            # shift+2^i = other_shift+2^j iff 2^i-2^j=other_shift-shift.
            solution = power_two_difference(other_shift - shift)
            predicted = set() if solution is None else {shift + (1 << solution[0])}
            require(len(actual) <= 1, "shifted_supports", "multiple intersections")
            require(actual == predicted, "shifted_supports", "intersection mismatch")
            shift_cases += 1
            overlaps += bool(actual)

    return {
        "status": "passed",
        "maximum_brute_force_exponent": maximum_exponent,
        "difference_interval": [-limit, limit],
        "nonzero_differences_checked": difference_cases,
        "represented_nonzero_differences": len(brute),
        "zero_difference_correctly_rejected": zero_rejected,
        "shift_interval": [-8, 8],
        "ordered_distinct_shift_pairs_checked": shift_cases,
        "pairs_with_one_overlap": overlaps,
        "completeness_note": (
            "For |d|<2^12, any unequal exponent pair representing d has both "
            "exponents at most 12; larger exponents give |d|>=2^12. "
            "The shift differences have absolute value at most 16."
        ),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    default_output = Path(__file__).resolve().parents[1] / "evidence" / "computational_checks.json"
    parser.add_argument("--output", type=Path, default=default_output)
    arguments = parser.parse_args()
    report = {
        "schema_version": 1,
        "status": "running",
        "method": "Exact integer and modular arithmetic; deterministic finite checks; standard library only.",
        "scope_warning": (
            "These are consistency checks, not proofs of the source theorems, "
            "not a construction or word-problem solver for S, and not Lean verification. "
            "The bicyclic monoid algebra used as a test model is not a group algebra."
        ),
        "script": "code/verify_constructions.py",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    exit_code = 0
    try:
        report["normal_forms"] = check_normal_forms()
        report["one_sided_inverse_identities"] = check_one_sided_identities()
        report["characteristic_lifting"] = check_characteristic_lifts()
        report["sparse_support_arithmetic"] = check_power_two_supports()
        report["status"] = "passed"
    except Exception as error:
        report["status"] = "failed"
        report["error"] = {"type": type(error).__name__, "message": str(error)}
        exit_code = 1
    report["assertions_by_category"] = dict(sorted(ASSERTIONS.items()))
    report["total_assertions"] = sum(ASSERTIONS.values())
    arguments.output.parent.mkdir(parents=True, exist_ok=True)
    arguments.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "status": report["status"],
                "total_assertions": report["total_assertions"],
                "report": str(arguments.output),
                **({"error": report["error"]} if "error" in report else {}),
            },
            sort_keys=True,
        )
    )
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
