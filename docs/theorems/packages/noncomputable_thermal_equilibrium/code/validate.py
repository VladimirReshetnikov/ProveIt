#!/usr/bin/env python3
"""Exact checks of the generic compiler, plus a certified toy thermal interval.

These finite computations validate the compiler and examples. They do not
test undecidability, the assumed single-fold theorem, or a universal polynomial.
"""

from __future__ import annotations

import argparse
from copy import deepcopy
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path
from typing import Any, Iterator

from compile_hamiltonian import (
    INDEX, SELECTOR, add, check_artifact, compile_polynomial, complete_circuit,
    degree, deserialize, evaluate, independent_semantic_defect_zero,
    multiply, normalize_source, square, support, var,
)


HERE = Path(__file__).resolve().parent


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def compositions(total: int, length: int) -> Iterator[tuple[int, ...]]:
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, length - 1):
            yield (first, *rest)


def inspect_example(name: str, occupation_max: int) -> tuple[dict[str, Any], dict[str, Any]]:
    source = json.loads((HERE / "examples" / f"{name}.json").read_text())
    artifact = compile_polynomial(source)
    check_artifact(artifact)
    variables = artifact["variables"]
    hamiltonian = deserialize(artifact["expanded_hamiltonian"], variables)
    defect = deserialize(artifact["expanded_defect"], variables)
    constraints = [deserialize(row, variables) for row in artifact["defect_constraints"]]
    require(degree(hamiltonian) <= 5, "degree-five bound failed")
    require(all(degree(c) <= 2 and len(support(c)) <= 3 for c in constraints),
            "quadratic / three-mode constraint invariant failed")

    # Reconstruct the positive local terms, independently of the compiler's
    # multiplication by one global radial polynomial.
    positive_terms = [var(SELECTOR), var(INDEX)]
    for constraint in constraints:
        constraint_square = square(constraint)
        positive_terms.append(constraint_square)
        for coordinate in variables:
            term = multiply(var(coordinate), constraint_square)
            require(len(support(term)) <= 4, "four-mode positive-term bound failed")
            positive_terms.append(term)
    require(add(*positive_terms) == hamiltonian, "positive decomposition mismatch")

    cases = 0
    semantic_zero_cases = 0
    for occupations in product(range(occupation_max + 1), repeat=len(variables)):
        values = dict(zip(variables, occupations))
        expected_zero = independent_semantic_defect_zero(artifact, values)
        actual_defect = evaluate(defect, values)
        actual_energy = evaluate(hamiltonian, values)
        require((actual_defect == 0) == expected_zero,
                f"branch classification failed: {name}, {values}")
        factored = values[SELECTOR] + values[INDEX] + (1 + sum(occupations)) * sum(
            evaluate(c, values) ** 2 for c in constraints)
        require(actual_energy == factored, "expanded and factored energies disagree")
        require(actual_energy >= 0, "negative integer occupation energy")
        if expected_zero:
            semantic_zero_cases += 1
            if values[SELECTOR] == 0:
                require(actual_energy == 0, "vacuum energy is not zero")
            else:
                require(actual_energy == values[INDEX] + 1, "exceptional energy mismatch")
        else:
            require(actual_energy >= 1 + sum(occupations), "regular radial bound failed")
        cases += 1

    # Complete the arithmetic circuit from original inputs, then compare the
    # final equality with the original input polynomial. This explicitly tests
    # witnesses beyond the low-occupation box used above.
    _, original = normalize_source(source)
    original_variables = source["variables"]
    input_cases = 0
    zero_inputs = 0
    for original_values_tuple in product(range(6), repeat=len(original_variables)):
        original_values = dict(zip(original_variables, original_values_tuple))
        completed = complete_circuit(artifact, original_values)
        equality = artifact["final_equality"]
        original_zero = evaluate(original, original_values) == 0
        require((completed[equality["left"]] == completed[equality["right"]]) == original_zero,
                "circuit did not preserve a source witness")
        raw = artifact["raw_quadratic_constraints"]
        require(all(evaluate(deserialize(row, variables), completed) == 0 for row in raw[:-1]),
                "completed arithmetic circuit violates one of its gates")
        require((evaluate(defect, completed) == 0) == original_zero,
                "completed circuit and gated defect disagree")
        zero_inputs += int(original_zero)
        input_cases += 1

    if name in ("squares", "cubes", "constant_gates"):
        exponent = 2 if name == "squares" else 3
        for x in (0, 1, 2, 17, 100):
            index = 2*x+3 if name == "constant_gates" else x ** exponent
            completed = complete_circuit(artifact, {INDEX: index, "x": x})
            require(evaluate(defect, completed) == 0, "crafted true witness rejected")
            require(evaluate(hamiltonian, completed) == index + 1,
                    "crafted true witness has incorrect exceptional energy")

    if name == "multiple_witnesses":
        completed_states = []
        for x in range(4):
            completed = complete_circuit(artifact, {INDEX: 3, "x": x, "y": 3-x})
            require(evaluate(defect, completed) == 0, "one of four witnesses was lost")
            require(evaluate(hamiltonian, completed) == 4, "multiple-witness energy mismatch")
            completed_states.append(tuple(completed[name] for name in variables))
        require(len(set(completed_states)) == 4, "compiler merged distinct original witnesses")

    return artifact, {
        "example": name,
        "not_universal": True,
        "modes": len(variables),
        "degree_in_number_operators": degree(hamiltonian),
        "max_positive_term_support": artifact["certificate"]["maximum_positive_term_support"],
        "exhaustive_occupation_cases": cases,
        "semantic_zero_cases_in_box": semantic_zero_cases,
        "source_inputs_checked": input_cases,
        "source_zero_inputs_in_box": zero_inputs,
    }


def invalid_input_checks() -> int:
    good = {"variables": [INDEX, "x"], "terms": [{"coefficient": 1, "powers": [1, 0]}]}
    malformed = []
    for coefficient in (True, 1.5, "1"):
        candidate = deepcopy(good)
        candidate["terms"][0]["coefficient"] = coefficient
        malformed.append(candidate)
    for powers in ([-1, 0], [1], [1, True], [1, 0.0]):
        candidate = deepcopy(good)
        candidate["terms"][0]["powers"] = powers
        malformed.append(candidate)
    for variables in (["x", INDEX], [INDEX, INDEX], [INDEX, SELECTOR], [INDEX, "wire_0000"]):
        candidate = deepcopy(good)
        candidate["variables"] = variables
        malformed.append(candidate)
    for candidate in malformed:
        try:
            compile_polynomial(candidate)
        except ValueError:
            pass
        else:
            raise AssertionError("malformed input was accepted")
    cancel = {"variables": [INDEX], "terms": [
        {"coefficient": 3, "powers": [1]}, {"coefficient": -3, "powers": [1]}]}
    _, zero = normalize_source(cancel)
    require(zero == {}, "duplicate terms failed to cancel")
    return len(malformed) + 1


def fraction_record(value: Fraction) -> dict[str, str]:
    with localcontext() as context:
        context.prec = 36
        decimal = str(Decimal(value.numerator) / Decimal(value.denominator))
    return {"numerator": str(value.numerator), "denominator": str(value.denominator),
            "decimal": decimal}


def toy_thermal_certificate(artifact: dict[str, Any]) -> dict[str, Any]:
    """A certified rational interval for the decidable square-index toy model."""
    variables = artifact["variables"]
    hamiltonian = deserialize(artifact["expanded_hamiltonian"], variables)
    defect = deserialize(artifact["expanded_defect"], variables)
    r = len(variables)
    q = Fraction(1, 8)
    occupation_cutoff = 12
    energy_cap = 80
    witness_cutoff = 4
    regular_lower = Fraction(0)
    omitted_large_energy_terms = 0
    enumerated_states = 0
    defect_zero_seen = 0
    for total in range(occupation_cutoff + 1):
        for occupations in compositions(total, r):
            values = dict(zip(variables, occupations))
            enumerated_states += 1
            if evaluate(defect, values) == 0:
                defect_zero_seen += 1
                continue
            energy = evaluate(hamiltonian, values)
            require(energy >= total + 1, "radial bound failed in thermal enumeration")
            if energy <= energy_cap:
                regular_lower += q ** energy
            else:
                omitted_large_energy_terms += 1
    require(enumerated_states == comb(occupation_cutoff + r, r), "shell count mismatch")
    radial_total = q / (1-q) ** r
    radial_prefix = q * sum((Fraction(comb(total+r-1, r-1)) * q**total
                             for total in range(occupation_cutoff+1)), Fraction(0))
    regular_tail_bound = radial_total - radial_prefix
    finite_energy_tail_bound = omitted_large_energy_terms * q ** (energy_cap + 1)
    regular_upper = regular_lower + regular_tail_bound + finite_energy_tail_bound
    exceptional_lower = sum((q ** (x*x+1) for x in range(witness_cutoff+1)), Fraction(0))
    exceptional_tail = q ** ((witness_cutoff+1)**2 + 1) / (1-q)
    lower = 1 + regular_lower + exceptional_lower
    upper = 1 + regular_upper + exceptional_lower + exceptional_tail
    require(lower < upper, "thermal interval is empty")
    require(upper - lower < Fraction(1, 10**7), "toy thermal certificate unexpectedly wide")
    return {
        "scope": "Decidable square-index toy only; this is not the universal partition function.",
        "q": "1/8",
        "beta": "log(8)",
        "number_of_modes": r,
        "total_occupation_cutoff": occupation_cutoff,
        "exact_energy_cap": energy_cap,
        "exceptional_witness_cutoff": witness_cutoff,
        "enumerated_states": enumerated_states,
        "defect_zero_states_seen": defect_zero_seen,
        "omitted_large_energy_terms_inside_cutoff": omitted_large_energy_terms,
        "regular_radial_tail_bound": fraction_record(regular_tail_bound),
        "finite_energy_tail_bound": fraction_record(finite_energy_tail_bound),
        "exceptional_tail_bound": fraction_record(exceptional_tail),
        "partition_lower": fraction_record(lower),
        "partition_upper": fraction_record(upper),
        "interval_width": fraction_record(upper-lower),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-artifacts", action="store_true",
                        help="write the exact example outputs and validation report")
    args = parser.parse_args()
    reports = []
    artifacts = {}
    for name, occupation_max in (("squares", 3), ("cubes", 3),
                                 ("multiple_witnesses", 3), ("constant_gates", 2)):
        artifact, report = inspect_example(name, occupation_max)
        artifacts[name] = artifact
        reports.append(report)
    invalid_count = invalid_input_checks()
    altered = deepcopy(artifacts["squares"])
    altered["expanded_hamiltonian"][0]["coefficient"] += 1
    try:
        check_artifact(altered)
    except ValueError:
        pass
    else:
        raise AssertionError("tampered artifact was accepted")
    thermal = toy_thermal_certificate(artifacts["squares"])
    report = {
        "status": "all checks passed",
        "scope": "Exact finite validation of compiler and toys, not a formal proof or a universal instance.",
        "examples": reports,
        "total_exhaustive_occupation_cases": sum(row["exhaustive_occupation_cases"] for row in reports),
        "total_source_input_cases": sum(row["source_inputs_checked"] for row in reports),
        "malformed_input_and_normalization_checks": invalid_count,
        "tampered_artifact_rejected": True,
        "toy_thermal_enumerated_states": thermal["enumerated_states"],
        "toy_thermal_interval_width": thermal["interval_width"]["decimal"],
    }
    if args.write_artifacts:
        output = HERE / "artifacts"
        output.mkdir(exist_ok=True)
        for name, artifact in artifacts.items():
            (output / f"{name}_compiled.json").write_text(json.dumps(artifact, indent=2) + "\n")
        (output / "toy_thermal_certificate.json").write_text(json.dumps(thermal, indent=2) + "\n")
        (output / "validation_report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
