#!/usr/bin/env python3
"""Exact generic compiler for the polynomial construction in the paper.

This program does not contain a universal single-fold Diophantine polynomial.
It preserves all nonnegative-integer witnesses of the polynomial supplied by
the caller. Universality and uniqueness are mathematical input hypotheses,
not properties that this program attempts to decide.

Only the Python standard library is required.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
from typing import Any


Monomial = tuple[tuple[str, int], ...]
Polynomial = dict[Monomial, int]
SCHEMA = "singlefold-bosonic-compiler-v1"
SELECTOR = "selector"
INDEX = "input_index"


def integer(value: Any, label: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{label} must be an integer, not a boolean or float")
    return value


def const(value: int) -> Polynomial:
    return {(): value} if value else {}


def var(name: str) -> Polynomial:
    return {((name, 1),): 1}


def add(*polynomials: Polynomial) -> Polynomial:
    result: Polynomial = {}
    for polynomial in polynomials:
        for powers, coefficient in polynomial.items():
            result[powers] = result.get(powers, 0) + coefficient
            if not result[powers]:
                del result[powers]
    return result


def scale(polynomial: Polynomial, coefficient: int) -> Polynomial:
    return {powers: value * coefficient for powers, value in polynomial.items()
            if value * coefficient}


def multiply(left: Polynomial, right: Polynomial) -> Polynomial:
    result: Polynomial = {}
    for left_powers, left_coefficient in left.items():
        for right_powers, right_coefficient in right.items():
            powers = dict(left_powers)
            for name, exponent in right_powers:
                powers[name] = powers.get(name, 0) + exponent
            key = tuple(sorted(powers.items()))
            result[key] = result.get(key, 0) + left_coefficient * right_coefficient
            if not result[key]:
                del result[key]
    return result


def square(polynomial: Polynomial) -> Polynomial:
    return multiply(polynomial, polynomial)


def degree(polynomial: Polynomial) -> int:
    return max((sum(exponent for _, exponent in powers) for powers in polynomial),
               default=0)


def support(polynomial: Polynomial) -> set[str]:
    return {name for powers in polynomial for name, _ in powers}


def evaluate(polynomial: Polynomial, values: dict[str, int]) -> int:
    result = 0
    for powers, coefficient in polynomial.items():
        term = coefficient
        for name, exponent in powers:
            term *= values[name] ** exponent
        result += term
    return result


def serialize(polynomial: Polynomial, variables: list[str]) -> list[dict[str, Any]]:
    rows = []
    for powers, coefficient in polynomial.items():
        exponent_map = dict(powers)
        rows.append({"coefficient": coefficient,
                     "powers": [exponent_map.get(name, 0) for name in variables]})
    return sorted(rows, key=lambda row: (sum(row["powers"]), row["powers"]))


def deserialize(rows: list[dict[str, Any]], variables: list[str]) -> Polynomial:
    if not isinstance(rows, list):
        raise ValueError("terms must be a list")
    result: Polynomial = {}
    for index, row in enumerate(rows):
        if not isinstance(row, dict):
            raise ValueError(f"term {index} must be an object")
        coefficient = integer(row.get("coefficient"), "coefficient")
        powers = row.get("powers")
        if not isinstance(powers, list) or len(powers) != len(variables):
            raise ValueError("each powers list must have one entry per variable")
        for exponent in powers:
            integer(exponent, "exponent")
            if exponent < 0:
                raise ValueError("exponents must be nonnegative")
        key = tuple(sorted((name, exponent) for name, exponent
                           in zip(variables, powers) if exponent))
        result = add(result, {key: coefficient})
    return result


def normalize_source(data: dict[str, Any]) -> tuple[dict[str, Any], Polynomial]:
    if not isinstance(data, dict):
        raise ValueError("the source JSON must be an object")
    variables = data.get("variables")
    if not isinstance(variables, list) or not variables or variables[0] != INDEX:
        raise ValueError("variables must start with 'input_index'")
    if any(not isinstance(name, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name)
           for name in variables):
        raise ValueError("variable names must be simple ASCII identifiers")
    if len(set(variables)) != len(variables):
        raise ValueError("variable names must be distinct")
    if any(name == SELECTOR or name.startswith("wire_") for name in variables):
        raise ValueError("'selector' and names beginning with 'wire_' are reserved")
    polynomial = deserialize(data.get("terms"), variables)
    normalized = {
        "variables": variables,
        "terms": serialize(polynomial, variables),
        "description": str(data.get("description", "Caller-supplied polynomial")),
        "universality_verified": False,
    }
    return normalized, polynomial


class Circuit:
    """A DAG of nonnegative addition, multiplication and constant gates."""

    def __init__(self) -> None:
        self.gates: list[dict[str, Any]] = []
        self.cache: dict[tuple[Any, ...], str] = {}

    def gate(self, operation: str, *arguments: Any) -> str:
        if operation in ("add", "multiply"):
            arguments = tuple(sorted(arguments))
        key = (operation, *arguments)
        if key in self.cache:
            return self.cache[key]
        output = f"wire_{len(self.gates):04d}"
        row: dict[str, Any] = {"output": output, "operation": operation}
        if operation == "constant":
            value = integer(arguments[0], "constant gate value")
            if value < 0:
                raise ValueError("circuit constants must be nonnegative")
            row["value"] = value
        else:
            row["inputs"] = list(arguments)
        self.gates.append(row)
        self.cache[key] = output
        return output

    def power(self, name: str, exponent: int) -> str:
        if exponent == 0:
            return self.gate("constant", 1)
        if exponent == 1:
            return name
        half = self.power(name, exponent // 2)
        even = self.gate("multiply", half, half)
        return self.gate("multiply", even, name) if exponent % 2 else even

    def positive_polynomial(self, terms: list[tuple[Monomial, int]]) -> str:
        outputs = []
        for powers, coefficient in terms:
            factors = [self.power(name, exponent) for name, exponent in powers]
            if coefficient != 1 or not factors:
                factors.append(self.gate("constant", coefficient))
            current = factors[0]
            for factor in factors[1:]:
                current = self.gate("multiply", current, factor)
            outputs.append(current)
        if not outputs:
            return self.gate("constant", 0)
        current = outputs[0]
        for output in outputs[1:]:
            current = self.gate("add", current, output)
        return current


def gate_constraint(gate: dict[str, Any]) -> Polynomial:
    output = var(gate["output"])
    operation = gate["operation"]
    if operation == "constant":
        return add(output, const(-gate["value"]))
    left, right = [var(name) for name in gate["inputs"]]
    if operation == "add":
        return add(output, scale(left, -1), scale(right, -1))
    if operation == "multiply":
        return add(output, scale(multiply(left, right), -1))
    raise ValueError(f"unknown gate operation {operation}")


def compile_polynomial(data: dict[str, Any]) -> dict[str, Any]:
    source, polynomial = normalize_source(data)
    circuit = Circuit()
    ordered = sorted(polynomial.items())
    positive_output = circuit.positive_polynomial(
        [(powers, coefficient) for powers, coefficient in ordered if coefficient > 0])
    negative_output = circuit.positive_polynomial(
        [(powers, -coefficient) for powers, coefficient in ordered if coefficient < 0])
    variables = [SELECTOR] + source["variables"] + [gate["output"] for gate in circuit.gates]
    raw_constraints = [gate_constraint(gate) for gate in circuit.gates]
    raw_constraints.append(add(var(positive_output), scale(var(negative_output), -1)))
    b = var(SELECTOR)
    gated_constraints = []
    for constraint in raw_constraints:
        constant = constraint.get((), 0)
        gated_constraints.append(add(constraint, const(-constant), scale(b, constant)))
    defect_constraints = [multiply(b, add(b, const(-1)))] + gated_constraints
    defect_constraints += [multiply(add(const(1), scale(b, -1)), var(name))
                           for name in variables if name != SELECTOR]
    defect = add(*(square(constraint) for constraint in defect_constraints))
    radial = add(const(1), *(var(name) for name in variables))
    hamiltonian = add(b, var(INDEX), multiply(radial, defect))
    locality = max((len(support(constraint) | {name})
                    for constraint in defect_constraints for name in variables), default=0)
    if degree(hamiltonian) > 5 or any(degree(c) > 2 for c in defect_constraints) or locality > 4:
        raise AssertionError("the compiler's degree/locality invariant failed")
    source_bytes = json.dumps(source, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return {
        "schema": SCHEMA,
        "scope": "Generic exact compiler; no universal polynomial or single-fold verification supplied.",
        "source": source,
        "source_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "variables": variables,
        "gates": circuit.gates,
        "final_equality": {"left": positive_output, "right": negative_output},
        "raw_quadratic_constraints": [serialize(c, variables) for c in raw_constraints],
        "defect_constraints": [serialize(c, variables) for c in defect_constraints],
        "expanded_defect": serialize(defect, variables),
        "expanded_hamiltonian": serialize(hamiltonian, variables),
        "certificate": {
            "number_of_modes": len(variables),
            "number_of_gates": len(circuit.gates),
            "number_of_defect_constraints": len(defect_constraints),
            "maximum_constraint_degree": max(map(degree, defect_constraints), default=0),
            "defect_degree": degree(defect),
            "hamiltonian_degree_in_number_operators": degree(hamiltonian),
            "creation_annihilation_degree_upper_bound": 2 * degree(hamiltonian),
            "maximum_constraint_support": max(map(lambda c: len(support(c)), defect_constraints), default=0),
            "maximum_positive_term_support": locality,
            "number_of_positive_decomposition_terms": 2 + len(defect_constraints) * (len(variables) + 1),
            "expanded_hamiltonian_monomials": len(hamiltonian),
            "positive_decomposition": "selector + input_index + sum_c c^2 + sum_n sum_c n*c^2",
            "conditional_properties": "Single-fold representation is required for the paper's exceptional-state count and thermal theorem.",
        },
    }


def complete_circuit(artifact: dict[str, Any], input_values: dict[str, int], selector: int = 1) -> dict[str, int]:
    expected = artifact["source"]["variables"]
    if set(input_values) != set(expected):
        raise ValueError(f"supply exactly the input variables {expected}")
    values = {name: integer(input_values[name], name) for name in expected}
    if any(value < 0 for value in values.values()):
        raise ValueError("occupations must be nonnegative")
    for gate in artifact["gates"]:
        operation = gate["operation"]
        if operation == "constant":
            value = gate["value"]
        else:
            left, right = [values[name] for name in gate["inputs"]]
            value = left + right if operation == "add" else left * right
        values[gate["output"]] = value
    values[SELECTOR] = integer(selector, SELECTOR)
    if selector < 0:
        raise ValueError("selector must be nonnegative")
    return values


def independent_semantic_defect_zero(artifact: dict[str, Any], values: dict[str, int]) -> bool:
    """Branch predicate expressed through gate semantics, not expanded polynomials."""
    b = values[SELECTOR]
    if b == 0:
        return all(values[name] == 0 for name in artifact["variables"])
    if b != 1:
        return False
    for gate in artifact["gates"]:
        if gate["operation"] == "constant":
            required = gate["value"]
        else:
            left, right = [values[name] for name in gate["inputs"]]
            required = left + right if gate["operation"] == "add" else left * right
        if values[gate["output"]] != required:
            return False
    equality = artifact["final_equality"]
    return values[equality["left"]] == values[equality["right"]]


def check_artifact(artifact: dict[str, Any]) -> dict[str, Any]:
    if artifact.get("schema") != SCHEMA:
        raise ValueError("unknown artifact schema")
    rebuilt = compile_polynomial(artifact["source"])
    if artifact != rebuilt:
        raise ValueError("artifact does not match exact recompilation of its embedded source")
    return {"status": "ok", **artifact["certificate"]}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    compile_parser = sub.add_parser("compile", help="compile a sparse integer polynomial JSON")
    compile_parser.add_argument("input", type=Path)
    compile_parser.add_argument("output", type=Path)
    check_parser = sub.add_parser("check", help="check an emitted exact artifact")
    check_parser.add_argument("artifact", type=Path)
    eval_parser = sub.add_parser("complete", help="evaluate a uniquely completed arithmetic circuit")
    eval_parser.add_argument("artifact", type=Path)
    eval_parser.add_argument("values", help="JSON object of original nonnegative input occupations")
    args = parser.parse_args()
    if args.command == "compile":
        artifact = compile_polynomial(json.loads(args.input.read_text()))
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(artifact, indent=2) + "\n")
        print(json.dumps({"output": str(args.output), **artifact["certificate"]}, indent=2))
    elif args.command == "check":
        print(json.dumps(check_artifact(json.loads(args.artifact.read_text())), indent=2))
    else:
        artifact = json.loads(args.artifact.read_text())
        check_artifact(artifact)
        values = complete_circuit(artifact, json.loads(args.values))
        polynomial = deserialize(artifact["expanded_hamiltonian"], artifact["variables"])
        print(json.dumps({"occupations": values,
                          "defect_zero": independent_semantic_defect_zero(artifact, values),
                          "energy": evaluate(polynomial, values)}, indent=2))


if __name__ == "__main__":
    main()
