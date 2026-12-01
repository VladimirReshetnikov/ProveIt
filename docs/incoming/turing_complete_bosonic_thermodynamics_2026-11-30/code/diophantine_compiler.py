#!/usr/bin/env python3
"""Parsimonious quadratic compilation and polynomial oscillator constructions.

This module implements the algebraic transformations in the accompanying paper.
It does not contain a universal single-fold Diophantine polynomial, decide its
existence problem, or compute the noncomputable partition function.

The compiler replaces an integer polynomial P by a finite system of integer
quadratics. Every assignment of the original natural-number inputs has exactly
one extension satisfying the gate equations; the final residual vanishes exactly
when P does. Thus single-foldness, when supplied, is preserved.

Python >= 3.10 and SymPy >= 1.12 are sufficient. JSON inputs are coefficient and
exponent arrays, not executable expression strings.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re
from typing import Any, Mapping, Sequence

import sympy as sp


Operand = sp.Symbol | sp.Integer


def _integer(value: Any, *, nonnegative: bool = False) -> int:
    if isinstance(value, bool) or not isinstance(value, (int, sp.Integer)):
        raise ValueError(f"Expected an exact integer, got {value!r}")
    result = int(value)
    if nonnegative and result < 0:
        raise ValueError(f"Expected a natural number, got {result}")
    return result


def _symbols(names: Sequence[str]) -> tuple[sp.Symbol, ...]:
    if not names or any(not isinstance(n, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", n) for n in names):
        raise ValueError("Use a nonempty list of distinct ordinary identifier names")
    if len(set(names)) != len(names):
        raise ValueError("Variable names must be distinct")
    return tuple(sp.Symbol(n, integer=True, nonnegative=True) for n in names)


def polynomial_record(expression: sp.Expr, variables: Sequence[sp.Symbol]) -> dict[str, Any]:
    """Serialize an integer polynomial without any executable input syntax."""
    poly = sp.Poly(expression, *variables, domain=sp.ZZ)
    return {
        "variables": [str(v) for v in variables],
        "terms": [
            {"coefficient": int(coefficient), "powers": list(powers)}
            for powers, coefficient in poly.terms()
            if coefficient != 0
        ],
        "display": str(sp.expand(expression)),
    }


@dataclass(frozen=True)
class Gate:
    output: sp.Symbol
    operation: str
    left: Operand
    right: Operand

    @property
    def rhs(self) -> sp.Expr:
        return self.left + self.right if self.operation == "add" else self.left * self.right

    @property
    def residual(self) -> sp.Expr:
        return self.output - self.rhs


@dataclass(frozen=True)
class CompiledSystem:
    polynomial: sp.Expr
    input_variables: tuple[sp.Symbol, ...]
    parameters: tuple[sp.Symbol, ...]
    gates: tuple[Gate, ...]
    positive_output: Operand
    negative_output: Operand

    @property
    def auxiliary_variables(self) -> tuple[sp.Symbol, ...]:
        return tuple(g.output for g in self.gates)

    @property
    def all_variables(self) -> tuple[sp.Symbol, ...]:
        return self.input_variables + self.auxiliary_variables

    @property
    def witnesses(self) -> tuple[sp.Symbol, ...]:
        return tuple(v for v in self.input_variables if v not in self.parameters)

    @property
    def gate_residuals(self) -> tuple[sp.Expr, ...]:
        return tuple(g.residual for g in self.gates)

    @property
    def residuals(self) -> tuple[sp.Expr, ...]:
        return self.gate_residuals + (self.positive_output - self.negative_output,)

    def extend(self, inputs: Mapping[str | sp.Symbol, int]) -> dict[sp.Symbol, int]:
        """Evaluate the unique nonnegative extension, whether or not P=0."""
        by_name = {str(k): _integer(v, nonnegative=True) for k, v in inputs.items()}
        expected = {str(v) for v in self.input_variables}
        if set(by_name) != expected:
            raise ValueError(f"Expected exactly the original inputs {sorted(expected)}")
        values = {v: by_name[str(v)] for v in self.input_variables}

        def value(operand: Operand) -> int:
            return int(operand) if isinstance(operand, sp.Integer) else values[operand]

        for gate in self.gates:
            left, right = value(gate.left), value(gate.right)
            values[gate.output] = left + right if gate.operation == "add" else left * right
        return values

    def residual_values(self, values: Mapping[sp.Symbol, int]) -> tuple[int, ...]:
        return tuple(int(q.subs(values)) for q in self.residuals)

    def structural_checks(self) -> dict[str, bool]:
        """Check the finite syntactic invariants behind the uniqueness proof."""
        seen = set(self.input_variables)
        valid = True
        for gate in self.gates:
            operands = (gate.left, gate.right)
            valid &= gate.operation in {"add", "multiply"}
            valid &= gate.output not in seen
            valid &= all(
                (isinstance(a, sp.Integer) and a >= 0) or (isinstance(a, sp.Symbol) and a in seen)
                for a in operands
            )
            valid &= sp.Poly(gate.residual, gate.output).degree() == 1
            valid &= sp.Poly(gate.residual, gate.output).coeff_monomial(gate.output) == 1
            seen.add(gate.output)
        expansions: dict[sp.Symbol, sp.Expr] = {}
        for gate in self.gates:
            expansions[gate.output] = sp.expand(gate.rhs.subs(expansions))
        reconstructed = sp.expand((self.positive_output - self.negative_output).subs(expansions))
        return {
            "acyclic_natural_arithmetic_and_unit_output_coefficient": bool(valid),
            "all_residuals_integer_quadratics": all(
                sp.Poly(q, *self.all_variables, domain=sp.ZZ).total_degree() <= 2
                for q in self.residuals
            ),
            "output_reconstructs_original_polynomial": sp.expand(reconstructed - self.polynomial) == 0,
        }

    def to_dict(self) -> dict[str, Any]:
        return {
            "input_variables": [str(v) for v in self.input_variables],
            "parameters": [str(v) for v in self.parameters],
            "auxiliary_variables": [str(v) for v in self.auxiliary_variables],
            "source": polynomial_record(self.polynomial, self.input_variables),
            "gates": [
                {"output": str(g.output), "operation": g.operation, "left": str(g.left), "right": str(g.right)}
                for g in self.gates
            ],
            "residuals": [polynomial_record(q, self.all_variables) for q in self.residuals],
            "structural_checks": self.structural_checks(),
        }


def compile_polynomial(
    polynomial: sp.Expr,
    variables: Sequence[sp.Symbol],
    *,
    parameters: Sequence[sp.Symbol] = (),
    auxiliary_prefix: str = "a",
) -> CompiledSystem:
    """Split signs and build a deterministic DAG of natural + and * gates.

    Original inputs and all introduced gate outputs range over N={0,1,...}.
    Integer constants are operands; they introduce no nonunique witnesses.
    Constants and identities are folded. Powers use repeated squaring. Equal
    operation/operand pairs share a gate. No single-fold promise is inferred.
    """
    variables = tuple(variables)
    parameters = tuple(parameters)
    if not variables or len(set(variables)) != len(variables):
        raise ValueError("Provide a nonempty ordered list of distinct SymPy symbols")
    if any(not isinstance(v, sp.Symbol) for v in variables):
        raise ValueError("The variables must be SymPy symbols")
    if not set(parameters) <= set(variables):
        raise ValueError("Each parameter must be an original input variable")
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", auxiliary_prefix):
        raise ValueError("Invalid auxiliary-variable prefix")
    poly = sp.Poly(polynomial, *variables, domain=sp.ZZ)
    used_names = {str(v) for v in variables}
    gates: list[Gate] = []
    shared: dict[tuple[str, Operand, Operand], Operand] = {}
    counter = 0

    def gate(operation: str, left: Operand, right: Operand) -> Operand:
        nonlocal counter
        if isinstance(left, sp.Integer) and isinstance(right, sp.Integer):
            return sp.Integer(left + right if operation == "add" else left * right)
        if operation == "add":
            if left == 0:
                return right
            if right == 0:
                return left
        else:
            if left == 0 or right == 0:
                return sp.Integer(0)
            if left == 1:
                return right
            if right == 1:
                return left
        left, right = sorted((left, right), key=sp.default_sort_key)
        key = (operation, left, right)
        if key in shared:
            return shared[key]
        while f"{auxiliary_prefix}{counter}" in used_names:
            counter += 1
        name = f"{auxiliary_prefix}{counter}"
        counter += 1
        used_names.add(name)
        output = sp.Symbol(name, integer=True, nonnegative=True)
        gates.append(Gate(output, operation, left, right))
        shared[key] = output
        return output

    def power(base: Operand, exponent: int) -> Operand:
        result: Operand = sp.Integer(1)
        while exponent:
            if exponent & 1:
                result = gate("multiply", result, base)
            exponent >>= 1
            if exponent:
                base = gate("multiply", base, base)
        return result

    positive: Operand = sp.Integer(0)
    negative: Operand = sp.Integer(0)
    for exponents, coefficient in poly.terms():
        if coefficient == 0:
            continue
        term: Operand = sp.Integer(abs(coefficient))
        for variable, exponent in zip(variables, exponents):
            term = gate("multiply", term, power(variable, exponent))
        if coefficient > 0:
            positive = gate("add", positive, term)
        else:
            negative = gate("add", negative, term)
    return CompiledSystem(poly.as_expr(), variables, parameters, tuple(gates), positive, negative)


def homogenize_quadratic(q: sp.Expr, variables: Sequence[sp.Symbol], b: sp.Symbol) -> sp.Expr:
    """Return b^2 q(z/b), as a polynomial, including at b=0.

    Symbols not listed in variables are external parameters. Degree is measured
    in oscillator variables only. Division by b is never evaluated.
    """
    poly = sp.Poly(q, *variables)
    if poly.total_degree() > 2:
        raise ValueError("The residual must have degree at most two in the homogenized variables")
    return sp.expand(sum(
        coefficient * b ** (2 - sum(exponents))
        * sp.prod(v ** exponent for v, exponent in zip(variables, exponents))
        for exponents, coefficient in poly.terms()
    ))


@dataclass(frozen=True)
class OscillatorModel:
    kind: str
    external_parameters: tuple[sp.Symbol, ...]
    modes: tuple[sp.Symbol, ...]
    selector: sp.Symbol
    residuals: tuple[sp.Expr, ...]
    penalty: sp.Expr
    hamiltonian: sp.Expr
    scale: int

    @property
    def mode_count(self) -> int:
        return len(self.modes)

    @property
    def degrees(self) -> dict[str, int]:
        return {
            "homogeneous_residual_max": max(int(sp.Poly(q, *self.modes).total_degree()) for q in self.residuals),
            "penalty_in_number_operators": int(sp.Poly(self.penalty, *self.modes).total_degree()),
            "hamiltonian_in_number_operators": int(sp.Poly(self.hamiltonian, *self.modes).total_degree()),
            "creation_annihilation_word_length_upper_bound": 2 * int(sp.Poly(self.hamiltonian, *self.modes).total_degree()),
        }

    def to_dict(self) -> dict[str, Any]:
        all_symbols = self.external_parameters + self.modes
        return {
            "kind": self.kind,
            "external_parameters": [str(v) for v in self.external_parameters],
            "modes": [str(v) for v in self.modes],
            "mode_count": self.mode_count,
            "scale": self.scale,
            "degrees": self.degrees,
            "penalty": polynomial_record(self.penalty, all_symbols),
            "hamiltonian": polynomial_record(self.hamiltonian, all_symbols),
        }


def _selector(system: CompiledSystem, name: str) -> sp.Symbol:
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or name in {str(v) for v in system.all_variables}:
        raise ValueError("Choose an unused ordinary identifier for the selector")
    return sp.Symbol(name, integer=True, nonnegative=True)


def _penalty(system: CompiledSystem, z: tuple[sp.Symbol, ...], b: sp.Symbol) -> tuple[tuple[sp.Expr, ...], sp.Expr]:
    homogeneous = tuple(homogenize_quadratic(q, z, b) for q in system.residuals)
    residuals = (b * (b - 1),) + tuple((1 - b) * v for v in z) + homogeneous
    return residuals, sp.expand(sum(q * q for q in residuals))


def fixed_hamiltonian(
    system: CompiledSystem,
    *,
    label: str = "e",
    selector: str = "b",
    external_parameters: Sequence[str] = (),
) -> OscillatorModel:
    """The label e and witness/gate values become oscillator occupations.

    The single-fold property required by the paper is external: for each e,
    at most one tuple of the remaining original occupations must solve P=0,
    for each fixed assignment of any external parameters. The default keeps
    no parameters external. For a universal relation P(a,e,w), an external
    parameter a yields a uniform fixed-mode family, one H_a for every c.e. set.
    """
    labels = [v for v in system.input_variables if str(v) == label]
    if len(labels) != 1:
        raise ValueError("The distinguished label must be an original input variable")
    e = labels[0]
    parameter_by_name = {str(v): v for v in system.parameters}
    if len(set(external_parameters)) != len(external_parameters) or any(n not in parameter_by_name for n in external_parameters):
        raise ValueError("External parameters must be distinct declared parameter names")
    if label in external_parameters:
        raise ValueError("The energy label must remain an oscillator mode")
    external = tuple(parameter_by_name[n] for n in external_parameters)
    b = _selector(system, selector)
    z = tuple(v for v in system.all_variables if v not in external)
    residuals, penalty = _penalty(system, z, b)
    modes = (b,) + z
    scale = 2 * len(modes)
    H = sp.expand(e + b + scale * (1 + b + sum(z)) * penalty)
    return OscillatorModel("fixed", external, modes, b, residuals, penalty, H, scale)


def decision_family(system: CompiledSystem, *, selector: str = "b") -> OscillatorModel:
    """Keep designated parameters external; witness and gate values are modes.

    Gate compilation occurs before parameter specialization, so the number of
    modes and degree bounds stay fixed across the parameter family.
    """
    b = _selector(system, selector)
    z = system.witnesses + system.auxiliary_variables
    if not z:
        raise ValueError("The decision family needs at least one witness or gate mode")
    residuals, penalty = _penalty(system, z, b)
    modes = (b,) + z
    scale = 2 * len(modes)
    D = sp.expand(1 - b + scale * (1 + b + sum(z)) * penalty)
    return OscillatorModel("decision_family", system.parameters, modes, b, residuals, penalty, D, scale)


def read_polynomial_json(path: str | Path) -> CompiledSystem:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if data.get("schema") != "integer-polynomial-v1":
        raise ValueError("Expected schema integer-polynomial-v1")
    variables = _symbols(data["variables"])
    by_name = {str(v): v for v in variables}
    parameter_names = data.get("parameters", [])
    if len(set(parameter_names)) != len(parameter_names) or any(n not in by_name for n in parameter_names):
        raise ValueError("Parameters must be distinct names from variables")
    expression: sp.Expr = sp.Integer(0)
    for term in data["terms"]:
        coefficient = _integer(term["coefficient"])
        powers = [_integer(v, nonnegative=True) for v in term["powers"]]
        if len(powers) != len(variables):
            raise ValueError("Every exponent vector must match the variables list")
        expression += coefficient * sp.prod(v ** k for v, k in zip(variables, powers))
    return compile_polynomial(expression, variables, parameters=[by_name[n] for n in parameter_names])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="integer-polynomial-v1 JSON input")
    parser.add_argument("--fixed-label", default="e", help="label occupation for the fixed Hamiltonian")
    parser.add_argument("--external-parameter", action="append", default=[],
                        help="declared parameter kept external in the fixed model; repeat as needed")
    parser.add_argument("--output", type=Path, help="JSON output; stdout if omitted")
    args = parser.parse_args()
    system = read_polynomial_json(args.input)
    result = {
        "status": "algebraic construction only; single-fold universality is not certified by this program",
        "compiled_system": system.to_dict(),
        "fixed_model": fixed_hamiltonian(system, label=args.fixed_label, external_parameters=args.external_parameter).to_dict(),
        "decision_family": decision_family(system).to_dict(),
    }
    encoded = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded, encoding="utf-8")
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
