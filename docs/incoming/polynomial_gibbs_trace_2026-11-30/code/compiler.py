#!/usr/bin/env python3
"""Compile a sparse integer polynomial to the degree-five Gibbs construction.

This is an algebraic compiler.  It does not decide whether the supplied polynomial
represents a c.e. set, has unique witnesses, or represents the halting set.
Requires Python 3.10+ and SymPy >= 1.12.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import re

import sympy as sp


def integer(value: object, label: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{label} must be an integer (not a Boolean)")
    return value


@dataclass(frozen=True)
class Gate:
    output: str
    left: str
    right: str


@dataclass
class Compiled:
    source: dict
    parameter_names: list[str]
    original_names: list[str]
    mode_names: list[str]
    symbols: dict[str, sp.Symbol]
    gates: list[Gate]
    residuals: list[sp.Expr]
    P: sp.Expr
    Q: sp.Expr
    N: sp.Expr
    H: sp.Expr

    def canonical_extension(self, values: dict[str, int]) -> dict[str, int]:
        """Unique values of the auxiliary product gates, without testing zeros."""
        result = dict(values)
        for name in self.parameter_names + ["j", "t"] + self.original_names:
            if name not in result or type(result[name]) is not int or result[name] < 0:
                raise ValueError(f"A nonnegative integer value for {name} is required")
        for gate in self.gates:
            result[gate.output] = result[gate.left] * result[gate.right]
        return result


def compile_polynomial(source: dict) -> Compiled:
    names = source.get("variables")
    if not isinstance(names, list) or not names or names[0] != "e":
        raise ValueError("variables must be a nonempty list beginning with 'e'")
    parameters = source.get("parameters", [])
    if not isinstance(parameters, list):
        raise ValueError("parameters must be a list")
    source_names = parameters + names
    if len(set(source_names)) != len(source_names):
        raise ValueError("variable names must be distinct")
    for name in source_names:
        if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
            raise ValueError("variable names must be simple identifiers")
        if name in {"j", "t", "N", "Q", "H"} or name.startswith("z_"):
            raise ValueError(f"reserved variable name: {name}")
    terms = source.get("terms")
    if not isinstance(terms, list):
        raise ValueError("terms must be a list")
    # Merge repeated exponent vectors.  No expression strings are evaluated.
    merged: dict[tuple[int, ...], int] = {}
    for i, term in enumerate(terms):
        coefficient = integer(term.get("coefficient"), f"coefficient of term {i}")
        powers = term.get("powers")
        if not isinstance(powers, list) or len(powers) != len(source_names):
            raise ValueError(f"term {i} has the wrong exponent-vector length")
        exponents = tuple(integer(p, f"exponent of term {i}") for p in powers)
        if any(p < 0 for p in exponents):
            raise ValueError("exponents must be nonnegative")
        merged[exponents] = merged.get(exponents, 0) + coefficient
    normalized = [(powers, coefficient) for powers, coefficient in sorted(merged.items())
                  if coefficient]
    symbols = {name: sp.Symbol(name, integer=True, nonnegative=True)
               for name in parameters + ["j", "t"] + names}
    j, t, e = (symbols[name] for name in ["j", "t", "e"])
    P = sp.Integer(0)
    gates: list[Gate] = []
    residuals: list[sp.Expr] = [t * (t - 1), t * (j - 3 - 2 * e)]
    residuals += [(1 - t) * symbols[name] for name in names]
    polynomial_output = sp.Integer(0)
    for term_index, (powers, coefficient) in enumerate(normalized):
        monomial = sp.Integer(1)
        factors: list[str] = []
        for name, power in zip(source_names, powers):
            monomial *= symbols[name] ** power
            factors.extend([name] * power)
        last = "t"
        # Keep the FINAL multiplication in the quadratic output residual.
        # Thus a degree-L monomial needs max(0,L-1) auxiliary variables.
        # In particular, t*e is already quadratic and needs no auxiliary.
        for step, name in enumerate(factors[:-1]):
            output = f"z_{term_index}_{step}"
            symbols[output] = sp.Symbol(output, integer=True, nonnegative=True)
            gate = Gate(output, last, name)
            gates.append(gate)
            residuals.append(symbols[output] - symbols[last] * symbols[name])
            last = output
        P += coefficient * monomial
        # A constant contributes c*t; a nonconstant contributes c*last*factor.
        # No signed gate value is introduced in either case.
        terminal = symbols[last] * symbols[factors[-1]] if factors else symbols["t"]
        polynomial_output += coefficient * terminal
    residuals.append(polynomial_output)
    mode_names = ["j", "t"] + names + [gate.output for gate in gates]
    N = sum((symbols[name] for name in mode_names), sp.Integer(0))
    Q = sp.expand(sum((r * r for r in residuals), sp.Integer(0)))
    H = sp.expand(j + (1 + N) * Q)
    return Compiled(source, parameters, names, mode_names, symbols, gates,
                    residuals, sp.expand(P), Q, N, H)


def sparse_expression(expr: sp.Expr, modes: list[sp.Symbol]) -> dict:
    poly = sp.Poly(expr, *modes, domain=sp.ZZ)
    return {
        "degree": int(poly.total_degree()),
        "terms": [{"coefficient": int(coefficient), "powers": list(powers)}
                  for powers, coefficient in poly.terms()],
    }


def write_artifacts(compiled: Compiled, output_dir: Path) -> list[Path]:
    output_dir.mkdir(parents=True, exist_ok=True)
    modes = [compiled.symbols[name] for name in compiled.mode_names]
    polynomial_names = compiled.parameter_names + compiled.mode_names
    polynomial_symbols = [compiled.symbols[name] for name in polynomial_names]
    data = {
        "description": "Mechanical algebraic compilation; semantic properties of P are not checked.",
        "source_name": compiled.source.get("name", "unnamed"),
        "modes": compiled.mode_names,
        "mode_count": len(modes),
        "external_parameters_not_in_N": compiled.parameter_names,
        "polynomial_variable_order": polynomial_names,
        "source_polynomial": str(compiled.P),
        "source_variables": compiled.original_names,
        "gates": [vars(gate) for gate in compiled.gates],
        "quadratic_residuals": [str(r) for r in compiled.residuals],
        "Q": sparse_expression(compiled.Q, polynomial_symbols),
        "H": sparse_expression(compiled.H, polynomial_symbols),
        "N": str(compiled.N),
        "universality_or_single_fold_property_verified": False,
    }
    json_path = output_dir / "compiled.json"
    json_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    lines = [
        "ALGEBRAIC COMPILATION -- SOURCE SEMANTICS NOT VALIDATED",
        "Source: " + compiled.source.get("name", "unnamed"),
        f"P = {compiled.P}",
        "External parameters (not counted in N): " + ", ".join(compiled.parameter_names),
        "Modes: " + ", ".join(compiled.mode_names),
        f"N = {compiled.N}",
        "", "Quadratic residuals:",
    ]
    lines.extend(f"  r{i} = {r}" for i, r in enumerate(compiled.residuals))
    lines += ["", "Q = sum_i r_i^2", f"Expanded Q = {compiled.Q}",
              "", "H = j + (1 + N) Q", f"Expanded H = {compiled.H}",
              "", "Every auxiliary is a nonnegative monomial beginning with t.",
              "Hence it has exactly one value for each choice of original variables."]
    text_path = output_dir / "compiled.txt"
    text_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return [json_path, text_path]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--output-dir", type=Path, default=Path("generated"))
    args = parser.parse_args()
    compiled = compile_polynomial(json.loads(args.source.read_text(encoding="utf-8")))
    paths = write_artifacts(compiled, args.output_dir)
    modes = [compiled.symbols[name]
             for name in compiled.parameter_names + compiled.mode_names]
    print(json.dumps({"files": [str(p) for p in paths], "modes": len(compiled.mode_names),
                      "external_parameters": compiled.parameter_names,
                      "Q_degree": int(sp.Poly(compiled.Q, *modes).total_degree()),
                      "H_degree": int(sp.Poly(compiled.H, *modes).total_degree())}, indent=2))


if __name__ == "__main__":
    main()
