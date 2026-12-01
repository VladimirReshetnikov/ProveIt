#!/usr/bin/env python3
"""Exact compiler for the degree-eight convex-sphere construction.

Requires Python >=3.10 and SymPy. Input is a finite JSON arithmetic circuit,
not executable Python. Rational epsilon is a string such as "1/100".

Example input:
{"inputs":["x"],
 "gates":[{"out":"sq","op":"mul","args":["x","x"]},
          {"out":"answer","op":"sub","args":["sq",2]}],
 "output":"answer","epsilon":"1/100"}

Run: python3 convex_sphere.py example.json --output result.json

The JSON records P, M and the factored formula H=2*M**2*(R**4-1)-P**2.
It also records exact rational certificates for the geometric estimates.
It does not attempt to decide whether the source polynomial has rational zeros.
"""

from __future__ import annotations

import argparse
import json
import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

import sympy as sp


@dataclass
class CompiledSphere:
    source_variables: tuple[sp.Symbol, ...]
    residuals: tuple[sp.Expr, ...]
    sphere_variables: tuple[sp.Symbol, ...]
    homogenized_residuals: tuple[sp.Expr, ...]
    P: sp.Expr
    C: int
    M: int
    epsilon: Fraction

    @property
    def dimension(self) -> int:
        return len(self.sphere_variables)

    @property
    def R(self) -> sp.Expr:
        return sum(v**2 for v in self.sphere_variables)

    @property
    def H(self) -> sp.Expr:
        return 2 * self.M**2 * (self.R**4 - 1) - self.P**2

    def certificate(self) -> dict[str, Any]:
        d = self.dimension
        a = Fraction(self.C**2, self.M**2)
        alpha = 3*a
        b = 64*a*d
        c = 2112*a*d
        c2 = alpha/2 + 3*b + 3*c
        curvature_lower = (2-c)/(2+alpha+b)
        curvature_upper = (2+c)/(2-b)
        checks = {
            "a_le_one_quarter": a <= Fraction(1, 4),
            "gradient_bound_le_one_quarter": b <= Fraction(1, 4),
            "hessian_perturbation_lt_one": c < 1,
            "radial_C2_error_le_epsilon": c2 <= self.epsilon,
            "curvature_lower_ge_one_minus_epsilon":
                curvature_lower >= 1-self.epsilon,
            "curvature_upper_le_one_plus_epsilon":
                curvature_upper <= 1+self.epsilon,
        }
        if not all(checks.values()):
            raise AssertionError("The exact geometric certificate failed")
        return {
            "a": str(a), "alpha": str(alpha), "b": str(b), "c": str(c),
            "radial_C2_error_bound": str(c2),
            "curvature_lower_bound": str(curvature_lower),
            "curvature_upper_bound": str(curvature_upper),
            "checks": checks,
        }

    def to_json(self) -> dict[str, Any]:
        pp = sp.Poly(self.P, *self.sphere_variables, domain=sp.ZZ)
        return {
            "construction": "degree-eight near-round convex algebraic sphere",
            "source_variables_including_free_parameter":
                [str(v) for v in self.source_variables],
            "residuals": [str(r) for r in self.residuals],
            "ambient_dimension": self.dimension,
            "sphere_variables": [str(v) for v in self.sphere_variables],
            "homogenized_residuals": [str(r) for r in self.homogenized_residuals],
            "P": str(self.P),
            "P_terms": [
                {"exponents": list(exponents), "coefficient": int(coefficient)}
                for exponents, coefficient in pp.terms()
            ],
            "coefficient_l1_bound_C": self.C,
            "integer_scale_M": self.M,
            "epsilon": str(self.epsilon),
            "R": str(self.R),
            "H_factored": str(self.H),
            "known_rational_point": [0]*(self.dimension-1)+[1],
            "geometric_certificate": self.certificate(),
            "arithmetic_description":
                "All rational zeros have R=1 and P=0. Besides the north pole, "
                "they correspond by inverse stereographic projection to the "
                "common rational zeros of the residuals, with one free parameter.",
            "limitations": [
                "The compiler does not solve the source rational equation.",
                "The certificate implements bounds proved in the paper.",
                "No smoothness claim is made for the complex hypersurface.",
            ],
        }


def compile_residuals(
    variables: Sequence[sp.Symbol], residuals: Sequence[sp.Expr],
    epsilon: Fraction = Fraction(1, 100),
) -> CompiledSphere:
    """Compile a supplied integral quadratic-residual list, adding a free variable.

    The list may encode any arithmetic circuit. It need not be a regular sequence.
    The variables sequence must contain at least one variable.
    """
    variables = tuple(variables)
    residuals = tuple(sp.expand(r) for r in residuals)
    if not variables or not residuals:
        raise ValueError("Supply at least one source variable and one residual")
    if len(set(variables)) != len(variables):
        raise ValueError("Source variables must be distinct")
    if not (0 < epsilon <= 1):
        raise ValueError("epsilon must be rational and in (0,1]")
    for r in residuals:
        if not r.free_symbols.issubset(set(variables)):
            raise ValueError("Residual contains an undeclared symbol")
        if sp.Poly(r, *variables, domain=sp.ZZ).total_degree() > 2:
            raise ValueError("Residual degree exceeds two")
    free_name = "free_parameter"
    while sp.Symbol(free_name) in variables:
        free_name += "_"
    free = sp.Symbol(free_name)
    all_variables = variables+(free,)
    sphere_variables = tuple(sp.symbols(f"X0:{len(all_variables)+1}"))
    w = 1-sphere_variables[-1]
    homogenized = []
    for r in residuals:
        terms = sp.Poly(r, *all_variables, domain=sp.ZZ).terms()
        rh = 0
        for exponent, coefficient in terms:
            term = coefficient*w**(2-sum(exponent))
            for coordinate, power in zip(sphere_variables[:-1], exponent):
                term *= coordinate**power
            rh += term
        homogenized.append(sp.expand(rh))
    P = sp.expand(sum(rh**2 for rh in homogenized))
    C = max(1, sum(abs(int(c)) for c in sp.Poly(P, *sphere_variables).coeffs()))
    d = len(sphere_variables)
    scale = Fraction(100*C*d, 1)/epsilon
    M = (scale.numerator+scale.denominator-1)//scale.denominator
    result = CompiledSphere(
        all_variables, residuals, sphere_variables, tuple(homogenized),
        P, C, M, epsilon,
    )
    result.certificate()
    return result


def compile_circuit(spec: dict[str, Any]) -> CompiledSphere:
    """Parse a safe JSON circuit, preserving uniquely determined gate values."""
    names = spec.get("inputs")
    if not isinstance(names, list) or not names:
        raise ValueError("inputs must be a nonempty list of distinct names")
    valid_name = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")
    symbols: dict[str, sp.Symbol] = {}
    for name in names:
        if not isinstance(name, str) or not valid_name.fullmatch(name) or name in symbols:
            raise ValueError("Invalid or duplicate input name")
        symbols[name] = sp.Symbol(name)

    def atom(value: Any) -> sp.Expr:
        if isinstance(value, bool):
            raise ValueError("Boolean circuit operands are not integers")
        if isinstance(value, int):
            return sp.Integer(value)
        if isinstance(value, str) and value in symbols:
            return symbols[value]
        raise ValueError(f"Unknown or invalid operand: {value!r}")

    residuals: list[sp.Expr] = []
    gates = spec.get("gates", [])
    if not isinstance(gates, list):
        raise ValueError("gates must be a list")
    for gate in gates:
        name = gate.get("out")
        if not isinstance(name, str) or not valid_name.fullmatch(name) or name in symbols:
            raise ValueError("Invalid or duplicate gate-output name")
        op = gate.get("op")
        args = gate.get("args")
        if not isinstance(args, list):
            raise ValueError("Gate args must be a list")
        if op in ("add", "sub", "mul") and len(args) == 2:
            lhs, rhs = (atom(a) for a in args)
            value = {"add": lambda: lhs+rhs,
                     "sub": lambda: lhs-rhs,
                     "mul": lambda: lhs*rhs}[op]()
        elif op == "const" and len(args) == 1 and isinstance(args[0], int):
            value = atom(args[0])
        else:
            raise ValueError("Supported gates: add/sub/mul with two args, const with one")
        out = sp.Symbol(name)
        symbols[name] = out
        residuals.append(out-value)
    residuals.append(atom(spec["output"]))
    epsilon = Fraction(str(spec.get("epsilon", "1/100")))
    return compile_residuals(tuple(symbols.values()), residuals, epsilon)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON arithmetic circuit")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    spec = json.loads(args.input.read_text(encoding="utf-8"))
    compiled = compile_circuit(spec)
    args.output.write_text(json.dumps(compiled.to_json(), indent=2)+"\n", encoding="utf-8")
    print(f"Created degree-eight sphere in dimension {compiled.dimension}; "
          f"M={compiled.M}; all exact geometric certificates passed.")


if __name__ == "__main__":
    main()
