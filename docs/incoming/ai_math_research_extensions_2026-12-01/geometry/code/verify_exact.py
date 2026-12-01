#!/usr/bin/env python3
"""Exact symbolic and rational checks for convex_sphere.py.

These are implementation checks, not a formal proof of the paper or of H10(Q).
The elliptic gate's rational-point classification is proved by descent in the
paper; a finite rational search is deliberately not used as a replacement.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import sympy as sp

from convex_sphere import compile_circuit, compile_residuals


def run_checks() -> dict:
    checks: dict[str, bool | int | str] = {}
    R, P, M = sp.symbols("R P M", nonzero=True)
    u = (R-1)/(R+1)
    v = P/(M*(R+1)**2)
    H = 2*M**2*(R**4-1)-P**2
    checks["fractional_linear_gate_identity"] = (
        sp.factor(u**3+u-v**2-H/(M**2*(R+1)**4)) == 0
    )

    x = sp.Symbol("x")
    examples = {
        "unique_point_constant_residual": compile_residuals((x,), (sp.Integer(1),)),
        "unique_point_irrational_root": compile_residuals((x,), (x**2-2,)),
        "infinite_rational_circle": compile_residuals((x,), (x,)),
        "constant_zero": compile_residuals((x,), (sp.Integer(0),)),
    }
    for name, compiled in examples.items():
        coordinates = compiled.sphere_variables
        north = dict(zip(coordinates, [0]*(len(coordinates)-1)+[1]))
        checks[name+"_degree_eight"] = (
            sp.Poly(compiled.H, *coordinates).total_degree() == 8
        )
        checks[name+"_north_zero"] = (compiled.H.subs(north) == 0)
        actual_gradient = [sp.diff(compiled.H, X).subs(north) for X in coordinates]
        expected_gradient = [0]*(len(coordinates)-1)+[16*compiled.M**2]
        checks[name+"_north_gradient"] = actual_gradient == expected_gradient
        checks[name+"_certificate"] = all(compiled.certificate()["checks"].values())

        source = compiled.source_variables
        den = 1+sum(t**2 for t in source)
        stereo = [2*t/den for t in source]+[(den-2)/den]
        subst = dict(zip(coordinates, stereo))
        F = sum(r**2 for r in compiled.residuals)
        checks[name+"_stereographic_identity"] = (
            sp.factor(compiled.P.subs(subst)-16*F/den**4) == 0
        )

    # Nontrivial circuit, uniquely evaluating x^3-x.
    circuit = {
        "inputs": ["x"],
        "gates": [
            {"out": "x2", "op": "mul", "args": ["x", "x"]},
            {"out": "x3", "op": "mul", "args": ["x2", "x"]},
            {"out": "answer", "op": "sub", "args": ["x3", "x"]},
        ],
        "output": "answer", "epsilon": "1/20",
    }
    compiled = compile_circuit(circuit)
    checks["nontrivial_circuit_degree_eight"] = (
        sp.Poly(compiled.H, *compiled.sphere_variables).total_degree() == 8
    )
    checks["nontrivial_circuit_exact_certificate"] = all(
        compiled.certificate()["checks"].values()
    )
    valid_points = 0
    invalid_points = 0
    # These points test the forward construction, not rational unsolvability.
    for value in (-1, 0, 1, 2):
        for free in (Fraction(-2, 3), Fraction(0), Fraction(7, 5)):
            sv = [sp.Rational(value), sp.Rational(value**2), sp.Rational(value**3),
                  sp.Rational(value**3-value), sp.Rational(free.numerator, free.denominator)]
            den = 1+sum(t**2 for t in sv)
            image = [2*t/den for t in sv]+[(den-2)/den]
            H_value = compiled.H.subs(dict(zip(compiled.sphere_variables, image)))
            if value in (-1, 0, 1):
                assert H_value == 0
                valid_points += 1
            else:
                assert H_value != 0
                invalid_points += 1
    checks["nontrivial_circuit_known_root_points"] = valid_points
    checks["nontrivial_circuit_nonroot_rejections"] = invalid_points

    circle = examples["infinite_rational_circle"]
    t = sp.Symbol("t")
    point = (0, 2*t/(1+t**2), (t**2-1)/(1+t**2))
    checks["entire_rational_circle_symbolic"] = (
        sp.factor(circle.H.subs(dict(zip(circle.sphere_variables, point)))) == 0
    )

    # Check the symbolic estimates' final rational arithmetic at demanding scales.
    for eps in (Fraction(1), Fraction(1, 2), Fraction(1, 1000000)):
        example = compile_residuals((x,), (1000*x**2-77*x+23,), eps)
        checks["exact_bounds_epsilon_"+str(eps)] = all(
            example.certificate()["checks"].values()
        )

    booleans = [value for value in checks.values() if isinstance(value, bool)]
    assert all(booleans)
    return {
        "status": "PASS",
        "boolean_checks_passed": len(booleans),
        "checks": checks,
        "scope": "Exact algebraic identities, generated coefficients, explicit examples, "
                 "and the rational arithmetic in the geometric bounds. Not a full "
                 "formalization of the proof and not a verification of upstream H10(Q).",
        "example_certificates": {
            name: {"C": e.C, "M": e.M, "dimension": e.dimension,
                   "certificate": e.certificate()} for name, e in examples.items()
        },
    }


if __name__ == "__main__":
    result = run_checks()
    output = Path(__file__).resolve().parents[1]/"verification_results.json"
    output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"status": result["status"],
                      "boolean_checks_passed": result["boolean_checks_passed"],
                      "output": str(output)}, indent=2))
