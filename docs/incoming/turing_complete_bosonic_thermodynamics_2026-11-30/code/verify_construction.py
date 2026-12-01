#!/usr/bin/env python3
"""Reproduce symbolic identities, bounded toy enumerations, and rational bounds.

These checks validate the finite algebraic construction and examples. They are
not a proof of the universal single-fold theorem or of infinite undecidability.
The accompanying paper supplies the proofs and states its external assumption.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
import json
import math
from pathlib import Path
import platform

import sympy as sp

from diophantine_compiler import (
    compile_polynomial,
    decision_family,
    fixed_hamiltonian,
    homogenize_quadratic,
    read_polynomial_json,
)


HERE = Path(__file__).resolve().parent


def require(condition: bool, description: str) -> None:
    if not condition:
        raise AssertionError(description)


def rational_string(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def check_compiler() -> dict:
    square = read_polynomial_json(HERE / "examples/square_relation.json")
    signed = read_polynomial_json(HERE / "examples/signed_relation.json")
    e, x = sp.symbols("e x", integer=True, nonnegative=True)
    high_degree = compile_polynomial(x**7 + 3*e*x**3 - 5*x - e**2 + 2, (e, x), parameters=(e,))
    systems = {"square": square, "signed": signed, "degree_seven": high_degree}
    summaries = {}
    for name, system in systems.items():
        structural = system.structural_checks()
        require(all(structural.values()), f"Structural compiler invariants failed: {name}")
        assignments = 0
        polynomial_zeros = 0
        for original in product(range(5), repeat=len(system.input_variables)):
            values = system.extend(dict(zip(system.input_variables, original)))
            residuals = system.residual_values(values)
            require(all(v == 0 for v in residuals[:-1]), f"Gate evaluation failed: {name}")
            source_value = int(system.polynomial.subs(values))
            require(residuals[-1] == source_value, f"Output equality failed: {name}")
            require(all(v >= 0 for v in values.values()), f"Negative auxiliary witness: {name}")
            assignments += 1
            polynomial_zeros += source_value == 0
        fixed = fixed_hamiltonian(system)
        family = decision_family(system)
        for model in (fixed, family):
            require(model.degrees["penalty_in_number_operators"] <= 4, f"Penalty degree failed: {name}")
            require(model.degrees["hamiltonian_in_number_operators"] <= 5, f"Hamiltonian degree failed: {name}")
        b = fixed.selector
        require(all(sp.expand(homogenize_quadratic(q, system.all_variables, b).subs(b, 1)-q) == 0
                    for q in system.residuals), f"Homogenization failed: {name}")
        summaries[name] = {
            "source_polynomial": str(system.polynomial),
            "source_total_degree": int(sp.Poly(system.polynomial, *system.input_variables).total_degree()),
            "gates": len(system.gates),
            "residuals": len(system.residuals),
            "structural_checks": structural,
            "natural_input_assignments_checked": assignments,
            "source_zeros_in_checked_box": polynomial_zeros,
            "fixed_modes": fixed.mode_count,
            "fixed_degrees": fixed.degrees,
            "family_modes": family.mode_count,
            "family_degrees": family.degrees,
        }

    # Exhaustive uniqueness check for the one-gate square example. The auxiliary
    # interval contains every forced gate value x^2 for the original test box.
    se, sx = square.input_variables
    aux = square.auxiliary_variables[0]
    full_solution_counts = {}
    for ev, xv in product(range(4), repeat=2):
        gate_solutions, full_solutions = [], []
        for av in range(10):
            values = {se: ev, sx: xv, aux: av}
            residuals = square.residual_values(values)
            if all(v == 0 for v in residuals[:-1]):
                gate_solutions.append(av)
            if all(v == 0 for v in residuals):
                full_solutions.append(av)
        require(gate_solutions == [xv*xv], "The square gate has a nonunique or missing extension")
        require(len(full_solutions) == int(ev == xv*xv), "Square-system root count mismatch")
        full_solution_counts[f"e={ev},x={xv}"] = len(full_solutions)
    summaries["exhaustive_auxiliary_uniqueness"] = {
        "original_box": {"e": [0, 3], "x": [0, 3]},
        "auxiliary_box": {str(aux): [0, 9]},
        "original_assignments": 16,
        "full_solution_counts": full_solution_counts,
        "status": "one gate extension for every original assignment; full equations equivalent to x^2=e",
    }
    # A uniform fixed-mode family: the set index a remains external while e is
    # an oscillator occupation. This is a decidable toy relation, not universality.
    a = sp.Symbol("a", integer=True, nonnegative=True)
    indexed = compile_polynomial(x**2-a-e, (a,e,x), parameters=(a,e))
    indexed_model = fixed_hamiltonian(indexed, external_parameters=("a",))
    require(indexed_model.external_parameters == (a,), "The set index did not remain external")
    require(a not in indexed_model.modes and e in indexed_model.modes, "Wrong indexed-family modes")
    require(indexed_model.degrees["hamiltonian_in_number_operators"] <= 5, "Indexed-family degree bound failed")
    indexed_checks = 0
    for av, ev, xv in product(range(3), range(5), range(4)):
        values = indexed.extend({a:av,e:ev,x:xv})
        values[indexed_model.selector] = 1
        penalty = int(indexed_model.penalty.subs(values))
        require((penalty == 0) == (xv*xv == av+ev), "Indexed-family selector relation failed")
        indexed_checks += 1
    summaries["external_set_index"] = {
        "source_polynomial": "x^2-a-e",
        "external_parameters": ["a"],
        "modes": [str(v) for v in indexed_model.modes],
        "assignments_checked": indexed_checks,
        "degrees": indexed_model.degrees,
    }
    return summaries


def check_models() -> dict:
    system = read_polynomial_json(HERE / "examples/square_relation.json")
    model = fixed_hamiltonian(system)
    # Ordering is (b,e,x,a0). The a0 range contains every square for x<=2.
    ranges = [range(3), range(6), range(3), range(10)]
    T = sp.lambdify(model.modes, model.penalty, modules="math")
    H = sp.lambdify(model.modes, model.hamiltonian, modules="math")
    zero_penalty_configurations = []
    zero_energy_configurations = []
    positive_minimum = None
    checked = 0
    background = 0
    for occupations in product(*ranges):
        penalty = int(T(*occupations))
        energy = int(H(*occupations))
        require(penalty >= 0 and energy >= 0, "Negative fixed-model penalty/energy")
        if penalty == 0:
            zero_penalty_configurations.append(list(occupations))
            require(energy == occupations[0]+occupations[1], "Incorrect encoded energy")
        else:
            require(energy >= model.scale*(1+sum(occupations)), "Fixed background confinement inequality failed")
            background += 1
        if energy == 0:
            zero_energy_configurations.append(list(occupations))
        else:
            positive_minimum = energy if positive_minimum is None else min(energy, positive_minimum)
        checked += 1
    expected = [[0, 0, 0, 0], [1, 0, 0, 0], [1, 1, 1, 1], [1, 4, 2, 4]]
    require(zero_penalty_configurations == expected, "Unexpected selector zeros in square example")
    require(zero_energy_configurations == [[0, 0, 0, 0]], "The toy vacuum is not unique")
    require(positive_minimum == 1, "The square example should have gap exactly one")

    family = decision_family(system)
    pe = family.external_parameters[0]
    family_cases = []
    for ev in range(6):
        fT = sp.lambdify(family.modes, family.penalty.subs(pe, ev), modules="math")
        fD = sp.lambdify(family.modes, family.hamiltonian.subs(pe, ev), modules="math")
        zero_states, minima = [], []
        nchecked = 0
        for occupations in product(range(3), range(3), range(10)):
            penalty, energy = int(fT(*occupations)), int(fD(*occupations))
            require(energy >= 0, "Negative decision-family energy")
            if penalty == 0:
                zero_states.append(list(occupations))
            else:
                b, *w = occupations
                lower = 1 + 2*family.mode_count + (2*family.mode_count-1)*b + 2*family.mode_count*sum(w)
                require(energy >= lower >= 3, "Decision-family nonroot bound failed")
            minima.append(energy)
            nchecked += 1
        is_square = math.isqrt(ev)**2 == ev
        require(min(minima) == (0 if is_square else 1), "Toy decision ground energy mismatch")
        require(len(zero_states) == 1+int(is_square), "Toy selector should have vacuum and at most one witness")
        family_cases.append({"parameter": ev, "is_square": is_square, "minimum_in_box": min(minima),
                             "zero_penalty_configurations": zero_states, "configurations_checked": nchecked})

    # Hand-reduced square relation, without compiler gate variables, is a smaller
    # independent example of exactly the same homogenization and confinement.
    b, e, x = sp.symbols("b e x", integer=True, nonnegative=True)
    direct_T = (b*(b-1))**2 + ((1-b)*e)**2 + ((1-b)*x)**2 + (b*e-x*x)**2
    direct_H = e+b+6*(1+b+e+x)*direct_T
    direct_zeros = []
    dT = sp.lambdify((b, e, x), direct_T, modules="math")
    dH = sp.lambdify((b, e, x), direct_H, modules="math")
    for point in product(range(3), range(10), range(4)):
        tv, hv = int(dT(*point)), int(dH(*point))
        if tv == 0:
            direct_zeros.append(list(point))
            require(hv == point[0]+point[1], "Direct toy encoding failed")
        else:
            require(hv >= 6*(1+sum(point)), "Direct toy confinement failed")
    require(direct_zeros == [[0,0,0], [1,0,0], [1,1,1], [1,4,2], [1,9,3]], "Direct toy zero set mismatch")
    require(sp.Poly(direct_T, b,e,x).total_degree() == 4, "Direct toy T degree mismatch")
    require(sp.Poly(direct_H, b,e,x).total_degree() == 5, "Direct toy H degree mismatch")
    return {
        "fixed_compiled_square": {
            "mode_order": [str(v) for v in model.modes],
            "configurations_checked": checked,
            "background_configurations_checked": background,
            "zero_penalty_configurations": zero_penalty_configurations,
            "zero_energy_configurations": zero_energy_configurations,
            "minimum_positive_energy_in_box": positive_minimum,
        },
        "decision_family_compiled_square": family_cases,
        "direct_three_mode_square": {
            "mode_order": ["b", "e", "x"],
            "configurations_checked": 120,
            "penalty": str(direct_T),
            "hamiltonian": str(direct_H),
            "zero_penalty_configurations": direct_zeros,
            "penalty_degree": 4,
            "hamiltonian_degree": 5,
        },
    }


def check_rational_bounds() -> dict:
    # e^2>7 follows from a finite initial sum of its positive Taylor series.
    exp_two_lower = sum((Fraction(2)**k)/math.factorial(k) for k in range(6))
    require(exp_two_lower > 7, "The positive Taylor lower bound must establish e^2>7")
    # For the Taylor tail starting at k=4, each successive ratio is <=1/20.
    x = Fraction(1,4)
    exp_quarter_upper = sum(x**k/math.factorial(k) for k in range(4)) + (x**4/math.factorial(4))/(1-Fraction(1,20))
    require(exp_quarter_upper < Fraction(4,3), "The rational Taylor envelope must establish exp(1/4)<4/3")
    u = Fraction(1,7)
    require(2*u*u < 1, "Uniform mode-count majorization precondition failed")
    envelope = u + u**3/(1-u)
    require(envelope == Fraction(43,294) < Fraction(1,6), "No-solution thermal envelope failed")
    perturbed_upper = Fraction(4,3)*envelope
    require(perturbed_upper < Fraction(1,4), "Perturbed no-solution threshold failed")
    require(1/exp_quarter_upper > Fraction(3,4), "Perturbed solution threshold failed")
    perturbation_radius = Fraction(1,8)
    require(1-2*perturbation_radius == Fraction(3,4), "Perturbed gap bound failed")
    dimension_checks = []
    for s in range(1,17):
        background = u**(2*s+1)/((1-u**(2*s-1))*(1-u**(2*s))**(s-1))
        require(background <= u**3/(1-u), "Mode-count envelope failed in a checked dimension")
        dimension_checks.append(s)
    return {
        "inverse_temperature": 2,
        "exp_two_strict_lower_bound": rational_string(exp_two_lower),
        "exp_quarter_strict_upper_bound": rational_string(exp_quarter_upper),
        "u_upper_bound": "1/7",
        "no_solution_partition_upper_bound": rational_string(envelope),
        "coarser_no_solution_bound": "1/6",
        "perturbation_operator_norm_bound": "1/8",
        "perturbed_gap_lower_bound": "3/4",
        "perturbed_no_solution_partition_upper_bound": rational_string(perturbed_upper),
        "decision_thresholds": {"no_solution_strictly_less_than": "1/4", "solution_strictly_greater_than": "3/4"},
        "mode_counts_numerically_checked_with_exact_rationals": dimension_checks,
        "uniform_dimension_argument": "For 0<u<=1/7 and s>=1, 1-u^(2s-1)>=1-u and u^2<=1-u^(2s). Raising the latter inequality to s-1 proves the displayed background envelope for every s.",
        "operator_perturbation_argument": "The passage from ||V||<=1/8 to eigenvalue shifts, the gap bound, and multiplicative heat-trace bounds is the min-max argument in the paper; finite arithmetic checks do not prove that operator theorem.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE/"verification_results.json")
    args = parser.parse_args()
    result = {
        "status": "PASS",
        "scope": "symbolic compiler identities, finite toy enumerations, and exact rational inequalities only",
        "not_claimed": [
            "verification of the repository's universal single-fold theorem",
            "an explicit coefficient list for a universal polynomial",
            "a finite numerical proof of undecidability or a computation of a noncomputable partition function",
        ],
        "environment": {"python": platform.python_version(), "sympy": sp.__version__},
        "compiler": check_compiler(),
        "models": check_models(),
        "rational_thermal_and_perturbation_bounds": check_rational_bounds(),
    }
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(f"PASS: compiler identities, toy models, and rational bounds. Results: {args.output}")


if __name__ == "__main__":
    main()
