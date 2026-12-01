#!/usr/bin/env python3
"""Exact, finite checks of the degree-five compiler and toy partition sums.

These checks test the compiler and displayed identities.  They are not a
formal proof of the paper's infinitary or noncomputability conclusions.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import comb, isqrt
from pathlib import Path
import platform

import sympy as sp

from compiler import Compiled, compile_polynomial, write_artifacts
from positive_sum_decoder import demo


HERE = Path(__file__).resolve().parent
GENERATED = HERE / "generated"


def polynomial_degree(expr: sp.Expr, c: Compiled) -> int:
    return int(sp.Poly(expr, *[c.symbols[n] for n in c.parameter_names + c.mode_names]).total_degree())


def identity_checks(c: Compiled) -> dict:
    source_poly = sp.Poly(c.P, *[c.symbols[n] for n in c.parameter_names + c.original_names])
    expected_gates = sum(max(0, sum(powers) - 1)
                         for powers, coefficient in source_poly.terms() if coefficient)
    assert len(c.gates) == expected_gates
    # Symbolically eliminate every auxiliary using its UNIQUE product value.
    substitutions: dict[sp.Symbol, sp.Expr] = {}
    for gate in c.gates:
        left = substitutions.get(c.symbols[gate.left], c.symbols[gate.left])
        right = substitutions.get(c.symbols[gate.right], c.symbols[gate.right])
        substitutions[c.symbols[gate.output]] = sp.expand(left * right)
    final = sp.expand(c.residuals[-1].subs(substitutions, simultaneous=True))
    assert sp.expand(final - c.symbols["t"] * c.P) == 0
    assert polynomial_degree(c.Q, c) <= 4
    assert polynomial_degree(c.H, c) <= 5
    assert all(polynomial_degree(r, c) <= 2 for r in c.residuals)
    assert sp.expand(c.H - c.symbols["j"] - (1 + c.N) * c.Q) == 0
    assert not any(c.symbols[p] in c.N.free_symbols for p in c.parameter_names)
    zero = {c.symbols[n]: 0 for n in c.mode_names if n != "j"}
    # This identity holds symbolically in j AND all external parameters.
    assert sp.expand(c.Q.subs(zero)) == 0
    assert sp.expand(c.H.subs(zero) - c.symbols["j"]) == 0
    return {"mode_count": len(c.mode_names), "external_parameters": c.parameter_names,
            "auxiliary_count": len(c.gates),
            "auxiliary_count_matches_sum_max_0_L_minus_1": True,
            "source_degree": int(sp.Poly(c.P, *[c.symbols[n]
                                     for n in c.parameter_names + c.original_names]).total_degree()),
            "Q_joint_degree": polynomial_degree(c.Q, c),
            "H_joint_degree": polynomial_degree(c.H, c),
            "all_residuals_quadratic": True,
            "eliminated_output_is_t_times_P": True,
            "baseline_identity_holds_for_all_parameters": True,
            "external_parameters_excluded_from_N": True}


def numeric_evaluator(c: Compiled):
    ordered = c.parameter_names + c.mode_names
    return sp.lambdify([c.symbols[n] for n in ordered],
                      [c.Q, c.H] + c.residuals, modules="math", cse=True)


def exhaustive_square_check(c: Compiled) -> dict:
    assert c.original_names == ["e", "x"] and not c.parameter_names
    assert len(c.mode_names) == 5 and len(c.gates) == 1
    j, t, e, x = [c.symbols[name] for name in ["j", "t", "e", "x"]]
    z = c.symbols[c.gates[0].output]
    # Independently transcribe the paper's five-variable formula.
    displayed_Q = (t * (t - 1)) ** 2 + (t * (j - 3 - 2 * e)) ** 2 + (t * e - z * x) ** 2
    displayed_Q += ((1 - t) * e) ** 2 + ((1 - t) * x) ** 2 + (z - t * x) ** 2
    assert sp.expand(c.Q - displayed_Q) == 0
    evaluate = numeric_evaluator(c)
    # All auxiliary choices are independently enumerated: this catches spurious
    # roots caused by an incorrectly wired multiplication chain.
    ranges = [range(13), range(3), range(5), range(3)] + [range(5)] * len(c.gates)
    total = zeros = nonzeros = 0
    regularizers = [(0, 1), (1, 8), (1, 1), (4, 1)]
    zero_records = []
    for point in product(*ranges):
        values = dict(zip(c.mode_names, point))
        qvalue, hvalue, *residuals = evaluate(*point)
        N = sum(point)
        total += 1
        assert type(qvalue) is int and type(hvalue) is int
        assert qvalue == sum(r * r for r in residuals)
        assert hvalue == values["j"] + (1 + N) * qvalue
        assert hvalue >= 0
        assert (hvalue == 0) == (N == 0)
        if qvalue:
            nonzeros += 1
            assert hvalue >= N + 1
        else:
            zeros += 1
            baseline = values["t"] == 0 and values["e"] == values["x"] == 0
            exception = (values["t"] == 1 and values["e"] == values["x"] ** 2
                         and values["j"] == 3 + 2 * values["e"])
            assert baseline or exception
            extension = c.canonical_extension({n: values[n] for n in ["j", "t", "e", "x"]})
            assert all(values[n] == extension[n] for n in c.mode_names)
            assert hvalue == values["j"]
            zero_records.append(values)
        if N:
            for numerator, denominator in regularizers:
                assert denominator * hvalue + numerator * N >= denominator + numerator
    assert zeros == 16   # 13 baseline states, plus squares 0,1,4.
    # Check the converse on canonical extensions well outside the auxiliary box.
    canonical_points = 0
    for j, t, e, x in product(range(21), range(4), range(7), range(6)):
        ext = c.canonical_extension({"j": j, "t": t, "e": e, "x": x})
        qvalue, _, *_ = evaluate(*[ext[n] for n in c.mode_names])
        expected = (t == 0 and e == x == 0) or (t == 1 and j == 3 + 2 * e and e == x * x)
        assert (qvalue == 0) == expected
        canonical_points += 1
    exceptions = []
    for k in range(7):
        ext = c.canonical_extension({"j": 3 + 2 * k * k, "t": 1, "e": k * k, "x": k})
        qvalue, hvalue, *_ = evaluate(*[ext[n] for n in c.mode_names])
        assert qvalue == 0 and hvalue == 3 + 2 * k * k
        exceptions.append({"square_root": k, "index_e": k * k,
                           "energy": hvalue, "total_occupation": sum(ext[n] for n in c.mode_names)})
    anchor = c.canonical_extension({"j": 1, "t": 0, "e": 0, "x": 0})
    assert evaluate(*[anchor[n] for n in c.mode_names])[1] == 1
    return {"independently_enumerated_states": total, "zero_states": zeros,
            "five_variable_Q_matches_paper_formula": True,
            "nonzero_Q_states": nonzeros, "canonical_extension_states": canonical_points,
            "spurious_roots_found": 0, "all_bounded_roots_have_unique_auxiliaries": True,
            "off_zero_coercivity_checked": True, "vacuum_and_gap_anchors_checked": True,
            "regularized_gap_lower_bounds_checked_at": [str(Fraction(*r)) for r in regularizers],
            "first_seven_exceptional_states": exceptions,
            "bounded_zero_states": zero_records}


def parameter_check(c: Compiled) -> dict:
    assert len(c.mode_names) == 5 and len(c.gates) == 1
    evaluate = numeric_evaluator(c)
    count = 0
    for a, j, t, e, x in product(range(4), range(12), range(3), range(7), range(4)):
        values = {"a": a, "j": j, "t": t, "e": e, "x": x}
        ext = c.canonical_extension(values)
        qvalue, hvalue, *_ = evaluate(*[ext[n] for n in c.parameter_names + c.mode_names])
        expected = (t == 0 and e == x == 0) or (t == 1 and j == 3 + 2 * e and e == a + x * x)
        assert (qvalue == 0) == expected
        if qvalue:
            assert hvalue >= 1 + sum(ext[n] for n in c.mode_names)
        count += 1
    return {"canonical_states_checked": count, "external_values": [0, 1, 2, 3],
            "zero_set_is_baseline_or_e_equals_a_plus_x_squared": True}


def compositions(total: int, dimension: int):
    if dimension == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for tail in compositions(total - first, dimension - 1):
                yield (first,) + tail


def dyadic_sum(histogram: Counter[int]) -> Fraction:
    if not histogram:
        return Fraction(0)
    exponent = max(histogram)
    numerator = sum(count << (exponent - energy) for energy, count in histogram.items())
    return Fraction(numerator, 1 << exponent)


def dyadic_record(value: Fraction) -> dict:
    denominator = value.denominator
    assert denominator & (denominator - 1) == 0
    return {"numerator_hex": hex(value.numerator),
            "denominator_power_of_two": denominator.bit_length() - 1}


def outward_interval(lo: Fraction, hi: Fraction, bits: int = 24) -> dict:
    scale = 1 << bits
    lower = Fraction((lo.numerator * scale) // lo.denominator, scale)
    upper = Fraction(-((-hi.numerator * scale) // hi.denominator), scale)
    return {"lower": str(lower), "upper": str(upper),
            "lower_decimal": float(lower), "upper_decimal": float(upper),
            "rounding": f"outward to multiples of 2^-{bits}"}


def geometric_N_tail(dimension: int, cutoff: int, q: Fraction) -> Fraction:
    total = 1 / (1 - q) ** dimension
    prefix = sum((comb(n + dimension - 1, dimension - 1) * q ** n
                  for n in range(cutoff + 1)), Fraction(0))
    return total - prefix


def partition_check(c: Compiled, cutoff: int = 12) -> dict:
    assert not c.parameter_names
    evaluate = numeric_evaluator(c)
    all_energies: Counter[int] = Counter()
    remainder_energies: Counter[int] = Counter()
    baseline_energies: Counter[int] = Counter()
    exceptional_energies: Counter[int] = Counter()
    count = 0
    for N in range(cutoff + 1):
        for point in compositions(N, len(c.mode_names)):
            qvalue, hvalue, *_ = evaluate(*point)
            all_energies[hvalue] += 1
            if qvalue:
                remainder_energies[hvalue] += 1
            elif point[1] == 0:
                baseline_energies[hvalue] += 1
            else:
                exceptional_energies[hvalue] += 1
            count += 1
    assert count == comb(cutoff + len(c.mode_names), len(c.mode_names))
    trace = dyadic_sum(all_energies)
    remainder = dyadic_sum(remainder_energies)
    baseline = dyadic_sum(baseline_energies)
    exceptional = dyadic_sum(exceptional_energies)
    q = Fraction(1, 2)                 # beta = log(2), hence every weight is exact.
    assert baseline == sum((q ** j for j in range(cutoff + 1)), Fraction(0))
    assert trace == remainder + baseline + exceptional
    assert exceptional_energies == Counter({3: 1, 5: 1})
    remainder_tail = q * geometric_N_tail(len(c.mode_names), cutoff, q)
    square_prefix_end = 5
    square_series = sum((q ** (3 + 2 * k * k) for k in range(square_prefix_end + 1)), Fraction(0))
    square_tail = q ** (3 + 2 * (square_prefix_end + 1) ** 2) / (1 - q * q)
    lower = 1 / (1 - q) + remainder + square_series
    upper = lower + remainder_tail + square_tail
    # Store the exact large dyadic values without decimal-integer size limits.
    exact = {"beta": "log(2)", "occupation_cutoff": cutoff,
             "trace_on_N_le_cutoff": dyadic_record(trace),
             "R_on_N_le_cutoff": dyadic_record(remainder),
             "baseline_on_N_le_cutoff": str(baseline),
             "exceptions_on_N_le_cutoff": str(exceptional),
             "R_tail_upper_bound": str(remainder_tail),
             "square_series_prefix": str(square_series),
             "square_series_tail_upper_bound": str(square_tail)}
    exact_path = GENERATED / "exact_dyadic_sums.json"
    exact_path.write_text(json.dumps(exact, indent=2) + "\n", encoding="utf-8")
    target = Fraction(1, 1 << 20)
    certificate_cutoff = cutoff
    while q * geometric_N_tail(len(c.mode_names), certificate_cutoff, q) > target:
        certificate_cutoff += 1
    return {"beta": "log(2)", "q": "1/2", "occupation_cutoff": cutoff,
            "enumerated_states": count, "largest_energy_evaluated": max(all_energies),
            "exact_truncated_partition_decomposition": True,
            "included_exceptional_energies": sorted(exceptional_energies),
            "truncated_R_interval": outward_interval(remainder, remainder),
            "certified_R_tail_upper_bound": str(remainder_tail),
            "certified_full_TOY_partition_interval": outward_interval(lower, upper),
            "tail_certificate_cutoff_for_error_2^-20": certificate_cutoff,
            "states_required_at_that_cutoff_not_enumerated": comb(certificate_cutoff + len(c.mode_names), len(c.mode_names)),
            "exact_dyadics_file": str(exact_path.relative_to(HERE)),
            "warning": "Only the decidable square example is computed; no noncomputable partition function is numerically evaluated."}


def main() -> None:
    GENERATED.mkdir(exist_ok=True)
    square = compile_polynomial(json.loads((HERE / "example_square.json").read_text()))
    parameterized = compile_polynomial(json.loads((HERE / "example_parameterized.json").read_text()))
    # A source of degree eight verifies that degree reduction is not an artifact
    # of the degree-two demonstration polynomial.  Its semantics are not used.
    high_degree = compile_polynomial({"name": "degree-eight algebra test", "variables": ["e", "x"],
        "terms": [{"coefficient": 1, "powers": [3, 5]},
                  {"coefficient": -2, "powers": [1, 2]},
                  {"coefficient": 7, "powers": [0, 0]},
                  {"coefficient": 3, "powers": [1, 2]},
                  {"coefficient": -3, "powers": [1, 2]}]})
    write_artifacts(square, GENERATED / "square")
    write_artifacts(parameterized, GENERATED / "parameterized")
    report = {"status": "PASS", "python": platform.python_version(), "sympy": sp.__version__,
              "square_symbolic": identity_checks(square),
              "parameterized_symbolic": identity_checks(parameterized),
              "degree_eight_symbolic": identity_checks(high_degree),
              "square_exhaustive": exhaustive_square_check(square),
              "parameterized_numeric": parameter_check(parameterized),
              "exact_partition_checks": partition_check(square),
              "positive_sum_decoder": demo(),
              "scope": "Finite exact algebra, compiler consistency and demonstrations. Not an end-to-end Lean verification or an explicit universal halting polynomial."}
    report["input_sha256"] = {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                              for name in ["compiler.py", "verify.py", "positive_sum_decoder.py",
                                           "example_square.json", "example_parameterized.json"]}
    report_path = HERE / "verification_results.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"],
                      "square_exhaustive_states": report["square_exhaustive"]["independently_enumerated_states"],
                      "canonical_square_states": report["square_exhaustive"]["canonical_extension_states"],
                      "parameterized_states": report["parameterized_numeric"]["canonical_states_checked"],
                      "partition_states": report["exact_partition_checks"]["enumerated_states"],
                      "decoder_queries": len(report["positive_sum_decoder"]["queries"]),
                      "report": str(report_path)}, indent=2))


if __name__ == "__main__":
    main()
