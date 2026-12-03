"""Exact independent checks of fixed-field contraction by balanced radix.

Local Q(zeta_8) entries are treated as ordinary degree-at-most-three
polynomials. The global polynomial is NOT reduced modulo W^4+1 until after
its integer coefficients have been recovered from one radix evaluation.
The integer contraction uses the separate binary-digit/CRT reference.
Neither reference implements the imported fast contraction algorithm.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from math import lcm, prod
from pathlib import Path

from quantum_reference import ONE, Q8, ZERO, ZETA
from reference_reduction import (
    Network, Tensor, contract_direct, contract_integer_reference, tensor_index,
)


def polynomial_multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def evaluate_polynomial(coefficients, base):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * base + coefficient
    return value


def balanced_decode(value, base, coefficient_count):
    if base < 2 or base % 2:
        raise ValueError("the radix must be a positive even integer")
    coefficients = []
    for _ in range(coefficient_count):
        residue = value % base
        if residue >= base // 2:
            residue -= base
        coefficients.append(residue)
        value = (value - residue) // base
    if value != 0:
        raise AssertionError("nonzero high remainder after bounded-degree decoding")
    return coefficients


def clear_field_denominators(network):
    polynomial_tables = []
    denominator = 1
    maxima = []
    for tensor in network.tensors:
        local_denominator = 1
        for value in tensor.values:
            value = Q8.coerce(value)
            for coefficient in value.c:
                local_denominator = lcm(local_denominator, coefficient.denominator)
        denominator *= local_denominator
        table = []
        for value in tensor.values:
            coefficients = [c * local_denominator for c in Q8.coerce(value).c]
            if any(c.denominator != 1 for c in coefficients):
                raise AssertionError("denominator clearing failed")
            table.append(tuple(int(c) for c in coefficients))
        polynomial_tables.append((tensor.edges, tuple(table)))
        maxima.append(max(1, *(abs(c) for entry in table for c in entry)))
    return polynomial_tables, denominator, maxima


def full_formal_contraction(edge_count, polynomial_tables):
    """Independent direct contraction in Z[W], without field reduction."""
    degree_bound = 3 * len(polynomial_tables)
    total = [0] * (degree_bound + 1)
    for assignment in range(1 << edge_count):
        product = [1]
        for edges, table in polynomial_tables:
            index = sum(((assignment >> edge) & 1) << j
                        for j, edge in enumerate(edges))
            product = polynomial_multiply(product, table[index])
        for j, coefficient in enumerate(product):
            total[j] += coefficient
    return total


def reduce_mod_minimal_polynomial(coefficients):
    reduced = [0] * 4
    for degree, coefficient in enumerate(coefficients):
        reduced[degree % 4] += coefficient * (-1 if (degree // 4) % 2 else 1)
    return Q8(*reduced)


def contract_fixed_field_reference(network):
    network.validate()
    tables, denominator, maxima = clear_field_denominators(network)
    n = len(tables)
    bound = (1 << network.edge_count) * (4 ** n) * prod(maxima)
    base = 1 << (2 * bound).bit_length()  # Strictly greater than twice bound.
    substituted = Network(network.edge_count, tuple(
        Tensor(edges, tuple(evaluate_polynomial(entry, base) for entry in table))
        for edges, table in tables
    ))
    integer_value, integer_stats = contract_integer_reference(substituted)
    degree_bound = 3 * n
    recovered = balanced_decode(integer_value, base, degree_bound + 1)
    formal = full_formal_contraction(network.edge_count, tables)
    if recovered != formal:
        raise AssertionError("balanced decoding differs from full formal polynomial")
    if any(abs(c) > bound or abs(c) * 2 >= base for c in formal):
        raise AssertionError("certified coefficient bound failed")
    if evaluate_polynomial(formal, base) != integer_value:
        raise AssertionError("integer contraction is not P(B)")
    answer = reduce_mod_minimal_polynomial(recovered) / denominator
    direct = Q8.coerce(contract_direct(network))
    if answer != direct:
        raise AssertionError("field evaluation differs from direct exact contraction")
    return answer, {
        "vertices": n,
        "edges": network.edge_count,
        "degree_bound": degree_bound,
        "unreduced_polynomial_degree": max((j for j, c in enumerate(formal) if c), default=-1),
        "coefficient_bound_bits": bound.bit_length(),
        "radix_bits": base.bit_length(),
        "restored_denominator_bits": denominator.bit_length(),
        "integer_evaluation_sign": (integer_value > 0) - (integer_value < 0),
        "integer_evaluation_bits": abs(integer_value).bit_length(),
        "integer_backend_modular_queries": integer_stats["modular_queries"],
        "field_answer_basis_1_z_z2_z3": answer.as_json(),
        "formal_coefficients": formal,
    }


def cases():
    z3 = Q8(0, 0, 0, 1)
    mixed = Q8(Fraction(-3, 5), Fraction(2, 7), Fraction(-1, 11), Fraction(4, 13))
    other = Q8(Fraction(7, 3), Fraction(-5, 2), Fraction(3, 17), Fraction(-2, 19))
    large = Q8(Fraction((1 << 80) + 19, 101),
               Fraction(-((1 << 70) + 3), 103),
               Fraction(11, (1 << 35) + 9), Fraction(-17, 107))
    return [
        ("empty_network", Network(0, ())),
        ("negative_scalar", Network(0, (Tensor((), (Q8(-5, 2, 0, -3),)),))),
        ("zeta_four_unreduced", Network(0, (
            Tensor((), (z3,)), Tensor((), (ZETA,))))),
        ("zeta_nine_unreduced", Network(0, (
            Tensor((), (z3,)), Tensor((), (z3,)), Tensor((), (z3,))))),
        ("one_edge_signed_rationals", Network(1, (
            Tensor((0,), (mixed, other)), Tensor((0,), (other, -mixed))))),
        ("self_loop_diagonal", Network(1, (
            Tensor((0, 0), (mixed, large, other, -other)),))),
        ("parallel_edges", Network(2, (
            Tensor((0, 1), (mixed, other, z3, -ONE)),
            Tensor((0, 1), (other, -ZETA, mixed, Q8(-2, 1, 0, 3)))))),
        ("three_vertex_path", Network(2, (
            Tensor((0,), (mixed, -other)),
            Tensor((0, 1), (ONE, z3, -ZETA, other)),
            Tensor((1,), (other, mixed))))),
        ("formal_zero_by_cancellation", Network(1, (
            Tensor((0,), (ONE, ONE)), Tensor((0,), (mixed, -mixed))))),
        ("field_zero_formal_nonzero", Network(1, (
            Tensor((0,), (z3, ONE)), Tensor((0,), (ZETA, ONE))))),
        ("negative_high_coefficient", Network(1, (
            Tensor((0,), (-z3, Q8(2))), Tensor((0,), (ZETA, -ONE))))),
        ("large_rational_coordinates", Network(2, (
            Tensor((0,), (large, -mixed)),
            Tensor((0, 1), (other, z3, -ONE, mixed)),
            Tensor((1,), (mixed, other))))),
    ]


def run_checks():
    digit_examples = [
        [-7, 7, -7, 7],
        [7, -7, 7, -7],
        [-1, 0, 0, -1],
        [-7, -7, -7, -7],
    ]
    for coefficients in digit_examples:
        value = evaluate_polynomial(coefficients, 16)
        if balanced_decode(value, 16, len(coefficients)) != coefficients:
            raise AssertionError("signed carry/borrow check failed")

    records = []
    for name, network in cases():
        answer, record = contract_fixed_field_reference(network)
        record["name"] = name
        if name == "zeta_four_unreduced":
            if record["formal_coefficients"][4] != 1 or answer != -ONE:
                raise AssertionError("degree-four term was reduced prematurely")
        if name == "zeta_nine_unreduced":
            if record["formal_coefficients"][9] != 1 or answer != ZETA:
                raise AssertionError("degree-nine term was reduced prematurely")
        if name == "field_zero_formal_nonzero":
            if answer != ZERO or record["integer_evaluation_sign"] != 1:
                raise AssertionError("field-zero polynomial should remain nonzero before reduction")
        records.append(record)
    return {
        "status": "passed",
        "field": "Q(zeta_8), minimal polynomial W^4+1",
        "network_cases": len(records),
        "signed_radix_roundtrip_cases": len(digit_examples),
        "negative_integer_evaluations": sum(r["integer_evaluation_sign"] < 0 for r in records),
        "positive_integer_evaluations": sum(r["integer_evaluation_sign"] > 0 for r in records),
        "zero_integer_evaluations": sum(r["integer_evaluation_sign"] == 0 for r in records),
        "cases": records,
        "scope": (
            "Exact finite checks of denominator clearing, one ordinary-polynomial "
            "radix substitution, integer binary-digit/CRT contraction, signed "
            "balanced-radix recovery, and only then reduction modulo W^4+1. "
            "All results are compared to independent direct field arithmetic. "
            "The backend enumerates assignments; no asymptotically fast engine "
            "or formal proof-assistant verification is implemented."
        ),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("fixed_field_checks.json"))
    args = parser.parse_args()
    result = run_checks()
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "status": result["status"], "network_cases": result["network_cases"],
        "signed_radix_roundtrip_cases": result["signed_radix_roundtrip_cases"],
        "output": str(args.output),
    }, sort_keys=True))


if __name__ == "__main__":
    main()

