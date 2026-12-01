#!/usr/bin/env python3
"""Deterministic independent checks of the exact arithmetic reduction."""

from fractions import Fraction
from math import comb, lcm
import json
from pathlib import Path
import random
import time

from reference_reduction import (
    Network, QNetwork, Tensor, contract_direct, contract_integer_reference,
    contract_rational_reference, generalized_crt_pair,
    lifted_contraction_reference, polynomial_value_mod, kernelize_degree_two,
    contract_direct_general, graph_cycle_rank,
)


def run_tests() -> dict:
    started = time.monotonic()
    rng = random.Random(20261201)
    cases = []

    # Check the exact elementary arithmetic used in the modulus-size argument.
    for size in range(2, 101):
        modulus = lcm(*range(1, size + 1))
        for k in range(size + 1):
            assert modulus % comb(size, k) == 0
        assert modulus * (size + 1) >= 1 << size

    # Deliberately overlapping moduli; test positive and negative target values.
    for expected in [-111, -1, 0, 1, 123456789]:
        residue, modulus = 0, 1
        for next_modulus in range(2, 45):
            residue, modulus = generalized_crt_pair(
                residue, modulus, expected % next_modulus, next_modulus
            )
            assert residue == expected % modulus
    try:
        generalized_crt_pair(0, 6, 1, 4)
        raise AssertionError("incompatible residues were accepted")
    except ValueError:
        pass

    def check_integer(name: str, network: Network) -> None:
        expected = contract_direct(network)
        actual, stats = contract_integer_reference(network)
        assert actual == expected, (name, actual, expected)
        core, scalar, kernel_stats = kernelize_degree_two(network)
        assert scalar * contract_direct_general(core) == expected, name
        stats["kernelization"] = kernel_stats
        cases.append({"name": name, "passed": True,
                      "answer_bits": abs(int(actual)).bit_length(),
                      "statistics": stats})

    check_integer("negative answer", Network(1, (
        Tensor((0,), (2, -3)), Tensor((0,), (4, 5)),
    )))
    check_integer("exact cancellation", Network(1, (
        Tensor((0,), (7, -7)), Tensor((0,), (11, 11)),
    )))
    check_integer("isolated scalar factor", Network(1, (
        Tensor((0,), (2, 3)), Tensor((0,), (4, -1)), Tensor((), (-17,)),
    )))
    check_integer("isolated zero", Network(1, (
        Tensor((0,), (2, 3)), Tensor((0,), (4, -1)), Tensor((), (0,)),
    )))
    check_integer("empty network", Network(0, ()))
    check_integer("scalar-only network", Network(0, (
        Tensor((), (-13,)), Tensor((), (19,)),
    )))
    check_integer("explicit self loop", Network(1, (
        Tensor((0, 0), (2, 3, 5, 7)),
    )))
    check_integer("two parallel edges become a self loop", Network(2, (
        Tensor((0, 1), (2, -3, 5, 7)), Tensor((1, 0), (11, 13, -17, 19)),
    )))

    for trial in range(36):
        vertex_count = rng.randrange(2, 6)
        edge_count = rng.randrange(1, 7)
        ports = [[] for _ in range(vertex_count)]
        for edge in range(edge_count):
            left, right = rng.sample(range(vertex_count), 2)
            ports[left].append(edge)
            ports[right].append(edge)
        tensors = tuple(Tensor(tuple(edges), tuple(
            rng.randrange(-9, 10) for _ in range(1 << len(edges))
        )) for edges in ports)
        check_integer(f"random integer network {trial:02d}", Network(edge_count, tensors))

    # Arithmetic precision far exceeds the three-edge structural parameter.
    huge = (1 << 512) + (1 << 191) + 117
    wide = Network(3, (
        Tensor((0, 1), (huge, -huge + 3, 17, -(1 << 377))),
        Tensor((1, 2), (-29, huge + 5, -(1 << 255), 31)),
        Tensor((2, 0), (37, -41, huge - 7, 43)),
    ))
    check_integer("512-bit signed weights with three edges", wide)

    rational = Network(3, (
        Tensor((0, 1), (Fraction(2, 3), Fraction(-5, 7), Fraction(11, 13), 0)),
        Tensor((1, 2), (Fraction(-17, 19), Fraction(23, 29), 2, Fraction(3, 5))),
        Tensor((2, 0), (Fraction(31, 37), Fraction(-41, 43), Fraction(1, 47), 7)),
        Tensor((), (Fraction(-53, 59),)),
    ))
    expected = contract_direct(rational)
    actual, stats = contract_rational_reference(rational)
    assert actual == expected
    core, scalar, kernel_stats = kernelize_degree_two(rational)
    assert scalar * contract_direct_general(core) == expected
    stats["kernelization"] = kernel_stats
    cases.append({"name": "rational denominators and isolated scalar", "passed": True,
                  "answer": str(actual), "statistics": stats})

    # Independently verify lifted polynomial coefficients without coefficient
    # reduction, for several moduli including composites and prime powers.
    lift_network = Network(2, (
        Tensor((0,), (-3, 19)),
        Tensor((0, 1), (5, -7, 23, 29)),
        Tensor((1,), (31, -37)),
    ))
    for modulus in [2, 3, 4, 6, 8, 9, 12, 16, 25, 31, 64]:
        coefficients, query = lifted_contraction_reference(lift_network, modulus)
        expected_coefficients = [0] * query["truncation_length"]
        for assignment in range(4):
            term = [1]
            for tensor in lift_network.tensors:
                index = sum(((assignment >> edge) & 1) << j
                            for j, edge in enumerate(tensor.edges))
                value = int(tensor.values[index]) % modulus
                digits = [(value >> j) & 1 for j in range(query["digit_count"])]
                product = [0] * (len(term) + len(digits) - 1)
                for i, a in enumerate(term):
                    for j, b in enumerate(digits):
                        product[i + j] += a * b
                term = product
            for i, coefficient in enumerate(term):
                expected_coefficients[i] += coefficient
        assert coefficients == expected_coefficients
        assert polynomial_value_mod(coefficients, 2, modulus) == contract_direct(lift_network) % modulus

    kernel_cases = []
    # Long paths reduce to a scalar without enumerating 2**100 assignments.
    path_tensors = [Tensor((0,), (1, 1))]
    path_tensors += [Tensor((edge - 1, edge), (1, 0, 0, 1)) for edge in range(1, 100)]
    path_tensors += [Tensor((99,), (1, 1))]
    long_path = Network(100, tuple(path_tensors))
    core, scalar, stats = kernelize_degree_two(long_path)
    assert core.edge_count == 0 and scalar == 2 and graph_cycle_rank(long_path) == 0
    kernel_cases.append({"name": "100-edge equality path", "statistics": stats})

    q4_cases = [
        ("q4 cycle", QNetwork(3, 4, (
            Tensor((0, 1), tuple(rng.randrange(-3, 4) for _ in range(16))),
            Tensor((1, 2), tuple(rng.randrange(-3, 4) for _ in range(16))),
            Tensor((2, 0), tuple(rng.randrange(-3, 4) for _ in range(16))),
        ))),
        ("q4 self loop", QNetwork(1, 4, (Tensor((0, 0), tuple(range(16))),))),
        ("q4 three parallel edges core", QNetwork(3, 4, (
            Tensor((0, 1, 2), tuple(rng.randrange(-3, 4) for _ in range(64))),
            Tensor((2, 1, 0), tuple(rng.randrange(-3, 4) for _ in range(64))),
        ))),
    ]
    for name, network in q4_cases:
        core, scalar, stats = kernelize_degree_two(network)
        assert scalar * contract_direct_general(core) == contract_direct_general(network), name
        kernel_cases.append({"name": name, "statistics": stats})

    return {
        "status": "passed",
        "seed": 20261201,
        "backend": "exhaustive enumeration reference; no speed claim",
        "integer_and_rational_network_cases": len(cases),
        "independent_lift_moduli_checked": 11,
        "LCM_binomial_sizes_checked": 99,
        "incompatible_CRT_rejection_checked": True,
        "kernel_checks_on_all_network_cases": True,
        "additional_constant_dimension_kernel_cases": kernel_cases,
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "cases": cases,
    }


if __name__ == "__main__":
    result = run_tests()
    output = Path(__file__).with_name("reference_test_results.json")
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items() if key != "cases"}, indent=2))
