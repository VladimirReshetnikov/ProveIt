"""Independent exact checks of the quantum compression reduction.

The baseline uses a full state vector of the original circuit. The other
implementations use compressed active wires and a closed doubled tensor
network. All comparisons are exact in Q(zeta_8). These are finite checks,
not implementation or verification of the fast contraction premise.
"""
from __future__ import annotations

import argparse
import json
import random
from fractions import Fraction
from pathlib import Path

from quantum_reference import (
    Gate, ONE, Q8, SQRT2, ZERO, ZETA, adjoint, compress,
    compressed_state_probability, identity, matmul, named_matrix,
    network_checks, network_probability, probability_network,
    contract_qary_reference, paired_network_checks, paired_probability_network,
    state_probability, statevector,
)
from reference_reduction import (
    QNetwork, Tensor as GenericTensor, contract_direct_general,
    graph_cycle_rank, kernelize_degree_two,
)


def check_equal(a, b, label):
    if a != b:
        raise AssertionError(label + ": " + repr(a) + " != " + repr(b))


def random_circuit(rng, n, entanglers):
    gates = []
    one_names = ("H", "T", "Tdg", "S", "X", "Z")
    for j in range(entanglers + 1):
        for _ in range(rng.randrange(2, 18)):
            gates.append(Gate.named(rng.choice(one_names), rng.randrange(n)))
        if j < entanglers:
            a, b = rng.sample(range(n), 2)
            gates.append(Gate.named(rng.choice(("CNOT", "CZ", "SWAP")), a, b))
    return gates


def run_checks():
    rng = random.Random(20261201)
    counts = {"field_checks": 0, "unitarity_checks": 0, "circuits": 0,
              "events": 0, "zero_entangler_circuits": 0,
              "idle_wire_circuits": 0, "normalization_checks": 0,
              "paired_kernel_checks": 0, "zero_rank_scalar_kernels": 0,
              "nonempty_kernels": 0}

    power = ONE
    for _ in range(4):
        power *= ZETA
    check_equal(power, -ONE, "zeta^4")
    check_equal(SQRT2 * SQRT2, Q8(2), "sqrt(2)^2")
    check_equal(ZETA * ZETA.conjugate(), ONE, "root of unity norm")
    counts["field_checks"] += 3
    for _ in range(30):
        x = Q8(*(Fraction(rng.randrange(-9, 10), rng.randrange(1, 8))
                 for _ in range(4)))
        if not x:
            x = ONE
        check_equal(x * x.inverse(), ONE, "field inverse")
        check_equal((x * ZETA).conjugate(), x.conjugate() * ZETA.conjugate(),
                    "conjugation multiplicative")
        counts["field_checks"] += 2
    for name in ("H", "T", "Tdg", "S", "X", "Z", "CNOT", "CZ", "SWAP"):
        u = named_matrix(name)
        check_equal(matmul(adjoint(u), u), identity(len(u)), "unitarity " + name)
        counts["unitarity_checks"] += 1

    circuits = [
        (0, [], "empty circuit"),
        (1, [Gate.named("H", 0), Gate.named("T", 0), Gate.named("H", 0)],
         "irrational zero-entangler probability"),
        (2, [Gate.named("H", 0), Gate.named("CNOT", 0, 1)], "Bell pair"),
        (4, [Gate.named("H", 0), Gate.named("T", 0), Gate.named("H", 1),
             Gate.named("CNOT", 0, 1), Gate.named("H", 2), Gate.named("Tdg", 2),
             Gate.named("H", 2), Gate.named("X", 3)], "two idle wires"),
        (2, [Gate.named(name, 0) for _ in range(50) for name in ("H", "T")]
            + [Gate.named("CNOT", 0, 1)]
            + [Gate.named(name, 1) for _ in range(30) for name in ("Tdg", "H")],
         "long local chains, one entangler"),
        (3, [Gate.named("H", 0), Gate.named("CNOT", 0, 1),
             Gate.named("T", 1), Gate.named("CNOT", 1, 2),
             Gate.named("H", 2), Gate.named("CZ", 2, 0)], "spatial triangle"),
        (2, [Gate.named("H", 0), Gate.named("CNOT", 0, 1),
             Gate.named("T", 1), Gate.named("CNOT", 0, 1),
             Gate.named("H", 1), Gate.named("CZ", 0, 1)], "parallel gate edges"),
        (5, [Gate.named("H", 0)] +
             [Gate.named("CNOT", 0, w) for w in range(1, 5)], "spatial tree"),
        (3, [Gate.named("H", 0), Gate.named("T", 0),
             Gate.named("CNOT", 0, 1), Gate.named("H", 1),
             Gate.named("CNOT", 1, 2), Gate.named("T", 2),
             Gate.named("CZ", 0, 2), Gate.named("H", 0),
             Gate.named("CNOT", 0, 1), Gate.named("Tdg", 1),
             Gate.named("CNOT", 1, 2), Gate.named("H", 2),
             Gate.named("CZ", 0, 2)], "nonempty cycle kernel"),
    ]
    for j in range(32):
        n = rng.randrange(1, 5)
        g = 0 if n == 1 else rng.randrange(4)
        circuits.append((n, random_circuit(rng, n, g), "seeded circuit " + str(j)))

    # Exact rational unitary with coefficient denominators exceeding 200 bits.
    parameter = (1 << 120) + 37
    denominator = 1 + parameter * parameter
    a = Q8(Fraction(1 - parameter * parameter, denominator))
    b = Q8(Fraction(2 * parameter, denominator))
    rotation = ((a, b), (-b, a))
    check_equal(matmul(adjoint(rotation), rotation), identity(2), "large rational unitary")
    counts["unitarity_checks"] += 1
    circuits.append((3, [Gate((0,), rotation, "large-rational-rotation"),
                         Gate.named("CNOT", 0, 1), Gate.named("H", 2),
                         Gate.named("T", 2), Gate.named("H", 2)],
                     "large coefficients and rare postselection"))

    # A longer spatial tree: many local gates, but no independent wiring cycle.
    tree_gates = [Gate.named(name, 0) for _ in range(12) for name in ("H", "T")]
    for w in range(1, 6):
        tree_gates.extend(Gate.named(name, w) for _ in range(4)
                          for name in ("H", "Tdg"))
        tree_gates.append(Gate.named("CNOT", 0, w))
    circuits.append((6, tree_gates, "long spatial tree with local chains"))

    examples = []
    max_original = max_edges = max_active = max_coeff_bits = 0
    for n, gates, label in circuits:
        baseline = statevector(n, gates)
        check_equal(state_probability(baseline, {}), ONE, "normalization: " + label)
        counts["normalization_checks"] += 1
        compressed = compress(n, gates)
        g = sum(len(gate.wires) == 2 for gate in gates)
        check_equal(len(compressed.gates), g, "entangler count")
        max_original = max(max_original, len(gates))
        max_active = max(max_active, len(compressed.active))
        if not g:
            counts["zero_entangler_circuits"] += 1
        if len(compressed.active) < n:
            counts["idle_wire_circuits"] += 1

        events = [{}]
        for w in range(n):
            events.extend(({w: 0}, {w: 1}))
        if n:
            events.append({w: rng.randrange(2) for w in range(n)})
            if n >= 2:
                a, b = rng.sample(range(n), 2)
                events.extend(({a: 0, b: 1}, {a: 1, b: 1}))
        # On selected small circuits verify every full output separately.
        if n <= 2 or label == "two idle wires":
            events.extend({w: (bits >> w) & 1 for w in range(n)}
                          for bits in range(1 << n))
        unique_events = {tuple(sorted(event.items())): event for event in events}
        for event in unique_events.values():
            expected = state_probability(baseline, event)
            active_result = compressed_state_probability(compressed, event)
            network = probability_network(compressed, event)
            network_checks(network)
            actual = network_probability(network)
            paired = paired_probability_network(compressed, event)
            paired_network_checks(paired)
            paired_result = paired.scalar * contract_qary_reference(paired.tensors)
            generic = QNetwork(paired.edges, 4,
                               tuple(GenericTensor(t.scope, t.entries)
                                     for t in paired.tensors))
            check_equal(graph_cycle_rank(generic), paired.cycle_rank,
                        "independent cycle-rank routine: " + label)
            core, scalar, statistics = kernelize_degree_two(generic)
            kernel_result = paired.scalar * scalar * contract_direct_general(core)
            if core.edge_count > 3 * paired.cycle_rank:
                raise AssertionError("core exceeds cycle-rank edge bound")
            if core.tensors:
                counts["nonempty_kernels"] += 1
            if paired.cycle_rank == 0:
                if core.tensors or core.edge_count:
                    raise AssertionError("forest kernel is not scalar")
                counts["zero_rank_scalar_kernels"] += 1
            check_equal(active_result, expected, "active state: " + label)
            check_equal(actual, expected, "doubled network: " + label)
            check_equal(paired_result, expected, "paired network: " + label)
            check_equal(kernel_result, expected, "paired kernel: " + label)
            counts["paired_kernel_checks"] += 1
            if actual.real_sign() < 0 or (ONE - actual).real_sign() < 0:
                raise AssertionError("probability outside [0,1]")
            counts["events"] += 1
            max_edges = max(max_edges, network.edges)
        for gate in compressed.gates:
            for row in gate.matrix:
                for a in row:
                    for c in a.c:
                        max_coeff_bits = max(max_coeff_bits,
                            abs(c.numerator).bit_length(), c.denominator.bit_length())
        counts["circuits"] += 1
        if label in ("irrational zero-entangler probability",
                     "long local chains, one entangler"):
            event = {0: 0}
            examples.append({
                "label": label, "qubits": n, "original_gates": len(gates),
                "entangling_gates": g, "active_qubits": len(compressed.active),
                "probability_wire0_zero_basis_1_z_z2_z3":
                    state_probability(baseline, event).as_json(),
                "network_edges": probability_network(compressed, event).edges,
            })

    p = state_probability(statevector(1, [
        Gate.named("H", 0), Gate.named("T", 0), Gate.named("H", 0)]), {0: 0})
    check_equal(p, Q8(Fraction(1, 2), Fraction(1, 4), 0, Fraction(-1, 4)),
                "H T H probability is (2+sqrt(2))/4")

    rare_circuit = compress(3, circuits[-2][1])
    rare = network_probability(probability_network(rare_circuit, {0: 1}))
    if rare.real_sign() <= 0:
        raise AssertionError("rare conditioning event should have positive probability")
    joint = network_probability(probability_network(rare_circuit, {0: 1, 2: 0}))
    conditional = joint / rare
    check_equal(conditional, p, "exact rare-event conditioning")
    counts["exact_postselection_checks"] = 1

    return {
        "status": "passed",
        "seed": 20261201,
        "arithmetic": "exact rational coefficients in Q(zeta_8)",
        "counts": counts,
        "max_original_gate_count": max_original,
        "max_network_edges": max_edges,
        "max_active_qubits": max_active,
        "max_compressed_coefficient_bit_length": max_coeff_bits,
        "unpaired_reference_network_identity": (
            "Separate ket and bra gate vertices with final measurement tensors: "
            "edges=4G, tensors=2G+a, a<=2G, max_degree<=4. "
            "This is the independent unpaired reference, not the temporal "
            "graph used for the paper's cycle-rank bound."
        ),
        "paired_structural_identity": (
            "vertices=G, edges=2G-a, components=c, cycle_rank=G-a+c, "
            "bond_dimension=4, max_degree<=4; gate occurrences are multigraph edges"
        ),
        "kernel_identity": "q=4 retained before reduction; core edges<=3*cycle_rank",
        "examples": examples,
        "scope": (
            "Finite exact checks of local-chain compression, removal of idle "
            "wires, and doubled projected probability networks against an "
            "independent paired-label network preserving spatial cycle rank and an "
            "independent full state-vector implementation. The network solver "
            "uses elementary variable elimination with exponential worst case. "
            "No fast contraction engine, asymptotic bound, or Lean proof was run."
        ),
    }


def main():
    if not __debug__:
        raise SystemExit("run without Python -O")
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("quantum_checks.json"))
    args = parser.parse_args()
    result = run_checks()
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], **result["counts"],
                      "output": str(args.output)}, sort_keys=True))


if __name__ == "__main__":
    main()

