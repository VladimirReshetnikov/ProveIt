#!/usr/bin/env python3
"""Exact Gaussian-rational tensor contraction through four parsimonious 3-CNFs.

This is the reduction, not an implementation of the assumed subexponential
#3SAT engine.  The included DPLL counter is deliberately a small-instance
independent verifier.  Only Python's standard library is required.

Tensor entries use little-endian Boolean port indexing: entry i is selected
when port j has value (i >> j) & 1.  Every wire is summed over, including
declared wires unused by a tensor.  Identifying input/output ports expresses
a trace.  Fixed boundaries can be represented by unary 0/1 tensors.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm, prod
import argparse
import json
from pathlib import Path
import random


Gaussian = tuple[int, int]


@dataclass(frozen=True)
class Tensor:
    ports: tuple[int, ...]
    entries: tuple[Gaussian, ...]
    denominator_exponent: int = 0
    denominator: int = 1

    def validate(self, num_wires: int) -> None:
        if len(self.entries) != 1 << len(self.ports):
            raise ValueError("A tensor must have 2**arity entries")
        if any(not 0 <= p < num_wires for p in self.ports):
            raise ValueError("Tensor port outside wire range")
        if self.denominator_exponent < 0:
            raise ValueError("Negative dyadic denominator exponent")
        if type(self.denominator) is not int or self.denominator <= 0:
            raise ValueError("The additional denominator must be a positive integer")
        if any(len(z) != 2 or any(type(a) is not int for a in z)
               for z in self.entries):
            raise ValueError("Entries must be pairs of integers")

    @classmethod
    def from_rationals(cls, ports, entries):
        """Clear a common positive denominator in a Gaussian-rational tensor."""
        entries = tuple((Fraction(a), Fraction(b)) for a, b in entries)
        denominator = lcm(*(x.denominator for z in entries for x in z))
        numerators = tuple((int(a * denominator), int(b * denominator)) for a, b in entries)
        return cls(tuple(ports), numerators, denominator=denominator)

    @property
    def total_denominator(self) -> int:
        return self.denominator << self.denominator_exponent


@dataclass(frozen=True)
class Network:
    num_wires: int
    tensors: tuple[Tensor, ...]

    def validate(self) -> None:
        if self.num_wires < 0:
            raise ValueError("Negative wire count")
        for tensor in self.tensors:
            tensor.validate(self.num_wires)

    @property
    def denominator_exponent(self) -> int:
        return sum(t.denominator_exponent for t in self.tensors)

    @property
    def denominator(self) -> int:
        return prod(t.total_denominator for t in self.tensors)


def gaussian_mul(z: Gaussian, w: Gaussian) -> Gaussian:
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def trace_circuit(num_qubits: int, gates) -> Network:
    """Turn local Gaussian-rational matrices into a trace tensor network.

    Each gate is (sites, matrix), with matrix[row_output][column_input]
    a pair of rational real/imaginary parts.  Local site order is little
    endian.  Gates act in the listed order.  Final identity tensors close
    each active wire to its initial segment.
    """
    current = list(range(num_qubits))
    initial = current.copy()
    next_wire = num_qubits
    tensors = []
    for sites, matrix in gates:
        sites = tuple(sites)
        if len(set(sites)) != len(sites) or any(not 0 <= s < num_qubits for s in sites):
            raise ValueError("A gate needs distinct valid sites")
        dimension = 1 << len(sites)
        if len(matrix) != dimension or any(len(row) != dimension for row in matrix):
            raise ValueError("Incorrect local matrix dimension")
        inputs = tuple(current[s] for s in sites)
        outputs = tuple(range(next_wire, next_wire + len(sites)))
        next_wire += len(sites)
        entries = tuple(matrix[out][inp] for out in range(dimension) for inp in range(dimension))
        tensors.append(Tensor.from_rationals(inputs + outputs, entries))
        for site, wire in zip(sites, outputs):
            current[site] = wire
    for before, after in zip(initial, current):
        if before != after:
            tensors.append(Tensor((before, after), ((1, 0), (0, 0), (0, 0), (1, 0))))
    return Network(next_wire, tuple(tensors))


def brute_contract(network: Network) -> tuple[Fraction, Fraction]:
    """Independent direct contraction, exponential only in wire count."""
    network.validate()
    real = imag = 0
    for bits in product((False, True), repeat=network.num_wires):
        value = (1, 0)
        for tensor in network.tensors:
            index = sum(int(bits[w]) << j for j, w in enumerate(tensor.ports))
            value = gaussian_mul(value, tensor.entries[index])
        real += value[0]
        imag += value[1]
    denominator = network.denominator
    return Fraction(real, denominator), Fraction(imag, denominator)


class CircuitCNF:
    """A Boolean circuit with a unique Tseitin extension for every input."""

    def __init__(self) -> None:
        self.names: list[str] = ["unused"]
        self.clauses: list[tuple[int, ...]] = []
        self.definitions: list[tuple[int, str, tuple[int, ...]]] = []
        self.free_variables: list[int] = []
        self._gate_cache: dict[tuple, int] = {}
        self.true = self.variable("constant_true")
        self.clauses.append((self.true,))
        self.definitions.append((self.true, "constant", ()))
        self.false = -self.true

    @property
    def num_variables(self) -> int:
        return len(self.names) - 1

    def variable(self, name: str, free: bool = False) -> int:
        self.names.append(name)
        index = self.num_variables
        if free:
            self.free_variables.append(index)
        return index

    def force(self, literal: int) -> None:
        self.clauses.append((literal,))

    def gate(self, kind: str, a: int, b: int) -> int:
        if kind not in ("and", "or", "xor"):
            raise ValueError(kind)
        a, b = sorted((a, b))
        if kind == "and":
            if a == self.false or b == self.false or a == -b:
                return self.false
            if a == self.true:
                return b
            if b == self.true or a == b:
                return a
        if kind == "or":
            if a == self.true or b == self.true or a == -b:
                return self.true
            if a == self.false:
                return b
            if b == self.false or a == b:
                return a
        if kind == "xor":
            if a == b:
                return self.false
            if a == -b:
                return self.true
            if a == self.false:
                return b
            if b == self.false:
                return a
            if a == self.true:
                return -b
            if b == self.true:
                return -a
        key = kind, a, b
        if key in self._gate_cache:
            return self._gate_cache[key]
        y = self.variable(f"{kind}_{len(self.definitions)}")
        self.definitions.append((y, kind, (a, b)))
        if kind == "and":
            self.clauses.extend(((-a, -b, y), (a, -y), (b, -y)))
        elif kind == "or":
            self.clauses.extend(((a, b, -y), (-a, y), (-b, y)))
        else:
            self.clauses.extend(((a, b, -y), (a, -b, y),
                                 (-a, b, y), (-a, -b, -y)))
        self._gate_cache[key] = y
        return y

    def mux(self, selector: int, when_false: int, when_true: int) -> int:
        if when_false == when_true:
            return when_false
        return self.gate("or", self.gate("and", -selector, when_false),
                         self.gate("and", selector, when_true))

    def lookup(self, inputs: tuple[int, ...], table: tuple[bool, ...]) -> int:
        """A truth table with fixed arity, never a table exponential in B."""
        if len(table) != 1 << len(inputs):
            raise ValueError("Lookup shape")
        if all(table):
            return self.true
        if not any(table):
            return self.false
        half = len(table) // 2
        return self.mux(inputs[-1], self.lookup(inputs[:-1], table[:half]),
                        self.lookup(inputs[:-1], table[half:]))

    def unsigned_less(self, value: tuple[int, ...], limit: tuple[int, ...]) -> int:
        if len(value) != len(limit):
            raise ValueError("Comparator widths differ")
        less, equal = self.false, self.true
        for v, m in zip(reversed(value), reversed(limit)):
            first_less = self.gate("and", equal, self.gate("and", -v, m))
            less = self.gate("or", less, first_less)
            equal = self.gate("and", equal, -self.gate("xor", v, m))
        return less

    def extend(self, free_assignment: dict[int, bool]) -> list[bool]:
        """Construct the unique auxiliary assignment in circuit order."""
        if set(free_assignment) != set(self.free_variables):
            raise ValueError("Exactly the free variables must be specified")
        values = [False] * (self.num_variables + 1)
        for var, value in free_assignment.items():
            values[var] = bool(value)

        def read(lit: int) -> bool:
            return values[abs(lit)] if lit > 0 else not values[-lit]

        for out, kind, inputs in self.definitions:
            if kind == "constant":
                values[out] = True
            elif kind == "and":
                values[out] = read(inputs[0]) and read(inputs[1])
            elif kind == "or":
                values[out] = read(inputs[0]) or read(inputs[1])
            elif kind == "xor":
                values[out] = read(inputs[0]) != read(inputs[1])
        return values


@dataclass
class CompiledNetwork:
    network: Network
    circuit: CircuitCNF
    phase: tuple[int, int]
    magnitude_bits: int

    def clauses(self, phase: int) -> tuple[tuple[int, ...], ...]:
        if phase not in range(4):
            raise ValueError("Phase must be 0,1,2,3")
        units = tuple((bit if (phase >> i) & 1 else -bit,)
                      for i, bit in enumerate(self.phase))
        # Repeated clauses may be removed without changing the number of models.
        return tuple(dict.fromkeys(tuple(self.circuit.clauses) + units))

    def reconstruct(self, counts: tuple[int, int, int, int]) -> tuple[Fraction, Fraction]:
        denominator = self.network.denominator
        return (Fraction(counts[0] - counts[2], denominator),
                Fraction(counts[1] - counts[3], denominator))

    def write_dimacs(self, destination: Path) -> None:
        destination.mkdir(parents=True, exist_ok=True)
        for phase in range(4):
            clauses = self.clauses(phase)
            with (destination / f"phase_{phase}.cnf").open("w") as stream:
                stream.write(f"p cnf {self.circuit.num_variables} {len(clauses)}\n")
                for clause in clauses:
                    stream.write(" ".join(map(str, clause)) + " 0\n")
        manifest = {"num_variables": self.circuit.num_variables,
                    "clause_counts": [len(self.clauses(p)) for p in range(4)],
                    "free_variables": len(self.circuit.free_variables),
                    "denominator_exponent": self.network.denominator_exponent,
                    "denominator": str(self.network.denominator),
                    "reconstruction": "real=(C0-C2)/denominator; imag=(C1-C3)/denominator",
                    "variable_names": self.circuit.names[1:]}
        (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


def compile_network(network: Network) -> CompiledNetwork:
    network.validate()
    circuit = CircuitCNF()
    wires = [circuit.variable(f"wire_{w}", free=True) for w in range(network.num_wires)]
    max_magnitude = max((abs(a) for t in network.tensors
                         for z in t.entries for a in z), default=0)
    width = max(1, max_magnitude.bit_length())
    low, high = circuit.false, circuit.false
    for g, tensor in enumerate(network.tensors):
        selector = circuit.variable(f"tensor_{g}_imag_selector", free=True)
        choice = tuple(circuit.variable(f"tensor_{g}_choice_{j}", free=True)
                       for j in range(width))
        inputs = tuple(wires[p] for p in tensor.ports) + (selector,)
        coefficients = tuple(z[0] for z in tensor.entries) + tuple(z[1] for z in tensor.entries)
        sign = circuit.lookup(inputs, tuple(a < 0 for a in coefficients))
        magnitude = tuple(circuit.lookup(inputs, tuple(bool((abs(a) >> j) & 1)
                                                       for a in coefficients))
                          for j in range(width))
        circuit.force(circuit.unsigned_less(choice, magnitude))
        carry = circuit.gate("and", low, selector)
        high = circuit.gate("xor", circuit.gate("xor", high, sign), carry)
        low = circuit.gate("xor", low, selector)
    return CompiledNetwork(network, circuit, (low, high), width)


def satisfies(clauses: tuple[tuple[int, ...], ...], values: list[bool]) -> bool:
    return all(any(values[abs(lit)] == (lit > 0) for lit in clause) for clause in clauses)


def dpll_count(clauses: tuple[tuple[int, ...], ...], num_variables: int) -> int:
    """Independent exhaustive exact CNF counter, for verification only."""
    def canonical(cnf):
        rows = []
        for clause in cnf:
            row = frozenset(clause)
            if any(-lit in row for lit in row):
                continue
            rows.append(tuple(sorted(row)))
        return tuple(sorted(set(rows)))

    def restrict(cnf, literal):
        return canonical(tuple(lit for lit in row if lit != -literal)
                         for row in cnf if literal not in row)

    @lru_cache(maxsize=None)
    def solve(cnf, remaining):
        while cnf:
            if () in cnf:
                return 0
            units = [row[0] for row in cnf if len(row) == 1]
            if not units:
                break
            cnf = restrict(cnf, units[0])
            remaining -= 1
        if not cnf:
            return 1 << remaining
        var = min(abs(lit) for row in cnf for lit in row)
        return solve(restrict(cnf, var), remaining - 1) + solve(restrict(cnf, -var), remaining - 1)

    return solve(canonical(clauses), num_variables)


def test_reduction(seed: int = 20261201, trials: int = 16) -> dict:
    rng = random.Random(seed)
    networks = [
        Network(0, ()),
        Network(2, ()),  # unused wires contribute exactly four
        Network(0, (Tensor((), ((-2, 3),), 2),)),
        Network(1, (Tensor((0,), ((0, 0), (-1, -2)), 1),)),
        Network(1, (Tensor((0, 0), ((1, 1), (7, -5), (-3, 4), (2, -1)), 2),)),
        Network(1, (Tensor.from_rationals((0,), ((Fraction(1, 3), Fraction(-2, 5)),
                                                (Fraction(-3, 7), Fraction(1, 2)))),)),
        Network(2, (Tensor((0, 1), ((1, 0), (0, 1), (-1, 0), (0, -1))),
                    Tensor((1, 0), ((2, -1), (0, 2), (-1, 1), (1, 0)), 1))),
    ]
    # A positive Hermitian Gaussian-rational gate followed by its exact
    # rational inverse.  Its trace must be 2.  The inverse is not dyadic.
    positive = (((2, 0), (0, 1)), ((0, -1), (2, 0)))
    inverse = (((Fraction(2, 3), 0), (0, Fraction(-1, 3))),
               ((0, Fraction(1, 3)), (Fraction(2, 3), 0)))
    physical_network = trace_circuit(1, (((0,), positive), ((0,), inverse)))
    assert brute_contract(physical_network) == (2, 0)
    networks.append(physical_network)
    for _ in range(trials):
        n = rng.randrange(1, 4)
        tensors = []
        for _ in range(rng.randrange(1, 4)):
            arity = rng.randrange(0, min(n, 2) + 1)
            ports = tuple(rng.sample(range(n), arity))
            entries = tuple((rng.randrange(-2, 3), rng.randrange(-2, 3))
                            for _ in range(1 << arity))
            tensors.append(Tensor(ports, entries, rng.randrange(0, 3)))
        networks.append(Network(n, tuple(tensors)))

    records = []
    for index, network in enumerate(networks):
        compiled = compile_network(network)
        assert all(len(c) <= 3 for phase in range(4) for c in compiled.clauses(phase))
        counts = tuple(dpll_count(compiled.clauses(phase), compiled.circuit.num_variables)
                       for phase in range(4))
        actual = compiled.reconstruct(counts)
        expected = brute_contract(network)
        assert actual == expected, (index, actual, expected, counts)

        # An independent check of the unique circuit extension on all free inputs.
        witnessed = [0, 0, 0, 0]
        for bits in product((False, True), repeat=len(compiled.circuit.free_variables)):
            values = compiled.circuit.extend(dict(zip(compiled.circuit.free_variables, bits)))
            for phase in range(4):
                witnessed[phase] += satisfies(compiled.clauses(phase), values)
        assert tuple(witnessed) == counts, (index, witnessed, counts)
        records.append({"case": index, "wires": network.num_wires,
                        "tensors": len(network.tensors),
                        "cnf_variables": compiled.circuit.num_variables,
                        "clauses": len(compiled.clauses(0)),
                        "free_inputs": len(compiled.circuit.free_variables),
                        "phase_counts": counts,
                        "contraction": [str(x) for x in actual]})
    return {"status": "PASS", "seed": seed, "cases": len(records),
            "checks": ["all clauses have width at most three",
                       "independent DPLL model counts reconstruct direct tensor contraction",
                       "all free assignments have the constructed unique circuit extension",
                       "DPLL counts equal enumeration of those extensions"],
            "records": records}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--demo-dir", type=Path)
    args = parser.parse_args()
    if args.test:
        report = test_reduction()
        if args.report:
            args.report.write_text(json.dumps(report, indent=2) + "\n")
        print(json.dumps({k: v for k, v in report.items() if k != "records"}, indent=2))
    if args.demo_dir:
        network = Network(2, (
            Tensor((0, 1), ((1, 0), (1, 1), (1, -1), (2, 0)), 1),
            Tensor((1, 0), ((2, 0), (-1, 0), (0, 1), (1, 0)), 2),
        ))
        compiled = compile_network(network)
        compiled.write_dimacs(args.demo_dir)
        counts = tuple(dpll_count(compiled.clauses(p), compiled.circuit.num_variables) for p in range(4))
        print(json.dumps({"demo_counts": counts,
                          "demo_value": [str(x) for x in compiled.reconstruct(counts)]}, indent=2))


if __name__ == "__main__":
    main()
