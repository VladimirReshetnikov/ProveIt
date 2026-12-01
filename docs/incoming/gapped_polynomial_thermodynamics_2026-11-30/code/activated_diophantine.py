"""Executable activated-circuit construction used in the accompanying paper.

This module uses only Python's standard library.  It does NOT contain the
existential universal single-fold polynomial.  Given any explicit integer
polynomial P(a, x_0, ..., x_(m-1)), it produces the paper's quadratic constraints
and exact nonnegative integer Hamiltonian values.  The correctness of the
compiler is independent of whether its input polynomial has single-fold fibers.

Sparse polynomial input: a dictionary from exponent tuples to integer
coefficients.  Exponents are ordered (a, x_0, ..., x_(m-1)).
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from math import isqrt
from typing import Iterable, Mapping, Sequence


ZERO = "__zero__"


@dataclass(frozen=True)
class Gate:
    output: str
    operation: str
    inputs: tuple[str, ...] = ()
    constant: int = 0


class ActivatedCircuit:
    """Compile P into Q and H=2(1+||z||^2)Q+(a+2s)^2+r^2.

    z is ordered (a,s,x_0,...,x_(m-1),g_0,...).  Every coordinate, including
    selector s, ranges over the nonnegative integers.  The quadratic residuals
    enforce s in {0,1}, canonical dormancy at s=0, activated circuit equations,
    and equality of the positive and negative output polynomials.
    """

    def __init__(self, terms: Mapping[tuple[int, ...], int], witnesses: int):
        if not isinstance(witnesses, int) or witnesses < 1:
            raise ValueError("witnesses must be a positive integer")
        self.witnesses = witnesses
        self.inputs = ("a",) + tuple(f"x{i}" for i in range(witnesses))
        normalized: dict[tuple[int, ...], int] = {}
        for powers, coefficient in terms.items():
            if len(powers) != witnesses + 1:
                raise ValueError("each exponent tuple must describe a and every witness")
            if any(not isinstance(p, int) or p < 0 for p in powers):
                raise ValueError("exponents must be nonnegative integers")
            if not isinstance(coefficient, int):
                raise ValueError("coefficients must be integers")
            if coefficient:
                normalized[tuple(powers)] = coefficient
        self.terms = dict(sorted(normalized.items()))
        self.gates: list[Gate] = []
        self._cache: dict[tuple[object, ...], str] = {}
        plus: list[str] = []
        minus: list[str] = []
        for powers, coefficient in self.terms.items():
            factors = [name for name, power in zip(self.inputs, powers) for _ in range(power)]
            if abs(coefficient) != 1 or not factors:
                factors.insert(0, self._constant(abs(coefficient)))
            wire = factors[0]
            for next_wire in factors[1:]:
                wire = self._binary("multiply", wire, next_wire)
            (plus if coefficient > 0 else minus).append(wire)
        self.positive_output = self._sum(plus)
        self.negative_output = self._sum(minus)
        self.variables = ("a", "s") + self.inputs[1:] + tuple(g.output for g in self.gates)
        self.dimension = len(self.variables)

    def _constant(self, value: int) -> str:
        if value == 0:
            return ZERO
        key = ("constant", value)
        if key not in self._cache:
            output = f"g{len(self.gates)}"
            self.gates.append(Gate(output, "constant", constant=value))
            self._cache[key] = output
        return self._cache[key]

    def _binary(self, operation: str, left: str, right: str) -> str:
        if operation == "add" and ZERO in (left, right):
            return right if left == ZERO else left
        if operation == "multiply" and ZERO in (left, right):
            return ZERO
        inputs = tuple(sorted((left, right)))
        key = (operation,) + inputs
        if key not in self._cache:
            output = f"g{len(self.gates)}"
            self.gates.append(Gate(output, operation, inputs))
            self._cache[key] = output
        return self._cache[key]

    def _sum(self, wires: Iterable[str]) -> str:
        out = ZERO
        for wire in wires:
            out = self._binary("add", out, wire)
        return out

    def polynomial_value(self, index: int, witness: Sequence[int]) -> int:
        if len(witness) != self.witnesses:
            raise ValueError("incorrect witness length")
        values = (index,) + tuple(witness)
        total = 0
        for powers, coefficient in self.terms.items():
            term = coefficient
            for value, exponent in zip(values, powers):
                term *= value ** exponent
            total += term
        return total

    def assignment(self, index: int, witness: Sequence[int], selector: int = 1) -> tuple[int, ...]:
        """Complete all gate values, whether or not P(index,witness) vanishes.

        With selector=0, pass index=0 and an all-zero witness to obtain the
        unique dormant assignment.  General nonnegative selectors are accepted
        so the residual checks can exercise invalid selector values too.
        """
        if len(witness) != self.witnesses:
            raise ValueError("incorrect witness length")
        initial = (index, selector) + tuple(witness)
        if any(not isinstance(v, int) or v < 0 for v in initial):
            raise ValueError("all occupation coordinates must be nonnegative integers")
        values = {ZERO: 0, "a": index, "s": selector}
        values.update(zip(self.inputs[1:], witness))
        for gate in self.gates:
            if gate.operation == "constant":
                value = gate.constant * selector
            elif gate.operation == "add":
                value = sum(values[name] for name in gate.inputs)
            else:
                left, right = gate.inputs
                value = values[left] * values[right]
            values[gate.output] = value
        return tuple(values[name] for name in self.variables)

    def residuals(self, state: Sequence[int]) -> tuple[int, ...]:
        if len(state) != self.dimension:
            raise ValueError("incorrect state dimension")
        if any(not isinstance(v, int) or v < 0 for v in state):
            raise ValueError("occupation coordinates must be nonnegative integers")
        values = dict(zip(self.variables, state))
        values[ZERO] = 0
        s = values["s"]
        residuals = [s * (s - 1)]
        residuals.extend((1 - s) * values[name] for name in self.variables if name != "s")
        for gate in self.gates:
            if gate.operation == "constant":
                expected = gate.constant * s
            elif gate.operation == "add":
                expected = sum(values[name] for name in gate.inputs)
            else:
                left, right = gate.inputs
                expected = values[left] * values[right]
            residuals.append(values[gate.output] - expected)
        residuals.append(values[self.positive_output] - values[self.negative_output])
        return tuple(residuals)

    def q_value(self, state: Sequence[int]) -> int:
        return sum(value * value for value in self.residuals(state))

    def energy(self, state: Sequence[int], r: int = 0) -> int:
        if not isinstance(r, int) or r < 0:
            raise ValueError("r must be a nonnegative integer")
        q = self.q_value(state)
        a, s = state[:2]
        return 2 * (1 + sum(v * v for v in state)) * q + (a + 2 * s) ** 2 + r * r

    def description(self) -> dict[str, object]:
        return {
            "polynomial_terms": [{"powers": list(p), "coefficient": c} for p, c in self.terms.items()],
            "witnesses": self.witnesses,
            "z_variables": list(self.variables),
            "r_variable": "r",
            "gates": [vars(gate) for gate in self.gates],
            "positive_output": self.positive_output,
            "negative_output": self.negative_output,
            "hamiltonian": "2*(1+sum(z_i**2))*sum(q_j**2)+(a+2*s)**2+r**2",
            "universal_halting_instance": False,
        }

    def symbolic(self):
        """Return (symbols, residuals, Q, H) using optional SymPy.

        SymPy is needed only for independent symbolic degree verification and
        exporting formulas, not for compiling or evaluating the construction.
        """
        import sympy as sp
        variables = {name: sp.Symbol(name, integer=True, nonnegative=True) for name in self.variables}
        variables[ZERO] = sp.Integer(0)
        a, s = variables["a"], variables["s"]
        residuals = [s * (s - 1)]
        residuals.extend((1 - s) * variables[name] for name in self.variables if name != "s")
        for gate in self.gates:
            if gate.operation == "constant":
                expected = gate.constant * s
            elif gate.operation == "add":
                expected = sum(variables[name] for name in gate.inputs)
            else:
                left, right = gate.inputs
                expected = variables[left] * variables[right]
            residuals.append(variables[gate.output] - expected)
        residuals.append(variables[self.positive_output] - variables[self.negative_output])
        q = sum(value ** 2 for value in residuals)
        r = sp.Symbol("r", integer=True, nonnegative=True)
        h = 2 * (1 + sum(variables[name] ** 2 for name in self.variables)) * q + (a + 2 * s) ** 2 + r ** 2
        symbols = tuple(variables[name] for name in self.variables) + (r,)
        return symbols, tuple(residuals), q, h


def toy_all_indices() -> ActivatedCircuit:
    """P(a,x)=x-a, uniquely solvable for every nonnegative a."""
    return ActivatedCircuit({(0, 1): 1, (1, 0): -1}, witnesses=1)


def toy_square_indices() -> ActivatedCircuit:
    """P(a,x)=x^2-a, uniquely solvable iff a is a nonnegative square."""
    return ActivatedCircuit({(0, 2): 1, (1, 0): -1}, witnesses=1)


def exhaustive_box(circuit: ActivatedCircuit, bound: int, r_bound: int | None = None):
    """Enumerate an explicit finite box; this supplies no universal cutoff."""
    if r_bound is None:
        r_bound = bound
    for state in product(range(bound + 1), repeat=circuit.dimension):
        for r in range(r_bound + 1):
            yield state, r, circuit.energy(state, r)


def toy_sublevel(circuit: ActivatedCircuit, energy_bound: int):
    """Complete sublevel enumeration ONLY for the two documented toy inputs.

    For these examples, active a<=sqrt(E)-2 and all active witness/gate
    coordinates are <=a (apart from s=1). Invalid states satisfy 2||z||^2<=E.
    Thus every coordinate is <=floor(sqrt(E))+1. This elementary bound is
    specific to the examples and does not exist uniformly for the universal
    single-fold polynomial.
    """
    allowed = (toy_all_indices().terms, toy_square_indices().terms)
    if circuit.terms not in allowed:
        raise ValueError("the complete cutoff proof is specific to the two toy polynomials")
    bound = isqrt(energy_bound) + 1
    return [(z, r, energy) for z, r, energy in exhaustive_box(circuit, bound, isqrt(energy_bound))
            if energy <= energy_bound]
