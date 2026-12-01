"""Exact small-instance reference for compression of Clifford+T circuits.

Arithmetic is in Q(zeta_8), with basis 1,zeta_8,zeta_8^2,zeta_8^3.
The contraction engine is elementary variable elimination, NOT the imported
subexponential contraction algorithm. It is included to verify the reduction.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Mapping, Sequence


@dataclass(frozen=True)
class Q8:
    c: tuple[Fraction, Fraction, Fraction, Fraction]

    def __init__(self, a=0, b=0, c=0, d=0):
        object.__setattr__(self, "c", tuple(Fraction(x) for x in (a, b, c, d)))

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Q8) else Q8(x)

    def __add__(self, other):
        y = self.coerce(other)
        return Q8(*(x + z for x, z in zip(self.c, y.c)))

    __radd__ = __add__

    def __neg__(self):
        return Q8(*(-x for x in self.c))

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) - self

    def __mul__(self, other):
        y = self.coerce(other)
        if not self or not y:
            return ZERO
        out = [Fraction(0) for _ in range(4)]
        for i, a in enumerate(self.c):
            if not a:
                continue
            for j, b in enumerate(y.c):
                if b:
                    k = i + j
                    out[k % 4] += a * b * (-1 if k >= 4 else 1)
        return Q8(*out)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not isinstance(other, Q8):
            return Q8(*(x / Fraction(other) for x in self.c))
        return self * other.inverse()

    def inverse(self):
        if not self:
            raise ZeroDivisionError("zero algebraic number")
        # Solve the 4-by-4 rational matrix for multiplication by self.
        columns = [(self * basis(j)).c for j in range(4)]
        rows = [[columns[j][i] for j in range(4)] +
                [Fraction(1 if i == 0 else 0)] for i in range(4)]
        for j in range(4):
            pivot = next(i for i in range(j, 4) if rows[i][j])
            rows[j], rows[pivot] = rows[pivot], rows[j]
            scale = rows[j][j]
            rows[j] = [x / scale for x in rows[j]]
            for i in range(4):
                if i != j:
                    scale = rows[i][j]
                    if scale:
                        rows[i] = [a - scale * b for a, b in zip(rows[i], rows[j])]
        return Q8(*(rows[i][4] for i in range(4)))

    def conjugate(self):
        a, b, c, d = self.c
        return Q8(a, -d, -c, -b)

    def __bool__(self):
        return any(self.c)

    def __eq__(self, other):
        try:
            return self.c == self.coerce(other).c
        except (TypeError, ValueError):
            return False

    def real_sign(self):
        """Return the exact sign of a real element; reject nonreal elements."""
        a, b, c, d = self.c
        if c != 0 or d != -b:
            raise ValueError("not in the real subfield Q(sqrt(2))")
        # The element is a+b*sqrt(2).
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return (a > 0) - (a < 0)
        delta = a * a - 2 * b * b
        if delta == 0:
            return 0
        if a > 0:
            return 1 if delta > 0 else -1
        return -1 if delta > 0 else 1

    def as_json(self):
        return [[a.numerator, a.denominator] for a in self.c]


def basis(j):
    return Q8(*(1 if i == j else 0 for i in range(4)))


ZERO, ONE = Q8(0), Q8(1)
ZETA = Q8(0, 1)
SQRT2 = Q8(0, 1, 0, -1)
Matrix = tuple[tuple[Q8, ...], ...]


def identity(n: int) -> Matrix:
    return tuple(tuple(ONE if i == j else ZERO for j in range(n)) for i in range(n))


def matmul(a: Matrix, b: Matrix) -> Matrix:
    if not a or not b or len(a[0]) != len(b):
        raise ValueError("matrix shapes do not match")
    return tuple(tuple(sum((a[i][k] * b[k][j] for k in range(len(b))), ZERO)
                       for j in range(len(b[0]))) for i in range(len(a)))


def adjoint(a: Matrix) -> Matrix:
    return tuple(tuple(a[j][i].conjugate() for j in range(len(a)))
                 for i in range(len(a[0])))


def local_product(a: Matrix, b: Matrix) -> Matrix:
    """a acts on local bit 0 and b on local bit 1."""
    return tuple(tuple(a[i & 1][j & 1] * b[(i >> 1) & 1][(j >> 1) & 1]
                       for j in range(4)) for i in range(4))


def named_matrix(name: str) -> Matrix:
    if name == "H":
        h = SQRT2 / 2
        return ((h, h), (h, -h))
    if name in ("T", "Tdg", "S", "Z"):
        z = {"T": ZETA, "Tdg": ZETA.conjugate(),
             "S": ZETA * ZETA, "Z": -ONE}[name]
        return ((ONE, ZERO), (ZERO, z))
    if name == "X":
        return ((ZERO, ONE), (ONE, ZERO))
    if name in ("CNOT", "CZ", "SWAP"):
        rows = [[ZERO for _ in range(4)] for _ in range(4)]
        for j in range(4):
            a, b = j & 1, (j >> 1) & 1
            if name == "CNOT":
                i, value = a | ((a ^ b) << 1), ONE
            elif name == "SWAP":
                i, value = b | (a << 1), ONE
            else:
                i, value = j, -ONE if a and b else ONE
            rows[i][j] = value
        return tuple(tuple(row) for row in rows)
    raise ValueError("unknown gate: " + name)


@dataclass(frozen=True)
class Gate:
    wires: tuple[int, ...]
    matrix: Matrix
    name: str = "matrix"

    @staticmethod
    def named(name: str, *wires: int):
        matrix = named_matrix(name)
        if len(wires) not in (1, 2) or len(matrix) != 1 << len(wires):
            raise ValueError("gate arity does not match wire list")
        if len(set(wires)) != len(wires):
            raise ValueError("gate wires must be distinct")
        return Gate(tuple(wires), matrix, name)


def validate_circuit(n: int, gates: Sequence[Gate]):
    if n < 0:
        raise ValueError("negative wire count")
    for gate in gates:
        if len(gate.wires) not in (1, 2):
            raise ValueError("only one- and two-qubit gates are supported")
        if len(set(gate.wires)) != len(gate.wires):
            raise ValueError("a gate cannot repeat a wire")
        if any(w < 0 or w >= n for w in gate.wires):
            raise ValueError("wire out of range")
        size = 1 << len(gate.wires)
        if len(gate.matrix) != size or any(len(row) != size for row in gate.matrix):
            raise ValueError("invalid gate matrix dimensions")


def apply_gate(state: Sequence[Q8], gate: Gate) -> tuple[Q8, ...]:
    out = [ZERO for _ in state]
    clear_mask = sum(1 << w for w in gate.wires)
    for x, amplitude in enumerate(state):
        if not amplitude:
            continue
        local_in = sum(((x >> w) & 1) << j for j, w in enumerate(gate.wires))
        cleared = x & ~clear_mask
        for local_out in range(1 << len(gate.wires)):
            value = gate.matrix[local_out][local_in]
            if value:
                y = cleared | sum(((local_out >> j) & 1) << w
                                  for j, w in enumerate(gate.wires))
                out[y] = out[y] + value * amplitude
    return tuple(out)


def statevector(n: int, gates: Sequence[Gate]) -> tuple[Q8, ...]:
    validate_circuit(n, gates)
    state = (ONE,) + (ZERO,) * ((1 << n) - 1)
    for gate in gates:
        state = apply_gate(state, gate)
    return state


def validate_event(n: int, event: Mapping[int, int]):
    if any(w < 0 or w >= n or bit not in (0, 1) for w, bit in event.items()):
        raise ValueError("invalid computational-basis event")


def state_probability(state: Sequence[Q8], event: Mapping[int, int]) -> Q8:
    return sum((a * a.conjugate() for x, a in enumerate(state)
                if all(((x >> w) & 1) == b for w, b in event.items())), ZERO)


@dataclass(frozen=True)
class CompressedCircuit:
    n: int
    active: tuple[int, ...]
    gates: tuple[Gate, ...]
    tails: tuple[Matrix, ...]
    original_gate_count: int


def compress(n: int, gates: Sequence[Gate]) -> CompressedCircuit:
    validate_circuit(n, gates)
    pending = [identity(2) for _ in range(n)]
    entanglers = []
    active = set()
    for gate in gates:
        if len(gate.wires) == 1:
            w = gate.wires[0]
            pending[w] = matmul(gate.matrix, pending[w])
        else:
            a, b = gate.wires
            effective = matmul(gate.matrix, local_product(pending[a], pending[b]))
            entanglers.append(Gate(gate.wires, effective, "compressed:" + gate.name))
            pending[a] = pending[b] = identity(2)
            active.update(gate.wires)
    return CompressedCircuit(n, tuple(sorted(active)), tuple(entanglers),
                             tuple(pending), len(gates))


def idle_factor(circuit: CompressedCircuit, event: Mapping[int, int]) -> Q8:
    active = set(circuit.active)
    result = ONE
    for w, bit in event.items():
        if w not in active:
            amplitude = circuit.tails[w][bit][0]
            result = result * amplitude * amplitude.conjugate()
    return result


def compressed_state_probability(circuit: CompressedCircuit,
                                 event: Mapping[int, int]) -> Q8:
    validate_event(circuit.n, event)
    index = {w: i for i, w in enumerate(circuit.active)}
    mapped = [Gate(tuple(index[w] for w in gate.wires), gate.matrix, gate.name)
              for gate in circuit.gates]
    mapped.extend(Gate((index[w],), circuit.tails[w], "tail")
                  for w in circuit.active)
    state = statevector(len(circuit.active), mapped)
    active_event = {index[w]: bit for w, bit in event.items() if w in index}
    return idle_factor(circuit, event) * state_probability(state, active_event)


@dataclass(frozen=True)
class Tensor:
    scope: tuple[int, ...]
    entries: tuple[Q8, ...]

    def __post_init__(self):
        if len(set(self.scope)) != len(self.scope):
            raise ValueError("tensor scope repeats an edge")
        if len(self.entries) != 1 << len(self.scope):
            raise ValueError("tensor table size does not match scope")


@dataclass(frozen=True)
class ProbabilityNetwork:
    tensors: tuple[Tensor, ...]
    scalar: Q8
    edges: int
    entangling_gates: int
    active_qubits: int


def probability_network(circuit: CompressedCircuit,
                        event: Mapping[int, int]) -> ProbabilityNetwork:
    """Build the closed ket/bra network; initial bits are pinned to zero."""
    validate_event(circuit.n, event)
    tensors = []
    next_edge = 0
    terminal_edges = []
    for conjugated in (False, True):
        previous = {}
        for gate in circuit.gates:
            incoming = [previous.get(w) for w in gate.wires]
            outgoing = [next_edge, next_edge + 1]
            next_edge += 2
            scope = tuple(e for e in incoming if e is not None) + tuple(outgoing)
            positions = {edge: i for i, edge in enumerate(scope)}
            entries = []
            for bits in range(1 << len(scope)):
                local_in = sum((0 if edge is None else
                                ((bits >> positions[edge]) & 1)) << j
                               for j, edge in enumerate(incoming))
                local_out = sum(((bits >> positions[edge]) & 1) << j
                                for j, edge in enumerate(outgoing))
                value = gate.matrix[local_out][local_in]
                entries.append(value.conjugate() if conjugated else value)
            tensors.append(Tensor(scope, tuple(entries)))
            previous.update(zip(gate.wires, outgoing))
        terminal_edges.append(previous)
    for w in circuit.active:
        if w in event:
            y = event[w]
            tail = circuit.tails[w]
            # M[b,a] = conj(tail[y,b]) * tail[y,a].
            entries = tuple(tail[y][(bits >> 1) & 1].conjugate()
                            * tail[y][bits & 1] for bits in range(4))
        else:
            entries = (ONE, ZERO, ZERO, ONE)
        tensors.append(Tensor((terminal_edges[0][w], terminal_edges[1][w]),
                              entries))
    return ProbabilityNetwork(tuple(tensors), idle_factor(circuit, event),
                              next_edge, len(circuit.gates), len(circuit.active))


def contract_reference(tensors: Sequence[Tensor]) -> Q8:
    """Elementary greedy variable elimination, with exponential worst case."""
    factors = list(tensors)
    remaining = set(e for tensor in factors for e in tensor.scope)
    while remaining:
        def score(edge):
            affected = [t for t in factors if edge in t.scope]
            return len(set(e for t in affected for e in t.scope)), edge
        edge = min(remaining, key=score)
        affected = [t for t in factors if edge in t.scope]
        factors = [t for t in factors if edge not in t.scope]
        union = tuple(sorted(set(e for t in affected for e in t.scope)))
        positions = {e: j for j, e in enumerate(union)}
        output_scope = tuple(e for e in union if e != edge)
        output = [ZERO] * (1 << len(output_scope))
        tensor_positions = [tuple(positions[e] for e in t.scope) for t in affected]
        output_positions = tuple(positions[e] for e in output_scope)
        for bits in range(1 << len(union)):
            product = ONE
            for tensor, pos in zip(affected, tensor_positions):
                index = sum(((bits >> p) & 1) << j for j, p in enumerate(pos))
                product = product * tensor.entries[index]
                if not product:
                    break
            if product:
                index = sum(((bits >> p) & 1) << j
                            for j, p in enumerate(output_positions))
                output[index] = output[index] + product
        factors.append(Tensor(output_scope, tuple(output)))
        remaining.remove(edge)
    result = ONE
    for tensor in factors:
        if tensor.scope:
            raise AssertionError("uncontracted edge")
        result = result * tensor.entries[0]
    return result


def network_probability(network: ProbabilityNetwork) -> Q8:
    return network.scalar * contract_reference(network.tensors)


def network_checks(network: ProbabilityNetwork):
    occurrences = {}
    for tensor in network.tensors:
        for edge in tensor.scope:
            occurrences[edge] = occurrences.get(edge, 0) + 1
    if set(occurrences) != set(range(network.edges)):
        raise AssertionError("edge labels are not exactly the declared range")
    if any(count != 2 for count in occurrences.values()):
        raise AssertionError("every network edge must have exactly two ends")
    if any(len(t.scope) > 4 for t in network.tensors):
        raise AssertionError("tensor degree exceeds four")
    if network.edges != 4 * network.entangling_gates:
        raise AssertionError("unexpected edge count")
    if network.active_qubits > 2 * network.entangling_gates:
        raise AssertionError("too many active wires")
    if len(network.tensors) != 2 * network.entangling_gates + network.active_qubits:
        raise AssertionError("unexpected tensor count")


@dataclass(frozen=True)
class QaryTensor:
    scope: tuple[int, ...]
    entries: tuple[Q8, ...]
    dimension: int = 4

    def __post_init__(self):
        if len(set(self.scope)) != len(self.scope):
            raise ValueError("tensor scope repeats an edge")
        if self.dimension < 2 or len(self.entries) != self.dimension ** len(self.scope):
            raise ValueError("q-ary tensor table size does not match scope")


@dataclass(frozen=True)
class PairedProbabilityNetwork:
    tensors: tuple[QaryTensor, ...]
    scalar: Q8
    edges: int
    entangling_gates: int
    active_qubits: int
    spatial_components: int
    cycle_rank: int


def topology(tensors):
    """Graph invariants; includes isolated tensor vertices in component count."""
    parents = list(range(len(tensors)))

    def find(v):
        while parents[v] != v:
            parents[v] = parents[parents[v]]
            v = parents[v]
        return v

    ends = {}
    for i, tensor in enumerate(tensors):
        for edge in tensor.scope:
            ends.setdefault(edge, []).append(i)
    for pair in ends.values():
        if len(pair) != 2:
            raise ValueError("a closed graph edge must have two endpoints")
        a, b = map(find, pair)
        parents[a] = b
    components = len({find(v) for v in range(len(tensors))})
    return {"vertices": len(tensors), "edges": len(ends),
            "components": components,
            "cycle_rank": len(ends) - len(tensors) + components}


def paired_probability_network(circuit: CompressedCircuit,
                               event: Mapping[int, int]) -> PairedProbabilityNetwork:
    """Pair ket/bra labels into a dimension-four bond BEFORE kernelization.

    Initial and final boundary tensors are absorbed into their adjacent gate.
    Thus there is one vertex per two-qubit gate, and one edge per segment
    between consecutive two-qubit incidences on a physical wire.
    """
    validate_event(circuit.n, event)
    g = len(circuit.gates)
    incoming = [[None, None] for _ in range(g)]
    outgoing = [[None, None] for _ in range(g)]
    previous = {}
    next_edge = 0
    for j, gate in enumerate(circuit.gates):
        for slot, w in enumerate(gate.wires):
            if w in previous:
                old_j, old_slot = previous[w]
                outgoing[old_j][old_slot] = next_edge
                incoming[j][slot] = next_edge
                next_edge += 1
            previous[w] = (j, slot)

    boundary = {}
    for w in circuit.active:
        if w in event:
            y = event[w]
            tail = circuit.tails[w]
            boundary[w] = tuple(tail[y][pair >> 1].conjugate() * tail[y][pair & 1]
                                for pair in range(4))
        else:
            boundary[w] = (ONE, ZERO, ZERO, ONE)

    tensors = []
    for j, gate in enumerate(circuit.gates):
        scope = tuple(e for e in incoming[j] + outgoing[j] if e is not None)
        positions = {edge: i for i, edge in enumerate(scope)}
        entries = []
        missing_outputs = [slot for slot in range(2) if outgoing[j][slot] is None]
        for assignment in range(4 ** len(scope)):
            def pair_for(edge):
                return (assignment // (4 ** positions[edge])) % 4

            in_pairs = [0 if e is None else pair_for(e) for e in incoming[j]]
            ket_in = (in_pairs[0] & 1) | ((in_pairs[1] & 1) << 1)
            bra_in = (in_pairs[0] >> 1) | ((in_pairs[1] >> 1) << 1)
            total = ZERO
            for terminal_labels in range(4 ** len(missing_outputs)):
                out_pairs = [None if e is None else pair_for(e) for e in outgoing[j]]
                coefficient = ONE
                for k, slot in enumerate(missing_outputs):
                    pair = (terminal_labels // (4 ** k)) % 4
                    out_pairs[slot] = pair
                    coefficient *= boundary[gate.wires[slot]][pair]
                if not coefficient:
                    continue
                ket_out = (out_pairs[0] & 1) | ((out_pairs[1] & 1) << 1)
                bra_out = (out_pairs[0] >> 1) | ((out_pairs[1] >> 1) << 1)
                total += coefficient * gate.matrix[ket_out][ket_in] * \
                    gate.matrix[bra_out][bra_in].conjugate()
            entries.append(total)
        tensors.append(QaryTensor(scope, tuple(entries)))

    # The spatial graph is a MULTIGRAPH: every two-qubit gate contributes an edge.
    parents = {w: w for w in circuit.active}

    def find(w):
        while parents[w] != w:
            parents[w] = parents[parents[w]]
            w = parents[w]
        return w

    for gate in circuit.gates:
        a, b = map(find, gate.wires)
        parents[a] = b
    components = len({find(w) for w in circuit.active})
    beta = g - len(circuit.active) + components
    return PairedProbabilityNetwork(tuple(tensors), idle_factor(circuit, event),
                                    next_edge, g, len(circuit.active), components, beta)


def contract_qary_reference(tensors: Sequence[QaryTensor]) -> Q8:
    """Elementary variable elimination at fixed bond dimension (not fast)."""
    if not tensors:
        return ONE
    q = tensors[0].dimension
    if any(t.dimension != q for t in tensors):
        raise ValueError("mixed bond dimensions are not supported")
    factors = list(tensors)
    remaining = set(e for tensor in factors for e in tensor.scope)
    while remaining:
        def score(edge):
            affected = [t for t in factors if edge in t.scope]
            return len(set(e for t in affected for e in t.scope)), edge
        edge = min(remaining, key=score)
        affected = [t for t in factors if edge in t.scope]
        factors = [t for t in factors if edge not in t.scope]
        union = tuple(sorted(set(e for t in affected for e in t.scope)))
        positions = {e: j for j, e in enumerate(union)}
        output_scope = tuple(e for e in union if e != edge)
        output = [ZERO] * (q ** len(output_scope))
        tensor_positions = [tuple(positions[e] for e in t.scope) for t in affected]
        output_positions = tuple(positions[e] for e in output_scope)
        for assignment in range(q ** len(union)):
            labels = [(assignment // (q ** j)) % q for j in range(len(union))]
            product = ONE
            for tensor, pos in zip(affected, tensor_positions):
                index = sum(labels[p] * q ** j for j, p in enumerate(pos))
                product *= tensor.entries[index]
                if not product:
                    break
            if product:
                index = sum(labels[p] * q ** j for j, p in enumerate(output_positions))
                output[index] += product
        factors.append(QaryTensor(output_scope, tuple(output), q))
        remaining.remove(edge)
    result = ONE
    for tensor in factors:
        result *= tensor.entries[0]
    return result


def paired_network_checks(network: PairedProbabilityNetwork):
    facts = topology(network.tensors)
    g, a = network.entangling_gates, network.active_qubits
    if facts["vertices"] != g or facts["edges"] != 2 * g - a:
        raise AssertionError("paired graph size identity failed")
    if facts["components"] != network.spatial_components:
        raise AssertionError("temporal and spatial components differ")
    if facts["cycle_rank"] != network.cycle_rank:
        raise AssertionError("temporal and spatial cycle ranks differ")
    if any(len(t.scope) > 4 for t in network.tensors):
        raise AssertionError("paired tensor degree exceeds four")

