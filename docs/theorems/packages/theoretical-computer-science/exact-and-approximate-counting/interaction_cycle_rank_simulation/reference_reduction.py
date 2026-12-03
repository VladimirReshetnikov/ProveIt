#!/usr/bin/env python3
"""Exact reference implementation of the arithmetic reduction.

The tensor contraction backend ENUMERATES all edge assignments. It is a
correctness reference for binary-polynomial lifting, CRT, and denominator
clearing, not an implementation of the source's subexponential algorithm.
Only the backend must be replaced by the extended source primitive to obtain
the complexity bound proved in the accompanying paper.

No third-party Python packages are required. Python 3.10 or later is enough.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from typing import Iterable, Sequence


@dataclass(frozen=True)
class Tensor:
    """A tensor with its ordered incident edge IDs and a binary-index table.

    The first incident edge supplies the least significant table-index bit.
    A tensor with no incident edges has one scalar table entry.
    """

    edges: tuple[int, ...]
    values: tuple[int | Fraction, ...]


@dataclass(frozen=True)
class Network:
    edge_count: int
    tensors: tuple[Tensor, ...]

    def validate(self) -> None:
        if self.edge_count < 0:
            raise ValueError("edge_count must be nonnegative")
        degrees = [0] * self.edge_count
        for tensor in self.tensors:
            if len(tensor.values) != 1 << len(tensor.edges):
                raise ValueError("tensor table length does not match its arity")
            for edge in tensor.edges:
                if not 0 <= edge < self.edge_count:
                    raise ValueError("edge ID is out of range")
                degrees[edge] += 1
        if any(degree != 2 for degree in degrees):
            raise ValueError("every edge must have exactly two incident vertices")


@dataclass(frozen=True)
class QNetwork:
    """Constant-q network used before binary encoding and degree-two removal.

    Tensor.values may contain any exact coefficient objects supporting addition
    and multiplication with integer identities. Port zero is the least
    significant base-q digit. A self-loop repeats its edge ID at two ports.
    """

    edge_count: int
    bond_dimension: int
    tensors: tuple[Tensor, ...]

    def validate(self) -> None:
        if self.edge_count < 0 or self.bond_dimension < 2:
            raise ValueError("invalid edge count or bond dimension")
        degrees = [0] * self.edge_count
        for tensor in self.tensors:
            if len(tensor.values) != self.bond_dimension ** len(tensor.edges):
                raise ValueError("tensor table length does not match its arity")
            for edge in tensor.edges:
                if not 0 <= edge < self.edge_count:
                    raise ValueError("edge ID is out of range")
                degrees[edge] += 1
        if any(degree != 2 for degree in degrees):
            raise ValueError("every edge must have exactly two incident ports")


def tensor_index(tensor: Tensor, assignment: int) -> int:
    return sum(((assignment >> edge) & 1) << j
               for j, edge in enumerate(tensor.edges))


def contract_direct(network: Network) -> int | Fraction:
    """Exponential direct evaluation, used only for independent verification."""
    network.validate()
    total: int | Fraction = 0
    for assignment in range(1 << network.edge_count):
        product: int | Fraction = 1
        for tensor in network.tensors:
            product *= tensor.values[tensor_index(tensor, assignment)]
        total += product
    return total


def base_digits(value: int, length: int, base: int) -> list[int]:
    digits = []
    for _ in range(length):
        digits.append(value % base)
        value //= base
    return digits


def table_index_from_digits(digits: Sequence[int], base: int) -> int:
    index = 0
    for digit in reversed(digits):
        index = index * base + digit
    return index


def contract_direct_general(network: Network | QNetwork):
    """Independent exhaustive contraction for either binary or constant-q input."""
    network.validate()
    base = getattr(network, "bond_dimension", 2)
    total = 0
    for assignment in range(base ** network.edge_count):
        edge_values = base_digits(assignment, network.edge_count, base)
        product = 1
        for tensor in network.tensors:
            index = table_index_from_digits([edge_values[edge] for edge in tensor.edges], base)
            product = product * tensor.values[index]
        total = total + product
    return total


def graph_cycle_rank(network: Network | QNetwork) -> int:
    """E-V+c for the tensor multigraph, including loops and isolated vertices."""
    network.validate()
    vertex_count = len(network.tensors)
    parent = list(range(vertex_count))

    def find(vertex):
        while parent[vertex] != vertex:
            parent[vertex] = parent[parent[vertex]]
            vertex = parent[vertex]
        return vertex

    endpoints = [[] for _ in range(network.edge_count)]
    for vertex, tensor in enumerate(network.tensors):
        for edge in tensor.edges:
            endpoints[edge].append(vertex)
    for left, right in endpoints:
        left, right = find(left), find(right)
        if left != right:
            parent[left] = right
    components = len({find(vertex) for vertex in range(vertex_count)})
    return network.edge_count - vertex_count + components


def kernelize_degree_two(network: Network | QNetwork):
    """Eliminate loops and vertices of degree <=2 using exact local contractions.

    Returns (core_network, scalar, statistics), with original value equal to
    scalar times the core value. The core is loopless and has minimum degree
    >=3, or is empty. Its edge count is at most 3 times the original cycle rank.
    The bond dimension is unchanged; binary encoding must happen AFTER this
    reduction when the cycle rank is the desired parameter.
    """
    network.validate()
    base = getattr(network, "bond_dimension", 2)
    original_rank = graph_cycle_rank(network)
    vertices = {i: tensor for i, tensor in enumerate(network.tensors)}
    scalar = 1
    counts = {"scalar_vertices": 0, "leaf_contractions": 0,
              "degree_two_contractions": 0, "self_loop_traces": 0}
    max_arity = max((len(tensor.edges) for tensor in network.tensors), default=0)

    while vertices:
        changed = False
        # Trace self-loops first. Their two ports are constrained to one value.
        for vertex, tensor in list(vertices.items()):
            repeated = next((edge for edge in tensor.edges if tensor.edges.count(edge) == 2), None)
            if repeated is None:
                continue
            positions = [j for j, edge in enumerate(tensor.edges) if edge == repeated]
            retained = [j for j in range(len(tensor.edges)) if j not in positions]
            edges = tuple(tensor.edges[j] for j in retained)
            values = []
            for assignment in range(base ** len(edges)):
                free = base_digits(assignment, len(edges), base)
                digits = [0] * len(tensor.edges)
                for position, value in zip(retained, free):
                    digits[position] = value
                result = 0
                for diagonal in range(base):
                    for position in positions:
                        digits[position] = diagonal
                    result = result + tensor.values[table_index_from_digits(digits, base)]
                values.append(result)
            vertices[vertex] = Tensor(edges, tuple(values))
            counts["self_loop_traces"] += 1
            changed = True
            break
        if changed:
            continue

        # An isolated tensor is a scalar component.
        isolated = next((vertex for vertex, tensor in vertices.items() if not tensor.edges), None)
        if isolated is not None:
            scalar = scalar * vertices.pop(isolated).values[0]
            counts["scalar_vertices"] += 1
            continue

        # Merging a degree-one/two vertex into a neighbor never raises arity.
        small = next((vertex for vertex, tensor in vertices.items()
                      if len(tensor.edges) <= 2), None)
        if small is None:
            break
        small_tensor = vertices[small]
        joining_edge = small_tensor.edges[0]
        neighbor = next(vertex for vertex, tensor in vertices.items()
                        if vertex != small and joining_edge in tensor.edges)
        neighbor_tensor = vertices[neighbor]
        small_join = small_tensor.edges.index(joining_edge)
        neighbor_join = neighbor_tensor.edges.index(joining_edge)
        neighbor_retained = [j for j in range(len(neighbor_tensor.edges)) if j != neighbor_join]
        small_retained = [j for j in range(len(small_tensor.edges)) if j != small_join]
        new_edges = tuple(neighbor_tensor.edges[j] for j in neighbor_retained) + tuple(
            small_tensor.edges[j] for j in small_retained
        )
        values = []
        for assignment in range(base ** len(new_edges)):
            free = base_digits(assignment, len(new_edges), base)
            neighbor_digits = [0] * len(neighbor_tensor.edges)
            small_digits = [0] * len(small_tensor.edges)
            split = len(neighbor_retained)
            for position, value in zip(neighbor_retained, free[:split]):
                neighbor_digits[position] = value
            for position, value in zip(small_retained, free[split:]):
                small_digits[position] = value
            result = 0
            for contracted in range(base):
                neighbor_digits[neighbor_join] = contracted
                small_digits[small_join] = contracted
                result = result + (
                    neighbor_tensor.values[table_index_from_digits(neighbor_digits, base)]
                    * small_tensor.values[table_index_from_digits(small_digits, base)]
                )
            values.append(result)
        vertices[neighbor] = Tensor(new_edges, tuple(values))
        del vertices[small]
        counts["leaf_contractions" if len(small_tensor.edges) == 1
               else "degree_two_contractions"] += 1
        max_arity = max(max_arity, len(new_edges))

    remaining_edges = sorted({edge for tensor in vertices.values() for edge in tensor.edges})
    edge_map = {edge: i for i, edge in enumerate(remaining_edges)}
    tensors = tuple(Tensor(tuple(edge_map[edge] for edge in tensor.edges), tensor.values)
                    for _, tensor in sorted(vertices.items()))
    core = (QNetwork(len(remaining_edges), base, tensors) if isinstance(network, QNetwork)
            else Network(len(remaining_edges), tensors))
    core.validate()
    if any(len(tensor.edges) < 3 for tensor in tensors):
        raise AssertionError("core contains a vertex of degree below three")
    if core.edge_count > 3 * original_rank:
        raise AssertionError("cycle-rank kernel edge bound failed")
    stats = {
        "bond_dimension": base,
        "original_vertices": len(network.tensors),
        "original_edges": network.edge_count,
        "original_cycle_rank": original_rank,
        "core_vertices": len(tensors),
        "core_edges": core.edge_count,
        "core_cycle_rank": graph_cycle_rank(core),
        "maximum_intermediate_arity": max_arity,
        "operations": counts,
    }
    return core, scalar, stats


def binary_polynomial(value: int) -> list[int]:
    if value < 0:
        raise ValueError("binary_polynomial needs a nonnegative integer")
    return [(value >> j) & 1 for j in range(max(1, value.bit_length()))]


def polynomial_product_mod(a: Sequence[int], b: Sequence[int],
                           modulus: int) -> list[int]:
    output = [0] * (len(a) + len(b) - 1)
    for i, left in enumerate(a):
        if left:
            for j, right in enumerate(b):
                if right:
                    output[i + j] = (output[i + j] + left * right) % modulus
    return output


def polynomial_value_mod(coefficients: Sequence[int], value: int,
                         modulus: int) -> int:
    result = 0
    for coefficient in reversed(coefficients):
        result = (result * value + coefficient) % modulus
    return result


def lifted_contraction_reference(network: Network, modulus: int) -> tuple[list[int], dict]:
    """Lift residues to binary polynomials and contract modulo 2**precision.

    This function is the explicit location of the slow backend. Its exponential
    assignment loop is replaced by the source theorem in the theoretical
    algorithm. The surrounding arithmetic is executable as written.
    """
    if modulus < 2:
        raise ValueError("modulus must be at least two")
    network.validate()
    if any(not isinstance(value, int) for tensor in network.tensors
           for value in tensor.values):
        raise TypeError("lifted contraction requires integer tables")
    edge_count = network.edge_count
    vertex_count = len(network.tensors)
    digit_count = max(1, (modulus - 1).bit_length())
    # ceil(log2(digit_count + 1)) = digit_count.bit_length().
    precision = edge_count + vertex_count * digit_count.bit_length() + 2
    truncation = vertex_count * (digit_count - 1) + 1
    coefficient_modulus = 1 << precision
    tables = [
        [binary_polynomial(int(value) % modulus) for value in tensor.values]
        for tensor in network.tensors
    ]
    coefficients = [0] * truncation
    for assignment in range(1 << edge_count):
        term = [1]
        for tensor, table in zip(network.tensors, tables):
            term = polynomial_product_mod(
                term, table[tensor_index(tensor, assignment)], coefficient_modulus
            )
        if len(term) > truncation:
            raise AssertionError("unaccounted polynomial degree")
        for i, coefficient in enumerate(term):
            coefficients[i] = (coefficients[i] + coefficient) % coefficient_modulus

    coefficient_bound = (1 << edge_count) * digit_count ** vertex_count
    if coefficient_bound >= coefficient_modulus:
        raise AssertionError("root precision does not exceed coefficient bound")
    if any(coefficient > coefficient_bound for coefficient in coefficients):
        raise AssertionError("coefficient bound failed")
    return coefficients, {
        "modulus": modulus,
        "digit_count": digit_count,
        "root_precision_bits": precision,
        "truncation_length": truncation,
        "coefficient_bound_bits": coefficient_bound.bit_length(),
    }


def generalized_crt_pair(residue: int, modulus: int,
                         next_residue: int, next_modulus: int) -> tuple[int, int]:
    """Combine compatible residues, without a coprimality assumption."""
    if modulus <= 0 or next_modulus <= 0:
        raise ValueError("CRT moduli must be positive")
    residue %= modulus
    next_residue %= next_modulus
    common = gcd(modulus, next_modulus)
    difference = next_residue - residue
    if difference % common:
        raise ValueError("incompatible CRT residues")
    reduced = next_modulus // common
    if reduced == 1:
        return residue, modulus
    correction = ((difference // common) * pow(modulus // common, -1, reduced)) % reduced
    combined_modulus = modulus * reduced
    return (residue + modulus * correction) % combined_modulus, combined_modulus


def contract_integer_reference(network: Network) -> tuple[int, dict]:
    """Exact integer contraction through small moduli and binary-polynomial lifting.

    CRT uses moduli 2,3,... with already implied moduli skipped. Thus the code
    needs neither prime generation nor assumptions about prime gaps.
    """
    network.validate()
    if any(not isinstance(value, int) for tensor in network.tensors
           for value in tensor.values):
        raise TypeError("integer contraction requires integer tables")
    scalar = 1
    active = []
    for tensor in network.tensors:
        if tensor.edges:
            active.append(tensor)
        else:
            scalar *= int(tensor.values[0])
    if scalar == 0 or network.edge_count == 0:
        return (0 if scalar == 0 else scalar), {
            "backend": "enumeration reference",
            "edge_count": network.edge_count,
            "active_vertices": len(active),
            "isolated_scalar_vertices": len(network.tensors) - len(active),
            "modular_queries": 0,
            "root_precision_bits_max": 0,
            "truncation_length_max": 0,
        }
    reduced_network = Network(network.edge_count, tuple(active))
    maxima = [max(1, max(abs(int(value)) for value in tensor.values))
              for tensor in active]
    bound_bits = network.edge_count + sum(value.bit_length() for value in maxima) + 2
    search_cap = 2 * bound_bits + 2
    residue, combined_modulus = 0, 1
    query_count = 0
    precision_max = 0
    truncation_max = 0
    for modulus in range(2, search_cap + 1):
        if combined_modulus % modulus == 0:
            continue
        coefficients, query = lifted_contraction_reference(reduced_network, modulus)
        next_residue = polynomial_value_mod(coefficients, 2, modulus)
        residue, combined_modulus = generalized_crt_pair(
            residue, combined_modulus, next_residue, modulus
        )
        query_count += 1
        precision_max = max(precision_max, query["root_precision_bits"])
        truncation_max = max(truncation_max, query["truncation_length"])
        if combined_modulus > 1 << bound_bits:
            break
    else:
        raise AssertionError("LCM growth bound failed to reach the required range")
    signed = residue - combined_modulus if 2 * residue > combined_modulus else residue
    if abs(signed) >= 1 << (bound_bits - 1):
        raise AssertionError("recovered answer exceeds the certified interval")
    return scalar * signed, {
        "backend": "enumeration reference; not the subexponential backend",
        "edge_count": network.edge_count,
        "active_vertices": len(active),
        "isolated_scalar_vertices": len(network.tensors) - len(active),
        "answer_bound_bits": bound_bits,
        "CRT_search_cap": search_cap,
        "modular_queries": query_count,
        "CRT_modulus_bits": combined_modulus.bit_length(),
        "root_precision_bits_max": precision_max,
        "truncation_length_max": truncation_max,
    }


def clear_denominators(network: Network) -> tuple[Network, int]:
    """Use one common denominator per vertex and keep their product outside."""
    network.validate()
    denominator = 1
    integer_tensors = []
    for tensor in network.tensors:
        values = tuple(Fraction(value) for value in tensor.values)
        local = 1
        for value in values:
            local = lcm(local, value.denominator)
        denominator *= local
        integer_tensors.append(Tensor(
            tensor.edges,
            tuple(value.numerator * (local // value.denominator) for value in values)
        ))
    return Network(network.edge_count, tuple(integer_tensors)), denominator


def contract_rational_reference(network: Network) -> tuple[Fraction, dict]:
    integer_network, denominator = clear_denominators(network)
    numerator, stats = contract_integer_reference(integer_network)
    stats["cleared_denominator_bits"] = denominator.bit_length()
    return Fraction(numerator, denominator), stats


def network_from_json(data: dict) -> Network:
    """Integers may be JSON integers or decimal strings; rationals use 'a/b'."""
    tensors = []
    for tensor in data["tensors"]:
        values = tuple(Fraction(value) if isinstance(value, str) and "/" in value
                       else int(value) for value in tensor["values"])
        tensors.append(Tensor(tuple(tensor["edges"]), values))
    result = Network(int(data["edge_count"]), tuple(tensors))
    result.validate()
    return result


def main() -> None:
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", type=Path, help="JSON network file")
    args = parser.parse_args()
    network = network_from_json(json.loads(args.network.read_text()))
    value, stats = contract_rational_reference(network)
    print(json.dumps({"numerator": str(value.numerator),
                      "denominator": str(value.denominator),
                      "statistics": stats}, indent=2))


if __name__ == "__main__":
    main()
