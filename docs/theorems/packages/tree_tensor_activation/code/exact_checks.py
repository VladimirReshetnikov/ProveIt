#!/usr/bin/env python3
"""Exact checks for the tree tensor activation manuscript.

Usage, from the package root:
    python3 code/exact_checks.py
    python3 code/exact_checks.py --output data/checks.json

Only Python's standard library is used. This script checks the proposed
constructive local maps, integer counting identities, selected matrix
flattening ranks over Q and finite fields, and the power inequalities in
two explicit cyclic-catalyst constructions. It does not search over all
linear maps or compute tensor subrank independently of the proved upper
bound. Sparse witness checks take place over the integers: every retained
diagonal coefficient is exactly one, so the same witnesses work over every
field.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import json
from math import comb, factorial
from pathlib import Path


def compositions(total: int, parts: int):
    """Yield all weak compositions of total into parts entries."""
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def multinomial(counts):
    answer = factorial(sum(counts))
    for count in counts:
        answer //= factorial(count)
    return answer


def tree_library_subrank(dimensions, multiplicities, power: int) -> int:
    """Evaluate the theorem's exact finite-power formula using integers.

    dimensions[j][e] is the positive integer dimension on edge e in mode j;
    multiplicities[j] is the number of globally tagged copies of mode j.
    """
    modes = len(dimensions)
    assert modes > 0 and len(multiplicities) == modes
    edge_count = len(dimensions[0])
    assert edge_count > 0 and power >= 0
    assert all(len(row) == edge_count for row in dimensions)
    assert all(x >= 1 for row in dimensions for x in row)
    assert all(x >= 1 for x in multiplicities)
    answer = 0
    for counts in compositions(power, modes):
        coefficient = multinomial(counts)
        for mode, count in enumerate(counts):
            coefficient *= multiplicities[mode] ** count
        capacities = [
            int_product(dimensions[mode][edge] ** counts[mode]
                        for mode in range(modes))
            for edge in range(edge_count)
        ]
        answer += coefficient * min(capacities)
    return answer


def int_product(values):
    answer = 1
    for value in values:
        answer *= value
    return answer


def switch_subrank(edge_count: int, wire_dimension: int, power: int) -> int:
    """Specialized exact formula for one available wire per mode."""
    return sum(multinomial(counts) * wire_dimension ** min(counts)
               for counts in compositions(power, edge_count))


def switch_dimensions(edge_count, wire_dimension):
    return [[wire_dimension if mode == edge else 1
             for edge in range(edge_count)]
            for mode in range(edge_count)]


def path_edges(edge_count):
    return [(v, v + 1) for v in range(edge_count)]


def star_edges(edge_count):
    return [(0, v + 1) for v in range(edge_count)]


def validate_tree(vertex_count, edges):
    assert vertex_count >= 2 and len(edges) == vertex_count - 1
    adjacency = [[] for _ in range(vertex_count)]
    for u, v in edges:
        assert 0 <= u < vertex_count and 0 <= v < vertex_count and u != v
        adjacency[u].append(v)
        adjacency[v].append(u)
    visited = {0}
    pending = [0]
    while pending:
        for neighbor in adjacency[pending.pop()]:
            if neighbor not in visited:
                visited.add(neighbor)
                pending.append(neighbor)
    assert len(visited) == vertex_count


def base_library_support(vertex_count, edges, dimensions, multiplicities):
    """List the coefficient-one support, with globally tagged local bases.

    A local basis label is (mode, copy, tuple of incident edge labels),
    where incident edges are ordered by their index in edges.
    """
    validate_tree(vertex_count, edges)
    incident = [[edge for edge, endpoints in enumerate(edges)
                 if vertex in endpoints]
                for vertex in range(vertex_count)]
    support = []
    for mode, row in enumerate(dimensions):
        for copy in range(multiplicities[mode]):
            for labels in product(*(range(dimension) for dimension in row)):
                support.append(tuple(
                    (mode, copy, tuple(labels[edge] for edge in incident[vertex]))
                    for vertex in range(vertex_count)))
    assert len(set(support)) == len(support)
    return support, incident


def local_equality_map(local_basis, incident_edges, dimensions):
    """The manuscript's explicit local restriction, in mixed-radix form.

    A nonzero output is (global block sequence, common edge-word integer).
    None denotes a basis vector sent to zero. The map sees only one party.
    """
    sequence = tuple((entry[0], entry[1]) for entry in local_basis)
    modes = [entry[0] for entry in local_basis]
    edge_count = len(dimensions[0])
    capacities = [int_product(dimensions[mode][edge] for mode in modes)
                  for edge in range(edge_count)]
    limit = min(capacities)
    edge_words = []
    for local_index, edge in enumerate(incident_edges):
        word = 0
        for entry in local_basis:
            mode, _copy, labels = entry
            word = word * dimensions[mode][edge] + labels[local_index]
        edge_words.append(word)
    if len(set(edge_words)) != 1 or edge_words[0] >= limit:
        return None
    return sequence, edge_words[0]


def verify_sparse_restriction(vertex_count, edges, dimensions,
                              multiplicities, power):
    """Enumerate the input support and apply only the proposed local maps."""
    base, incident = base_library_support(vertex_count, edges, dimensions,
                                          multiplicities)
    diagonal_coefficients = Counter()
    input_terms = 0
    killed_terms = 0
    for input_factors in product(base, repeat=power):
        input_terms += 1
        local_bases = tuple(tuple(factor[vertex] for factor in input_factors)
                            for vertex in range(vertex_count))
        output = tuple(local_equality_map(local_bases[vertex],
                                         incident[vertex], dimensions)
                       for vertex in range(vertex_count))
        if any(value is None for value in output):
            killed_terms += 1
            continue
        assert all(value == output[0] for value in output), "Off-diagonal output"
        diagonal_coefficients[output[0]] += 1
    expected = tree_library_subrank(dimensions, multiplicities, power)
    assert all(coefficient == 1 for coefficient in diagonal_coefficients.values())
    assert len(diagonal_coefficients) == expected
    assert input_terms == len(base) ** power
    assert killed_terms + expected == input_terms
    return {
        "input_nonzero_coefficients": input_terms,
        "retained_diagonal_coefficients": expected,
        "killed_coefficients": killed_terms,
        "off_diagonal_coefficients": 0,
        "every_retained_coefficient_is_one": True,
    }


def tensor_power_support(base, power):
    """Kronecker support for a coefficient-one tensor with distinct terms."""
    parties = len(base[0])
    return [tuple(tuple(factor[party] for factor in factors)
                  for party in range(parties))
            for factors in product(base, repeat=power)]


def sparse_rank(rows, modulus=None):
    """Exact Gaussian elimination of sparse rows over Q or F_modulus."""
    basis = {}
    for raw in rows:
        if modulus is None:
            row = {key: Fraction(value) for key, value in raw.items() if value}
        else:
            row = {key: value % modulus for key, value in raw.items()
                   if value % modulus}
        while row:
            pivot = min(row)
            coefficient = row[pivot]
            if pivot not in basis:
                inverse = (1 / coefficient if modulus is None
                           else pow(coefficient, -1, modulus))
                basis[pivot] = {
                    key: value * inverse if modulus is None
                    else value * inverse % modulus
                    for key, value in row.items()
                }
                break
            old = basis[pivot]
            for key, value in old.items():
                updated = row.get(key, 0) - coefficient * value
                if modulus is not None:
                    updated %= modulus
                if updated:
                    row[key] = updated
                else:
                    row.pop(key, None)
    return len(basis)


def flattening_rank(support, selected_parties, modulus=None):
    selected_parties = tuple(selected_parties)
    other_parties = tuple(party for party in range(len(support[0]))
                          if party not in selected_parties)
    rows = defaultdict(lambda: defaultdict(int))
    for entry in support:
        left = tuple(entry[party] for party in selected_parties)
        right = tuple(entry[party] for party in other_parties)
        rows[left][right] += 1
    return sparse_rank(rows.values(), modulus)


def equal_flattening_pair(q):
    """The explicit X_q,Y_q pair from the manuscript, in A,B,C order."""
    x = [(i, i - 1, 0) for i in range(1, q + 1)]
    x += [(0, q + j - 1, j) for j in range(1, q + 1)]
    y = [(i, i, i) for i in range(q + 1)]
    y += [(0, q + j, j) for j in range(1, q)]
    assert len(x) == len(y) == 2 * q
    return x, y


def verify_equal_flattenings():
    reports = []
    for q in range(1, 5):
        x, y = equal_flattening_pair(q)
        for power in (1, 2):
            xp = tensor_power_support(x, power)
            yp = tensor_power_support(y, power)
            expected = [(q + 1) ** power, (2 * q) ** power, (q + 1) ** power]
            fields = {}
            for modulus in (None, 2, 3, 5):
                xr = [flattening_rank(xp, (party,), modulus)
                      for party in range(3)]
                yr = [flattening_rank(yp, (party,), modulus)
                      for party in range(3)]
                assert xr == yr == expected
                fields["Q" if modulus is None else f"F_{modulus}"] = xr
            retained = []
            for entry in yp:
                if all(index <= q for index in entry[1]):
                    assert entry[0] == entry[1] == entry[2]
                    retained.append(entry)
            assert len(retained) == (q + 1) ** power
            reports.append({
                "q": q, "power": power,
                "ranks_in_A_B_C_order": fields,
                "Y_diagonal_restriction_dimension": len(retained),
                "X_subrank_from_exact_formula": switch_subrank(2, q, power),
            })
    return reports


def verify_cyclic_catalyst(edge_count, q, source_power, d, cycle_length):
    """Check the endpoint restriction and the exact cyclic block identity.

    Let Y=X^(source_power), N=cycle_length. The catalyst is the direct sum
    of Y^(N-1-k) tensor Delta(d^k), k=0,...,N-1. Replacing Y^N by
    Delta(d^N) in Y tensor catalyst yields Delta(d) tensor catalyst.
    """
    available = switch_subrank(edge_count, q, source_power * cycle_length)
    requested = d ** cycle_length
    assert available >= requested
    # Store each block as (exponent of Y, exponent of d in its diagonal).
    catalyst = [(cycle_length - 1 - k, k) for k in range(cycle_length)]
    source_blocks = [(a + 1, b) for a, b in catalyst]
    target_blocks = [(a, b + 1) for a, b in catalyst]
    assert (cycle_length, 0) in source_blocks
    replaced = [(0, cycle_length) if block == (cycle_length, 0) else block
                for block in source_blocks]
    assert sorted(replaced) == sorted(target_blocks)
    return {
        "tree_edges": edge_count, "wire_dimension": q,
        "source_power_s": source_power, "extracted_dimension_d": d,
        "cycle_length_N": cycle_length,
        "endpoint_source_power_sN": source_power * cycle_length,
        "available_endpoint_subrank": available,
        "required_endpoint_diagonal": requested,
        "trimmed_diagonal_coordinates": available - requested,
        "catalyst_blocks_as_Y_power_and_d_exponent": catalyst,
        "cyclic_block_reordering_verified": True,
        "note": "Exact formula plus explicit diagonal trimming and block identity; no maximum-map search.",
    }


def verify_small_catalyst_sparse():
    """Explicit full sparse restriction for m=2,q=4,d=3,N=2.

    Here C=Y directsum Delta(3), Y=X_{path,4}. The source is
    Y^2 directsum (Y tensor Delta(3)); the target is
    (Delta(3) tensor Y) directsum Delta(9). Local block labels below
    retain the source's direct-sum information.
    """
    edges = path_edges(2)
    dimensions = switch_dimensions(2, 4)
    base, incident = base_library_support(3, edges, dimensions, [1, 1])
    # Enumerate the ten diagonal coordinates in the Y^2 endpoint map.
    endpoint_labels = []
    for sequence in product(range(2), repeat=2):
        count = min(sequence.count(0), sequence.count(1))
        for word in range(4 ** count):
            endpoint_labels.append((tuple((mode, 0) for mode in sequence), word))
    endpoint_index = {label: index for index, label in enumerate(endpoint_labels)}
    assert len(endpoint_index) == 10
    output = Counter()
    source_terms = 0
    # Source block Y^2 maps to the Delta(3) tensor Delta(3) target block.
    for factors in product(base, repeat=2):
        source_terms += 1
        mapped = []
        for party in range(3):
            label = local_equality_map(tuple(f[party] for f in factors),
                                       incident[party], dimensions)
            if label is None or endpoint_index[label] >= 9:
                mapped.append(None)
            else:
                index = endpoint_index[label]
                mapped.append(("diagonal_catalyst_block", index // 3, index % 3))
        if all(value is not None for value in mapped):
            output[tuple(mapped)] += 1
    # Source block Y tensor Delta(3) is reordered locally.
    for term in base:
        for diagonal in range(3):
            source_terms += 1
            output[tuple(("Y_catalyst_block", diagonal, term[party])
                         for party in range(3))] += 1
    target = Counter()
    for first in range(3):
        for second in range(3):
            target[tuple(("diagonal_catalyst_block", first, second)
                         for _ in range(3))] += 1
    for diagonal in range(3):
        for term in base:
            target[tuple(("Y_catalyst_block", diagonal, term[party])
                         for party in range(3))] += 1
    assert output == target
    assert all(coefficient == 1 for coefficient in output.values())
    return {"source_terms": source_terms, "target_terms": len(target),
            "entire_catalyst_return_tensor_verified": True,
            "coefficient_arithmetic": "integers"}


def run_all():
    sparse_reports = []
    for topology, edge_builder in (("path", path_edges), ("star", star_edges)):
        for edge_count in (2, 3, 4):
            for q in (2, 3):
                dimensions = switch_dimensions(edge_count, q)
                for power in (1, 2, 3, 4):
                    report = verify_sparse_restriction(
                        edge_count + 1, edge_builder(edge_count), dimensions,
                        [1] * edge_count, power)
                    expected = switch_subrank(edge_count, q, power)
                    assert expected == report["retained_diagonal_coefficients"]
                    if power < edge_count:
                        assert expected == edge_count ** power
                    if power == edge_count:
                        assert expected == edge_count ** edge_count + factorial(edge_count) * (q - 1)
                    sparse_reports.append({"topology": topology,
                                           "tree_edges": edge_count,
                                           "wire_dimension": q,
                                           "power": power, **report})
    general_cases = [
        ([[2, 3], [3, 2]], [1, 2]),
        ([[2, 1, 3], [1, 3, 2]], [1, 1]),
        ([[2, 2, 2], [3, 1, 1]], [1, 2]),
    ]
    general_reports = []
    for dimensions, multiplicities in general_cases:
        edge_count = len(dimensions[0])
        for power in (1, 2, 3):
            report = verify_sparse_restriction(
                edge_count + 1, star_edges(edge_count), dimensions,
                multiplicities, power)
            general_reports.append({"dimensions": dimensions,
                                    "multiplicities": multiplicities,
                                    "power": power, **report})
    catalysts = [verify_cyclic_catalyst(2, 4, 1, 3, 2),
                 verify_cyclic_catalyst(2, 2, 2, 7, 5)]
    return {
        "status": "all checks passed",
        "scope": {
            "exact_finite_formula": "Evaluated using unbounded integer arithmetic.",
            "restriction_witnesses": "Enumerated input support and applied separate explicit local maps.",
            "upper_bound": "Established by the manuscript's partition-rank proof, not by this script.",
            "field_independence": "Witness coefficients checked as integer ones; ranks separately checked over Q,F2,F3,F5.",
            "catalysts": "Full sparse tensor check for the small example; exact power bound and symbolic block identity for both.",
        },
        "counts": {"uniform_sparse_witnesses": len(sparse_reports),
                   "general_library_sparse_witnesses": len(general_reports),
                   "equal_flattening_pairs": 8,
                   "cyclic_catalysts": len(catalysts)},
        "uniform_sparse_witnesses": sparse_reports,
        "general_library_sparse_witnesses": general_reports,
        "equal_flattening_pairs": verify_equal_flattenings(),
        "cyclic_catalysts": catalysts,
        "small_catalyst_sparse_check": verify_small_catalyst_sparse(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    default_output = Path(__file__).resolve().parents[1] / "data" / "checks.json"
    parser.add_argument("--output", type=Path, default=default_output)
    args = parser.parse_args()
    result = run_all()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "counts": result["counts"],
                      "output": str(args.output.resolve())}, indent=2))


if __name__ == "__main__":
    main()
