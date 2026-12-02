#!/usr/bin/env python3
"""Exact checks for the star-conversion hardness construction.

No numerical logarithms and no external packages are used. This verifies finite
compiler identities and examples, not the assumed spectral theorems or a Lean
formalization. Programs denote tensors through + = direct sum, * = tensor
product, 1 = scalar tensor, and z_i = a binary center-to-leaf wire.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


class Program:
    def __init__(self, variables):
        self.variables = variables
        self.nodes = []
        self.index = {}
        self.zero = self.node("const", 0)
        self.one = self.node("const", 1)
        self.two = self.node("const", 2)
        self.z = [self.node("wire", i) for i in range(variables)]

    def node(self, *value):
        if value not in self.index:
            self.index[value] = len(self.nodes)
            self.nodes.append(value)
        return self.index[value]

    def add(self, a, b):
        if a == self.zero:
            return b
        if b == self.zero:
            return a
        return self.node("add", a, b)

    def mul(self, a, b):
        if self.zero in (a, b):
            return self.zero
        if a == self.one:
            return b
        if b == self.one:
            return a
        return self.node("mul", a, b)

    def pair_add(self, ab, cd):
        a, b = ab
        c, d = cd
        return self.add(a, c), self.add(b, d)

    def pair_mul(self, ab, cd):
        a, b = ab
        c, d = cd
        return (self.add(self.mul(a, c), self.mul(b, d)),
                self.add(self.mul(a, d), self.mul(b, c)))

    def pair_product(self, factors):
        if not factors:
            return self.one, self.zero
        if len(factors) == 1:
            return factors[0]
        middle = len(factors) // 2
        return self.pair_mul(self.pair_product(factors[:middle]),
                             self.pair_product(factors[middle:]))

    def evaluate(self, point):
        values = []
        for node in self.nodes:
            op = node[0]
            if op == "const":
                values.append(node[1])
            elif op == "wire":
                values.append(point[node[1]])
            elif op == "add":
                values.append(values[node[1]] + values[node[2]])
            else:
                values.append(values[node[1]] * values[node[2]])
        return values

    def expanded_formula_sizes(self):
        sizes = []
        for node in self.nodes:
            sizes.append(1 if node[0] in ("const", "wire")
                         else 1 + sizes[node[1]] + sizes[node[2]])
        return sizes

    def polynomials(self):
        def add(a, b):
            result = dict(a)
            for key, value in b.items():
                result[key] = result.get(key, 0) + value
            return {key: value for key, value in result.items() if value}

        def mul(a, b):
            result = {}
            for x, cx in a.items():
                for y, cy in b.items():
                    key = tuple(u + v for u, v in zip(x, y))
                    result[key] = result.get(key, 0) + cx * cy
            return result

        result = []
        zero_key = (0,) * self.variables
        for node in self.nodes:
            if node[0] == "const":
                result.append({zero_key: node[1]} if node[1] else {})
            elif node[0] == "wire":
                key = tuple(int(i == node[1]) for i in range(self.variables))
                result.append({key: 1})
            elif node[0] == "add":
                result.append(add(result[node[1]], result[node[2]]))
            else:
                result.append(mul(result[node[1]], result[node[2]]))
        return result


def compile_formula(m, clauses):
    assert m >= 1 and len(clauses) >= 1
    for clause in clauses:
        assert len(clause) <= 3
        assert len(set(map(abs, clause))) == len(clause)
        assert all(1 <= abs(literal) <= m for literal in clause)
    p = Program(m + 1)
    factors = [(z, p.one) for z in p.z]
    factors += [(p.z[i], p.z[j]) for i in range(m + 1)
                for j in range(i + 1, m + 1)]
    vandermonde = p.pair_product(factors)
    mask = p.pair_mul(vandermonde, vandermonde)
    h = (p.zero, p.one)
    for clause in clauses:
        false_indicators = [(p.two, p.z[lit - 1]) if lit > 0
                            else (p.z[-lit - 1], p.one) for lit in clause]
        value = p.pair_product(false_indicators)
        value = (p.mul(p.two, value[0]), p.mul(p.two, value[1]))
        h = p.pair_add(h, value)
    signed = p.pair_mul(mask, h)
    roots = p.add(p.two, signed[0]), p.add(p.two, signed[1])
    return p, roots, mask, h


def partitions(n):
    def extend(prefix):
        if len(prefix) == n:
            yield tuple(prefix)
            return
        for block in range(max(prefix) + 2):
            yield from extend(prefix + [block])
    yield from extend([0])


def substitute_grouping(polynomial, partition):
    # Root party is 0. Leaf i has original party i+1.
    noncentral_blocks = max(partition)
    result = {}
    for powers, coefficient in polynomial.items():
        key = [0] * noncentral_blocks
        for i, exponent in enumerate(powers):
            block = partition[i + 1]
            if block:
                key[block - 1] += exponent
        key = tuple(key)
        result[key] = result.get(key, 0) + coefficient
    return result


def satisfies(clauses, assignment):
    return all(any(assignment[abs(lit) - 1] == (lit > 0) for lit in clause)
               for clause in clauses)


def explicit_h(clauses, point):
    total = 0
    for clause in clauses:
        value = 1
        for lit in clause:
            value *= 2 - point[lit - 1] if lit > 0 else point[-lit - 1] - 1
        total += value
    return 2 * total - 1


def witness_point(m, clauses, assignment):
    B = 8 * m * (len(clauses) + 1)
    point = [2 - Fraction(i + 1, B) if assignment[i]
             else 1 + Fraction(i + 1, B) for i in range(m)]
    return B, point + [Fraction(2)]


def rational_summary(x):
    x = Fraction(x)
    return {"numerator_bits": abs(x.numerator).bit_length(),
            "denominator_bits": x.denominator.bit_length(),
            "exact": str(x)}


def verify_case(name, m, clauses):
    p, (u_root, v_root), mask, h = compile_formula(m, clauses)
    L = len(clauses)
    q = (m + 2) * (m + 1) // 2
    B = 8 * m * (L + 1)
    bound = 2 + (54 * L + 1) * 2 ** (4 * q + 3)
    M0 = 2 + 16 ** q * (128 * L + 1)
    gamma = Fraction(1, 4 * B ** (2 * q) * M0 ** 2)

    dimensions = []
    for vertex in range(m + 2):
        point = [2] * (m + 1) if vertex == 0 else [1] * (m + 1)
        if vertex:
            point[vertex - 1] = 2
        vals = p.evaluate(point)
        assert vals[u_root] == vals[v_root] and 2 <= vals[u_root] <= bound
        dimensions.append(vals[u_root])
    at_one = p.evaluate([1] * (m + 1))
    assert at_one[u_root] == at_one[v_root]

    all_poly = p.polynomials()
    U, V = all_poly[u_root], all_poly[v_root]
    assert max(map(sum, U)) <= 2 * q + 3
    assert max(map(sum, V)) <= 2 * q + 3
    assert sum(U.values()) + sum(V.values()) <= 4 + 4 ** q * (54 * L + 1)
    grouped_checks = 0
    for pi in partitions(m + 2):
        if max(pi) + 1 < m + 2:
            assert substitute_grouping(U, pi) == substitute_grouping(V, pi)
            grouped_checks += 1

    assignments = list(product((False, True), repeat=m))
    sat = [a for a in assignments if satisfies(clauses, a)]
    spectral_checks = 0
    first_forward = None
    for assignment in assignments:
        vertex = [1 + int(a) for a in assignment] + [2]
        vals_vertex = p.evaluate(vertex)
        hv = vals_vertex[h[0]] - vals_vertex[h[1]]
        assert (hv == -1) == satisfies(clauses, assignment)
        assert hv == explicit_h(clauses, vertex)
        _, point = witness_point(m, clauses, assignment)
        values = p.evaluate(point)
        D = values[mask[0]] - values[mask[1]]
        H = values[h[0]] - values[h[1]]
        u, v = values[u_root], values[v_root]
        assert H == explicit_h(clauses, point)
        assert u - v == D * H
        assert D >= Fraction(1, B ** (2 * q))
        assert 2 <= u <= M0 and 2 <= v <= M0
        assert len(set(point + [Fraction(1)])) == m + 2
        if satisfies(clauses, assignment):
            assert H <= -Fraction(3, 4) and v > u
            gap = (v - u) / (v * v)
            assert gap >= gamma
            if first_forward is None:
                first_forward = {"assignment": list(map(int, assignment)),
                                 "wire_values": list(map(str, point)),
                                 "source_value": rational_summary(u),
                                 "target_value": rational_summary(v),
                                 "rational_rate_gap": rational_summary(gap)}
        spectral_checks += 1

    reverse_assignment = [False] * m
    for literal in clauses[0]:
        reverse_assignment[abs(literal) - 1] = literal < 0
    _, point = witness_point(m, clauses, reverse_assignment)
    values = p.evaluate(point)
    H = values[h[0]] - values[h[1]]
    u, v = values[u_root], values[v_root]
    assert H >= Fraction(1, 2) and u > v
    reverse_gap = (u - v) / (u * u)
    assert reverse_gap >= gamma

    sizes = p.expanded_formula_sizes()
    result = {"name": name, "variables": m, "clauses": clauses,
              "satisfying_assignments": len(sat),
              "predicted_forward_rate_one": not sat,
              "parties": m + 2, "mask_linear_factors": q,
              "dag_nodes": len(p.nodes),
              "formula_nodes_two_outputs": sizes[u_root] + sizes[v_root],
              "dimensions": list(map(str, dimensions)),
              "max_dimension_bits": max(dimensions).bit_length(),
              "common_branches": str(at_one[u_root]),
              "expanded_monomials": [len(U), len(V)],
              "proper_groupings_checked": grouped_checks,
              "rational_spectral_checks": spectral_checks,
              "guaranteed_gap": rational_summary(gamma),
              "forward_certificate": first_forward,
              "reverse_certificate": {
                  "assignment": list(map(int, reverse_assignment)),
                  "wire_values": list(map(str, point)),
                  "H": str(H),
                  "rational_rate_gap": rational_summary(reverse_gap)},
              "status": "PASS"}
    artifact = {"meaning": "add is tensor direct sum; mul is tensor product; wire i is binary E_(0,i+1); last leaf is *; const k is k scalar branches",
                "variables": m, "clauses": clauses,
                "parties": m + 2, "nodes": p.nodes,
                "source_root": u_root, "target_root": v_root}
    return result, artifact


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-dir", type=Path,
                        default=Path(__file__).resolve().parent.parent / "outputs")
    args = parser.parse_args()
    full3 = [[(i + 1) * sign for i, sign in enumerate(signs)]
             for signs in product((-1, 1), repeat=3)]
    cases = [
        ("one_variable_sat", 1, [[1]]),
        ("one_variable_unsat", 1, [[1], [-1]]),
        ("two_variables_sat", 2, [[1, 2], [-1, 2], [1, -2]]),
        ("two_variables_unsat", 2, [[1, 2], [1, -2], [-1, 2], [-1, -2]]),
        ("three_variables_sat", 3, full3[:-1]),
        ("three_variables_unsat", 3, full3),
    ]
    results = []
    example = None
    for name, m, clauses in cases:
        result, artifact = verify_case(name, m, clauses)
        results.append(result)
        if name == "two_variables_sat":
            example = artifact
        print(f"PASS {name}: {result['proper_groupings_checked']} proper groupings, "
              f"{result['rational_spectral_checks']} rational witnesses, "
              f"{result['dag_nodes']} DAG nodes", flush=True)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    report = {"status": "PASS", "arithmetic": "exact integers and fractions",
              "scope": "Finite compiler and certificate checks; not verification of assumed spectral theorems or a formal proof assistant check",
              "cases": results,
              "totals": {"cases": len(results),
                         "proper_groupings": sum(r["proper_groupings_checked"] for r in results),
                         "rational_witnesses": sum(r["rational_spectral_checks"] for r in results)}}
    (args.out_dir / "star_conversion.json").write_text(json.dumps(report, indent=2) + "\n")
    (args.out_dir / "star_example_program.json").write_text(json.dumps(example, indent=2) + "\n")
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
