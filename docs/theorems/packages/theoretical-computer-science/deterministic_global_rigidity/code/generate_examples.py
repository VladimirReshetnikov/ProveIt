#!/usr/bin/env python3
"""Regenerate the finite, exact examples accompanying the research paper.

This is a small demonstration generator, NOT an implementation of the
asymptotic PIT/hitting-set algorithm. The displayed positions are fixed explicit
integer points. Stresses are computed by exact rational nullspace elimination.
If a stress space has more than one basis vector, a bounded deterministic list
of at most 128 coefficient choices is considered; no probabilistic or generic
rank assertion follows from that finite search.
"""

from copy import deepcopy
from itertools import combinations, product
import json
from pathlib import Path

from exact_linear_algebra import (
    nullspace,
    primitive_integer_vector,
    rank,
    rigidity_matrix,
    stress_matrix,
    transpose,
)
from verify_certificate import SCHEMA, verify_certificate


ROOT = Path(__file__).resolve().parent.parent
EXAMPLES = ROOT / "examples"


def complete_edges(vertices):
    return sorted(combinations(vertices, 2))


def moment_curve(n, dimension):
    return [[index ** power for power in range(1, dimension + 1)] for index in range(n)]


def demo_stress(n, dimension, edges, positions):
    rigidity = rigidity_matrix(n, dimension, edges, positions)
    basis = [
        primitive_integer_vector(vector)
        for vector in nullspace(transpose(rigidity, ncols=n * dimension), ncols=len(edges))
    ]
    if not basis:
        return [0] * len(edges), 0, 1
    candidates = list(basis)
    if len(basis) > 1:
        for coefficients in product((0, 1, -1, 2), repeat=len(basis)):
            if not any(coefficients):
                continue
            candidates.append(primitive_integer_vector([
                sum(coefficient * vector[column] for coefficient, vector in zip(coefficients, basis))
                for column in range(len(edges))
            ]))
            if len(candidates) >= 128:
                break
    best = max(candidates, key=lambda candidate: rank(stress_matrix(n, edges, candidate)))
    return best, len(basis), len(candidates)


def definitions():
    wheel = sorted({*( (0, vertex) for vertex in range(1, 5) ), (1, 2), (2, 3), (3, 4), (1, 4)})
    wheel_positions = [[2, 2], [4, 2], [2, 4], [0, 2], [2, 0]]
    banana = sorted(set(complete_edges([0, 1, 2, 3, 4]) + complete_edges([0, 1, 5, 6, 7])) - {(0, 1)})
    return [
        {
            "slug": "k4_d2", "name": "K4 in dimension 2", "n": 4, "dimension": 2,
            "edges": complete_edges(range(4)), "positions": moment_curve(4, 2), "expect": True,
            "structural_note": "A complete graph. The exact certificate is sufficient to establish generic global rigidity.",
        },
        {
            "slug": "k5_d3", "name": "K5 in dimension 3", "n": 5, "dimension": 3,
            "edges": complete_edges(range(5)), "positions": moment_curve(5, 3), "expect": True,
            "structural_note": "A complete graph. The exact certificate is sufficient to establish generic global rigidity.",
        },
        {
            "slug": "wheel_w5_d2", "name": "Five-vertex wheel W5 in dimension 2", "n": 5, "dimension": 2,
            "edges": wheel, "positions": wheel_positions, "expect": True,
            "structural_note": "A noncomplete globally rigid graph; W5 means one hub and a four-vertex rim.",
        },
        {
            "slug": "cone_wheel_w5_d3", "name": "Cone over W5 in dimension 3", "n": 6, "dimension": 3,
            "edges": sorted(wheel + [(vertex, 5) for vertex in range(5)]),
            "positions": [point + [0] for point in wheel_positions] + [[2, 2, 1]], "expect": True,
            "structural_note": "A noncomplete three-dimensional example. The cone edges can carry zero stress while the full stress rank is attained.",
        },
        {
            "slug": "k4_minus_edge_d2", "name": "K4 minus one edge in dimension 2", "n": 4, "dimension": 2,
            "edges": [edge for edge in complete_edges(range(4)) if edge != (2, 3)],
            "positions": moment_curve(4, 2), "expect": False,
            "structural_note": "The achieved rigidity rank is the universal target and m equals that target; hence the generic stress space is zero. The stress characterization proves this graph is not generically globally rigid.",
        },
        {
            "slug": "triangular_bipyramid_d3", "name": "Triangular bipyramid K5 minus one edge in dimension 3", "n": 5, "dimension": 3,
            "edges": [edge for edge in complete_edges(range(5)) if edge != (3, 4)],
            "positions": moment_curve(5, 3), "expect": False,
            "structural_note": "The achieved rigidity rank is the universal target and m equals that target; hence the generic stress space is zero. Equivalently, the two apices can be reflected independently through the common triangle.",
        },
        {
            "slug": "k5_5_d3", "name": "Complete bipartite K5,5 in dimension 3", "n": 10, "dimension": 3,
            "edges": [(left, right) for left in range(5) for right in range(5, 10)],
            "positions": [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1],
                          [2, 3, 5], [7, 11, 13], [17, 19, 23], [29, 31, 37], [41, 43, 47]],
            "expect": False,
            "structural_note": "The observed maximal rigidity rank is 24 and the stress space is one-dimensional. Generically, affine dependence vectors a,b of the two parts give the nonzero stress matrix with off-diagonal blocks ab^T and ba^T and zero diagonal blocks; its rank is 2, below the required 6. This structural argument, not sample failure alone, proves nonglobal rigidity.",
        },
        {
            "slug": "double_banana_d3", "name": "Double banana in dimension 3", "n": 8, "dimension": 3,
            "edges": banana, "positions": moment_curve(8, 3), "expect": False,
            "structural_note": "Two K5-minus-edge graphs share their two nonadjacent poles. A relative rotation about the pole line gives a generic hinge flex, proving failure of generic local and hence global rigidity. The exact displayed rigidity rank is 17 rather than 18.",
        },
    ]


def malformed_cases(valid):
    result = []
    corrupt = deepcopy(valid)
    corrupt["stress"][0] += 1
    result.append(("incorrect_stress", corrupt, "equilibrium"))
    collapsed = deepcopy(valid)
    collapsed["positions"] = [[0, 0] for _ in range(4)]
    result.append(("low_affine_span", collapsed, "affine_span"))
    duplicate = deepcopy(valid)
    duplicate["edges"].append(duplicate["edges"][0])
    duplicate["stress"].append(0)
    result.append(("duplicate_edge", duplicate, "input"))
    floating = deepcopy(valid)
    floating["positions"][0][0] = 0.0
    result.append(("floating_point_coordinate", floating, "input"))
    outside = deepcopy(valid)
    outside["edges"][0] = [0, 99]
    result.append(("out_of_range_edge", outside, "input"))
    wrong_length = deepcopy(valid)
    wrong_length["stress"].pop()
    result.append(("wrong_stress_length", wrong_length, "input"))
    wrong_schema = deepcopy(valid)
    wrong_schema["schema"] = "unknown"
    result.append(("wrong_schema", wrong_schema, "input"))
    bad_rational = deepcopy(valid)
    bad_rational["positions"][0][0] = "1/0"
    result.append(("zero_rational_denominator", bad_rational, "input"))
    return result


def main():
    EXAMPLES.mkdir(parents=True, exist_ok=True)
    results = {
        "description": "Exact finite demonstrations and adversarial certificate checks; not an implementation or benchmark of the asymptotic PIT algorithm.",
        "arithmetic": "Python standard-library fractions.Fraction, exact integer/rational elimination",
        "randomness_used": False,
        "examples": [],
        "malformed_certificate_tests": [],
    }
    valid_seed = None
    for specification in definitions():
        n, dimension, edges, positions = (specification[key] for key in ("n", "dimension", "edges", "positions"))
        stress, nullity, candidate_count = demo_stress(n, dimension, edges, positions)
        document = {
            "schema": SCHEMA, "name": specification["name"], "n": n, "dimension": dimension,
            "edges": [list(edge) for edge in edges], "positions": positions, "stress": stress,
            "example_metadata": {
                "expected_acceptance": specification["expect"],
                "structural_note": specification["structural_note"],
                "generator": "fixed explicit integer positions plus exact rational nullspace computation",
                "interpretation": "Acceptance certifies the graph's generic global rigidity; rejection of a candidate alone does not certify its negation.",
            },
        }
        check = verify_certificate(document)
        if check["accepted"] != specification["expect"]:
            raise AssertionError(f"unexpected certificate result for {specification['slug']}: {check}")
        if specification["slug"] == "k5_5_d3":
            assert check["checks"]["rigidity_rank"]["observed"] == 24
            assert check["checks"]["stress_rank"]["observed"] == 2
        if specification["slug"] == "double_banana_d3":
            assert check["checks"]["rigidity_rank"]["observed"] == 17
        path = EXAMPLES / f"{specification['slug']}.json"
        path.write_text(json.dumps(document, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        results["examples"].append({
            "file": f"examples/{path.name}", "expected_acceptance": specification["expect"],
            "expectation_met": check["accepted"] == specification["expect"],
            "stress_space_dimension_at_displayed_point": nullity,
            "finite_stress_candidates_tried": candidate_count,
            "verification": check,
        })
        if valid_seed is None and check["accepted"]:
            valid_seed = document
    for name, malformed, intended_failure in malformed_cases(valid_seed):
        check = verify_certificate(malformed)
        assert not check["accepted"], f"malformed certificate {name} was incorrectly accepted"
        if intended_failure == "input":
            assert not check["input_valid"]
        else:
            assert not check["checks"][intended_failure]["passed"]
        results["malformed_certificate_tests"].append({
            "name": name, "expected_acceptance": False, "expectation_met": True,
            "intended_failure": intended_failure, "verification": check,
        })
    rational = deepcopy(valid_seed)
    rational["positions"] = [[f"{entry}/2" for entry in row] for row in rational["positions"]]
    rational_check = verify_certificate(rational)
    assert rational_check["accepted"], "exact rational coordinate support failed"
    results["exact_rational_positive_test"] = rational_check
    results["summary"] = {
        "positive_examples_accepted": sum(item["expected_acceptance"] for item in results["examples"]),
        "negative_candidates_rejected": sum(not item["expected_acceptance"] for item in results["examples"]),
        "malformed_candidates_rejected": len(results["malformed_certificate_tests"]),
        "exact_rational_positive_test_passed": rational_check["accepted"],
        "all_expectations_met": True,
    }
    output = ROOT / "verification_results.json"
    output.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(results["summary"], indent=2, sort_keys=True))
    print(f"Wrote {len(results['examples'])} examples and {output.name}.")


if __name__ == "__main__":
    main()
