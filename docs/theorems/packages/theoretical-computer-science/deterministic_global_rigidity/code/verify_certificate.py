#!/usr/bin/env python3
"""Verify a sufficient certificate of GRAPH generic global rigidity.

Usage:
    python3 verify_certificate.py ../examples/k4_d2.json
    python3 verify_certificate.py ../examples/k4_d2.json --output check.json

Only Python's standard library is used. Integers and exact rational strings such
as "3/7" are accepted; floating-point numbers are rejected. The proof of why the
checks suffice is in the accompanying paper and in Gortler--Healy--Thurston's
maximal-rigidity-rank stress-chart argument.

Acceptance does NOT assert that the displayed rational framework is itself
globally rigid. Rejection of a candidate certificate does NOT generally prove
that its graph is not generically globally rigid.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import re
import sys

from exact_linear_algebra import (
    equilibrium_residual,
    rank,
    rigidity_matrix,
    stress_matrix,
)


SCHEMA = "generic-global-rigidity-certificate-v1"
ACCEPTED_MEANING = (
    "The graph is generically globally rigid in the stated Euclidean dimension. "
    "This does not assert global rigidity of the particular displayed integer "
    "or rational framework."
)
REJECTION_MEANING = (
    "This candidate is not a valid YES certificate. Its rejection alone does "
    "not prove that the graph is not generically globally rigid."
)


def exact_number(value):
    if isinstance(value, int) and not isinstance(value, bool):
        return Fraction(value)
    if isinstance(value, str) and re.fullmatch(r"[+-]?\d+(?:/[+-]?\d+)?", value):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as error:
            raise ValueError("invalid exact rational value") from error
    raise ValueError("all numerical entries must be integers or exact rational strings")


def integer(value, name):
    if not isinstance(value, int) or isinstance(value, bool):
        raise ValueError(f"{name} must be an integer")
    return value


def parse_certificate(document):
    if not isinstance(document, dict):
        raise ValueError("certificate must be a JSON object")
    if document.get("schema") != SCHEMA:
        raise ValueError(f"schema must be {SCHEMA!r}")
    n = integer(document.get("n"), "n")
    dimension = integer(document.get("dimension"), "dimension")
    if dimension < 1 or n < dimension + 2:
        raise ValueError("this stress-certificate format requires dimension >= 1 and n >= dimension + 2")
    edges = document.get("edges")
    if not isinstance(edges, list):
        raise ValueError("edges must be a list")
    checked_edges = []
    for edge in edges:
        if not isinstance(edge, list) or len(edge) != 2:
            raise ValueError("each edge must be a two-integer list")
        left, right = (integer(value, "edge endpoint") for value in edge)
        if not 0 <= left < right < n:
            raise ValueError("each edge must satisfy 0 <= left < right < n")
        checked_edges.append((left, right))
    if len(set(checked_edges)) != len(checked_edges):
        raise ValueError("duplicate edges are forbidden")
    positions = document.get("positions")
    if not isinstance(positions, list) or len(positions) != n:
        raise ValueError("positions must contain one row per vertex")
    if any(not isinstance(row, list) or len(row) != dimension for row in positions):
        raise ValueError("each position must have exactly dimension entries")
    positions = [[exact_number(value) for value in row] for row in positions]
    stress = document.get("stress")
    if not isinstance(stress, list) or len(stress) != len(checked_edges):
        raise ValueError("stress must have one entry per edge, in the same order")
    stress = [exact_number(value) for value in stress]
    return n, dimension, checked_edges, positions, stress


def verify_certificate(document):
    result = {
        "accepted": False,
        "input_valid": False,
        "meaning": REJECTION_MEANING,
        "checks": {},
        "errors": [],
    }
    try:
        n, dimension, edges, positions, stress = parse_certificate(document)
    except ValueError as error:
        result["errors"].append(str(error))
        return result
    result["input_valid"] = True
    result["name"] = document.get("name", "unnamed")
    result["n"] = n
    result["dimension"] = dimension
    result["m"] = len(edges)
    rigidity = rigidity_matrix(n, dimension, edges, positions)
    omega = stress_matrix(n, edges, stress)
    affine_rank = rank([[Fraction(1), *position] for position in positions])
    rigidity_rank = rank(rigidity, ncols=n * dimension)
    omega_rank = rank(omega)
    target_rigidity = dimension * n - dimension * (dimension + 1) // 2
    target_stress = n - dimension - 1
    residual = equilibrium_residual(rigidity, stress, ncols=n * dimension)
    equilibrium_ok = all(value == 0 for value in residual)
    result["checks"] = {
        "affine_span": {
            "observed_augmented_rank": affine_rank,
            "required_augmented_rank": dimension + 1,
            "passed": affine_rank == dimension + 1,
        },
        "rigidity_rank": {
            "observed": rigidity_rank,
            "required": target_rigidity,
            "passed": rigidity_rank == target_rigidity,
        },
        "equilibrium": {
            "passed": equilibrium_ok,
            "nonzero_residual_entries": [
                {"column": column, "value": str(value)}
                for column, value in enumerate(residual) if value
            ],
        },
        "stress_rank": {
            "observed": omega_rank,
            "required": target_stress,
            "passed": omega_rank == target_stress,
        },
    }
    for name, check in result["checks"].items():
        if not check["passed"]:
            result["errors"].append(f"failed check: {name}")
    result["accepted"] = not result["errors"]
    if result["accepted"]:
        result["meaning"] = ACCEPTED_MEANING
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--output", type=Path, help="also write the exact check result to this JSON file")
    args = parser.parse_args(argv)
    try:
        document = json.loads(args.certificate.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        print(json.dumps({"accepted": False, "input_valid": False, "errors": [str(error)]}, indent=2))
        return 2
    result = verify_certificate(document)
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return 0 if result["accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
