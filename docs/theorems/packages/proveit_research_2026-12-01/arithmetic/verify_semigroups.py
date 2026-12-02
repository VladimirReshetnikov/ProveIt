#!/usr/bin/env python3
"""Exact finite checks for chow_generation.tex; Python standard library only.
The global bound 2*M/gcd(M,k) is justified by the paper's cyclic-kernel
lemma, so the corresponding Hilbert-basis searches are exhaustive.
This script verifies finite algebra; it does not construct algebraic cycles.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt
from pathlib import Path
import argparse
import json
import time

def compositions(total: int, parts: int):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest

def cyclic_hilbert(order: int, extension: int):
    weights = [a for a in range(order) if gcd(a, order) == 1]
    residual = order // gcd(order, extension)
    atoms = []
    accepted = 0
    candidates = 0
    for degree in range(2, 2 * residual + 1, 2):
        for u in compositions(degree, len(weights)):
            candidates += 1
            if sum(a * x for a, x in zip(weights, u)) * extension % order:
                continue
            accepted += 1
            if any(all(x <= y for x, y in zip(h, u)) for h in atoms):
                continue
            atoms.append(u)
    assert atoms
    cutoff = max(map(sum, atoms)) // 2
    assert cutoff == residual, (order, extension, cutoff, residual)
    pure = tuple(2 * residual if a == 1 else 0 for a in weights)
    assert pure in atoms
    assert all(sum(u) % 2 == 0 for u in atoms)
    assert all(
        sum(a * x for a, x in zip(weights, u)) * extension % order == 0
        for u in atoms
    )
    return {
        "order": order, "extension_degree": extension,
        "weights": weights, "residual_order": residual,
        "candidate_vectors": candidates, "invariant_vectors": accepted,
        "atom_count": len(atoms), "max_codimension": cutoff,
        "pure_lower_bound_atom": pure, "atoms": atoms,
    }

def add25(x, y):
    return ((x[0] + y[0]) % 5, (x[1] + y[1]) % 5)

def mul25(x, y):
    return ((x[0] * y[0] + 2 * x[1] * y[1]) % 5,
            (x[0] * y[1] + x[1] * y[0]) % 5)

def elliptic_point_count():
    elements = list(product(range(5), repeat=2))
    b = (1, 2)
    points = []
    for x in elements:
        rhs = add25(mul25(mul25(x, x), x), b)
        for y in elements:
            if mul25(y, y) == rhs:
                points.append((x, y))
    # Discriminant -432*b^2 is nonzero in characteristic 5.
    disc = mul25(((-432) % 5, 0), mul25(b, b))
    assert disc != (0, 0)
    count = 1 + len(points)
    trace = 26 - count
    assert count == 31 and trace == -5
    return {
        "field": "F5[u]/(u^2-2)",
        "curve": "y^2=x^3+(1+2u)",
        "discriminant": disc,
        "affine_points": points,
        "point_at_infinity": 1, "number_of_points": count,
        "trace": trace, "frobenius_polynomial": [1, 5, 25],
    }

def rank_table(n=6):
    base, geom, divisors = [], [], []
    for r in range(n + 1):
        base.append(sum(
            comb(n, a) * comb(n, b)
            for a in range(n + 1) for b in range(n + 1)
            if a + b == 2 * r and (a - b) % 6 == 0))
        geom.append(comb(2 * n, 2 * r))
        divisors.append(comb(n, r) ** 2)
    assert base == [1, 36, 225, 402, 225, 36, 1]
    assert geom == [1, 66, 495, 924, 495, 66, 1]
    assert base[3] - divisors[3] == 2
    for small_n in range(1, 6):
        for a in range(small_n + 1):
            for b in range(small_n + 1):
                if (a + b) % 2 == 0 and (a - b) % 6 == 0:
                    assert a == b
    return {
        "power": n, "base_field_ranks": base,
        "cubic_extension_ranks": geom,
        "divisor_product_dimensions_over_base": divisors,
        "codimension_three_indecomposable_dimension": 2,
        "divisor_generation_verified_through_power": 5,
    }

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def phi(n):
    return sum(gcd(a, n) == 1 for a in range(1, n + 1))

def example_table():
    examples = [(3, 5), (5, 19), (7, 13), (15, 29), (105, 419), (1155, 2309)]
    rows = []
    for m, p in examples:
        assert m % 2 and prime(p) and (p + 1) % m == 0
        dimension = phi(m) // 2
        rows.append({"M": m, "p": p, "dimension": dimension,
                     "base_cutoff": m, "ratio": str(Fraction(m, dimension))})
    assert rows[-1]["ratio"] == "77/16"
    return rows

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("verification_results.json"))
    args = parser.parse_args()
    started = time.monotonic()
    cases = [(3, 1), (3, 2), (3, 3), (5, 1), (5, 5),
             (7, 1), (7, 7), (9, 1), (9, 3), (9, 9)]
    checks = [cyclic_hilbert(m, k) for m, k in cases]
    assert set(map(tuple, checks[0]["atoms"])) == {(1, 1), (6, 0), (0, 6)}
    report = {
        "status": "all exact assertions passed",
        "claim_scope": "finite algebra and explicit point count; no formalization",
        "complete_search_reason": "proved global atom weight bound 2*M/gcd(M,k)",
        "cyclic_semigroups": checks,
        "elliptic_curve": elliptic_point_count(),
        "elliptic_rank_table": rank_table(),
        "honda_tate_example_table": example_table(),
        "elapsed_seconds": round(time.monotonic() - started, 3),
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(report["status"])
    for case in checks:
        print(f"M={case['order']}, k={case['extension_degree']}: "
              f"{case['atom_count']} atoms; cutoff={case['max_codimension']}; "
              f"{case['candidate_vectors']} exact candidates")
    print("E/F25: 31 points, trace -5; CH^3(E^6): 402 vs 400 divisor products")
    print(f"Wrote {args.output}")

if __name__ == "__main__":
    main()

