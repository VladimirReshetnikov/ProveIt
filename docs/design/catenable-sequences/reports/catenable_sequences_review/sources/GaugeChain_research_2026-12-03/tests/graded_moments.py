#!/usr/bin/env python3
"""Independent algebra checks for GaugeChain's optional graded moments.

This file does not augment the rope and does not test an unimplemented query
API.  It checks the mathematical summary formulas against explicitly changed
factor lists, in the paper's zero-based coordinates:

    A[i] <- H(i)^(-1) A[i] H(i+1).

The expected semantics below have their own polynomial evaluation, numerical
unitriangular inverse, matrix multiplication, and moment summation.  The
Gauge class is used to generate and compose actual bounded tags; no rope or
cached product is used to generate expected answers.

Run from the archive root:
    python3 tests/graded_moments.py

The deterministic receipt is written to artifacts/graded_moments_results.json.
Only the Python standard library and this archive's source are required.
"""

from __future__ import annotations

import json
from math import comb
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from gauge_chain import Context, Gauge  # noqa: E402


Matrix = tuple[tuple[int, ...], ...]
Poly = tuple[int, ...]
PolyMatrix = tuple[tuple[Poly, ...], ...]
Moments = tuple[tuple[tuple[int, ...], ...], ...]


def norm(x: int, modulus: int | None) -> int:
    return x if modulus is None else x % modulus


def poly(coeffs, modulus: int | None) -> Poly:
    values = [norm(x, modulus) for x in coeffs]
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def padd(a: Poly, b: Poly, modulus: int | None) -> Poly:
    return poly(((a[i] if i < len(a) else 0) +
                 (b[i] if i < len(b) else 0)
                 for i in range(max(len(a), len(b)))), modulus)


def pmul(a: Poly, b: Poly, modulus: int | None) -> Poly:
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return poly(out, modulus)


def affine_poly(p: Poly, scale: int, offset: int,
                modulus: int | None) -> Poly:
    """Coefficients of p(scale*t+offset), without any modular division."""
    out = [0] * len(p)
    for j, c in enumerate(p):
        for d in range(j + 1):
            out[d] += c * comb(j, d) * scale**d * offset**(j-d)
    return poly(out, modulus)


def shift_polys(h: PolyMatrix, offset: int,
                modulus: int | None) -> PolyMatrix:
    return tuple(tuple(affine_poly(p, 1, offset, modulus) for p in row)
                 for row in h)


def inverse_polys(h: PolyMatrix, modulus: int | None) -> PolyMatrix:
    """Independent polynomial triangular recurrence, not Gauge.inverse()."""
    m = len(h)
    unit = poly((1,), modulus)
    out = [[unit if i == j else () for j in range(m)] for i in range(m)]
    for gap in range(1, m):
        for a in range(m-gap):
            b = a + gap
            value = h[a][b]
            for u in range(a+1, b):
                value = padd(value, pmul(h[a][u], out[u][b], modulus), modulus)
            out[a][b] = poly((-x for x in value), modulus)
    return tuple(tuple(row) for row in out)


def evaluate_polys(h: PolyMatrix, t: int,
                   modulus: int | None) -> Matrix:
    return tuple(tuple(norm(sum(c * t**d for d, c in enumerate(p)), modulus)
                       for p in row) for row in h)


def matmul(a: Matrix, b: Matrix, modulus: int | None) -> Matrix:
    m = len(a)
    return tuple(tuple(norm(sum(a[i][u]*b[u][j] for u in range(m)), modulus)
                       for j in range(m)) for i in range(m))


def numeric_inverse(a: Matrix, modulus: int | None) -> Matrix:
    """Independent nilpotent expansion, differing from inverse_polys."""
    m = len(a)
    ident = tuple(tuple(norm(int(i == j), modulus) for j in range(m))
                  for i in range(m))
    n = tuple(tuple(norm(a[i][j]-ident[i][j], modulus) for j in range(m))
              for i in range(m))
    out = [list(row) for row in ident]
    power = ident
    for exponent in range(1, m):
        power = matmul(power, n, modulus)
        sign = -1 if exponent % 2 else 1
        for i in range(m):
            for j in range(m):
                out[i][j] = norm(out[i][j]+sign*power[i][j], modulus)
    return tuple(tuple(row) for row in out)


def explicit_action(factors: list[Matrix], h: PolyMatrix,
                    modulus: int | None) -> list[Matrix]:
    return [matmul(matmul(numeric_inverse(evaluate_polys(h, i, modulus), modulus),
                          a, modulus), evaluate_polys(h, i+1, modulus), modulus)
            for i, a in enumerate(factors)]


def budget(m: int, r: int, k: int, a: int, b: int) -> int:
    return k+r*(m-1+a-b)


def moments(factors: list[Matrix], m: int, r: int, k: int,
            modulus: int | None) -> Moments:
    """Direct zero-based summation; Python's 0**0 is 1, as in the paper."""
    return tuple(tuple(tuple(norm(sum(i**j * a[u][v]
                                      for i, a in enumerate(factors)), modulus)
                             for j in range(budget(m, r, k, u, v)+1))
                       for v in range(m)) for u in range(m))


def direct_formula(old: Moments, h: PolyMatrix, r: int, k: int,
                   modulus: int | None) -> Moments:
    """Four-index closure proof, explicitly constructing each coefficient q."""
    m = len(h)
    left = inverse_polys(h, modulus)
    right = shift_polys(h, 1, modulus)
    out = []
    for a in range(m):
        row = []
        for b in range(m):
            result = [0] * (budget(m, r, k, a, b)+1)
            for u in range(a, m):
                for v in range(b+1):
                    q = pmul(left[a][u], right[v][b], modulus)
                    for j in range(len(result)):
                        for d, coefficient in enumerate(q):
                            # This indexing assertion is itself the graded
                            # envelope proof checked on each used coefficient.
                            assert j+d < len(old[u][v])
                            result[j] += coefficient * old[u][v][j+d]
            row.append(tuple(norm(x, modulus) for x in result))
        out.append(tuple(row))
    return tuple(out)


def staged_formula(old: Moments, h: PolyMatrix, r: int, k: int,
                   modulus: int | None) -> Moments:
    """Two triangular coefficient contractions, O(m^3 E R0)."""
    m = len(h)
    left = inverse_polys(h, modulus)
    right = shift_polys(h, 1, modulus)
    middle = []
    for a in range(m):
        row = []
        for b in range(m):
            values = []
            for j in range(budget(m, r, k, a, b)+1):
                value = 0
                for u in range(a, m):
                    for d, coefficient in enumerate(left[a][u]):
                        assert j+d < len(old[u][b])
                        value += coefficient * old[u][b][j+d]
                values.append(norm(value, modulus))
            row.append(tuple(values))
        middle.append(tuple(row))
    out = []
    for a in range(m):
        row = []
        for b in range(m):
            values = []
            for j in range(budget(m, r, k, a, b)+1):
                value = 0
                for v in range(b+1):
                    for d, coefficient in enumerate(right[v][b]):
                        assert j+d < len(middle[a][v])
                        value += middle[a][v][j+d] * coefficient
                values.append(norm(value, modulus))
            row.append(tuple(values))
        out.append(tuple(row))
    return tuple(out)


def concat_formula(x: Moments, y: Moments, offset: int,
                   modulus: int | None) -> Moments:
    m = len(x)
    return tuple(tuple(tuple(norm(x[a][b][j] +
                                    sum(comb(j, d)*offset**(j-d)*y[a][b][d]
                                        for d in range(j+1)), modulus)
                             for j in range(len(x[a][b])))
                       for b in range(m)) for a in range(m))


def dagger(a: Matrix) -> Matrix:
    m = len(a)
    return tuple(tuple(a[m-1-j][m-1-i] for j in range(m)) for i in range(m))


def reverse_dagger_tag(h: PolyMatrix, length: int,
                       modulus: int | None) -> PolyMatrix:
    m = len(h)
    reflected = tuple(tuple(affine_poly(h[m-1-j][m-1-i], -1, length, modulus)
                            for j in range(m)) for i in range(m))
    return inverse_polys(reflected, modulus)


def random_gauge(ctx: Context, rng: random.Random) -> Gauge:
    return ctx.gauge({(a, b): tuple(rng.randrange(-3, 4)
                                   for _ in range(ctx.r*(b-a)+1))
                      for a in range(ctx.m) for b in range(a+1, ctx.m)})


def main() -> None:
    seed = 2026120307
    rng = random.Random(seed)
    rings = (None, 1, 2, 5, 8, 12, 97)
    cases = 0
    assertions = 0
    scalar_comparisons = 0
    lengths_seen: set[int] = set()
    checks = {name: 0 for name in (
        "direct_moment_action", "two_stage_moment_action", "concat_shift",
        "composition_moment_action", "inverse_moment_action", "tag_closure",
        "tag_semantics", "reverse_dagger_identity", "summary_scalar_count")}

    def equal(actual, expected, name: str, label: str) -> None:
        nonlocal assertions, scalar_comparisons
        if actual != expected:
            raise AssertionError(f"{name} failed: {label}\n{actual!r}\n!=\n{expected!r}")
        checks[name] += 1
        assertions += 1
        if name.endswith("moment_action") or name == "concat_shift":
            scalar_comparisons += sum(len(entry) for row in actual for entry in row)

    for m in range(2, 5):
        for r in range(3):
            for k in range(3):
                for modulus in rings:
                    ctx = Context(m=m, r=r, modulus=modulus)
                    for trial in range(4):
                        n = (0, 1, 3, 8)[trial]
                        lengths_seen.add(n)
                        factors = [tuple(tuple(norm(rng.randrange(-4, 5), modulus)
                                               for _ in range(m)) for _ in range(m))
                                   for _ in range(n)]
                        if n > 1:
                            # Include a singular zero factor without relying on
                            # randomness to create singular matrices.
                            factors[n//2] = tuple((0,)*m for _ in range(m))
                        h = random_gauge(ctx, rng)
                        g = random_gauge(ctx, rng)
                        label = f"m={m},r={r},K={k},mod={modulus},n={n}"
                        old = moments(factors, m, r, k, modulus)
                        explicit = explicit_action(factors, h.coefficients, modulus)
                        expected = moments(explicit, m, r, k, modulus)
                        equal(direct_formula(old, h.coefficients, r, k, modulus),
                              expected, "direct_moment_action", label)
                        equal(staged_formula(old, h.coefficients, r, k, modulus),
                              expected, "two_stage_moment_action", label)
                        equal(sum(len(x) for row in old for x in row),
                              m*m*(k+1+r*(m-1)), "summary_scalar_count", label)

                        for cut in sorted({0, n, n//2}):
                            left = moments(factors[:cut], m, r, k, modulus)
                            right = moments(factors[cut:], m, r, k, modulus)
                            equal(concat_formula(left, right, cut, modulus), old,
                                  "concat_shift", label+f",cut={cut}")

                        composed = h.compose(g)
                        twice = explicit_action(explicit, g.coefficients, modulus)
                        twice_expected = moments(twice, m, r, k, modulus)
                        equal(staged_formula(old, composed.coefficients, r, k, modulus),
                              twice_expected, "composition_moment_action", label)
                        equal(staged_formula(expected, h.inverse().coefficients,
                                             r, k, modulus), old,
                              "inverse_moment_action", label)

                        for name, tag in (("composition", composed),
                                          ("inverse", h.inverse()),
                                          ("shift", h.shift(-3))):
                            equal(all(len(tag.coefficients[a][b]) <= r*(b-a)+1
                                      for a in range(m) for b in range(a+1, m)),
                                  True, "tag_closure", label+","+name)
                        for t in (-2, 0, n+1):
                            equal(evaluate_polys(composed.coefficients, t, modulus),
                                  matmul(evaluate_polys(h.coefficients, t, modulus),
                                         evaluate_polys(g.coefficients, t, modulus),
                                         modulus), "tag_semantics", label+",product")
                            equal(evaluate_polys(h.inverse().coefficients, t, modulus),
                                  numeric_inverse(evaluate_polys(h.coefficients, t, modulus),
                                                  modulus),
                                  "tag_semantics", label+",inverse")
                            equal(evaluate_polys(h.shift(-3).coefficients, t, modulus),
                                  evaluate_polys(h.coefficients, t-3, modulus),
                                  "tag_semantics", label+",shift")

                        reflected_tag = reverse_dagger_tag(h.coefficients, n, modulus)
                        rhs = explicit_action([dagger(a) for a in reversed(factors)],
                                              reflected_tag, modulus)
                        lhs = [dagger(a) for a in reversed(explicit)]
                        equal(lhs, rhs, "reverse_dagger_identity", label)
                        equal(all(len(reflected_tag[a][b]) <= r*(b-a)+1
                                  for a in range(m) for b in range(a+1, m)),
                              True, "tag_closure", label+",reverse-dagger")
                        cases += 1

    receipt = {
        "status": "passed",
        "scope": "Algebra-only validation of optional graded moments and reverse-and-adjoint identity; not an AVL moment implementation",
        "indexing": "zero based; A[i] maps to H(i)^(-1) A[i] H(i+1); 0^0=1",
        "seed": seed,
        "scenarios": cases,
        "parameter_configurations": 3*3*3*len(rings),
        "matrix_dimensions": [2, 3, 4],
        "degree_parameters": [0, 1, 2],
        "base_moment_orders": [0, 1, 2],
        "rings": ["Z" if p is None else f"Z/{p}Z" for p in rings],
        "chain_lengths": sorted(lengths_seen),
        "checked_equalities": assertions,
        "moment_scalar_comparisons": scalar_comparisons,
        "checks_by_family": checks,
        "expected_semantics": "Independent explicit factor updates using polynomial evaluation, nilpotent numerical inverses, dense multiplication, and direct moment summation",
    }
    destination = ROOT / "artifacts" / "graded_moments_results.json"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
