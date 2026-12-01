#!/usr/bin/env python3
"""Exact, deliberately small-instance reference code for integral Gram factors.

The theorem imports a promised quantum recovery algorithm for rotations of the
standard lattice (``RotationTheorem``), combined with timeout and exact output
verification. This program does NOT implement that quantum algorithm. Its
alternative ``classical_unit_vectors`` exhaustively checks a finite coordinate
box to recognize standard lattices. Its running time can be exponential in
input bitlength. The code demonstrates square and codimension-one gluing and
permits independent validation against direct enumeration of factors.

Requires Python >=3.10 and SymPy. All mathematical decisions use exact integers
or rational numbers; floating-point arithmetic is not used.
"""

from __future__ import annotations

import itertools
import math
from typing import Iterable, Sequence

from sympy import Matrix, Rational
from sympy.matrices.normalforms import hermite_normal_form


IntMatrix = tuple[tuple[int, ...], ...]
Vector = tuple[int, ...]


def as_integer_matrix(value: Sequence[Sequence[int]] | Matrix) -> Matrix:
    M = Matrix(value)
    if any(not a.is_Integer for a in M):
        raise ValueError("Matrix entries must be integers.")
    # Rebuild after rational arithmetic so HNF sees the integral domain ZZ.
    return Matrix(M.rows, M.cols, [int(a) for a in M])


def checked_gram(value: Sequence[Sequence[int]] | Matrix) -> Matrix:
    G = as_integer_matrix(value)
    if G.rows < 1 or G.rows != G.cols or G != G.T:
        raise ValueError("Expected a nonempty symmetric square matrix.")
    if any(G[:k, :k].det() <= 0 for k in range(1, G.rows + 1)):
        raise ValueError("Gram matrix must be positive definite.")
    return G


def immutable_matrix(M: Matrix) -> IntMatrix:
    if any(not a.is_Integer for a in M):
        raise ValueError("An integral matrix was expected.")
    return tuple(tuple(int(M[i, j]) for j in range(M.cols))
                 for i in range(M.rows))


def canonical_rows(value: Sequence[Sequence[int]] | Matrix) -> IntMatrix:
    """Canonical representative under signed permutations of the rows."""
    B = as_integer_matrix(value)
    rows = []
    for i in range(B.rows):
        row = tuple(int(B[i, j]) for j in range(B.cols))
        first = next((x for x in row if x), 0)
        rows.append(tuple(-x for x in row) if first < 0 else row)
    return tuple(sorted(rows))


def canonical_sign(v: Vector) -> Vector:
    first = next((x for x in v if x), 0)
    return tuple(-x for x in v) if first < 0 else v


def verify_factor(G: Matrix, B: Sequence[Sequence[int]] | Matrix) -> bool:
    B = as_integer_matrix(B)
    return B.cols == G.cols and B.T * B == G


class DiscriminantGroup:
    """L*/L represented as Z^n / G Z^n, with the exact bilinear form.

    Column Hermite normal form H of G supplies representatives with
    0 <= r_i < H_ii. An element r represents the dual vector G^{-1} r.
    """

    def __init__(self, G: Matrix, max_order: int = 4096):
        self.G = checked_gram(G)
        self.n = self.G.rows
        self.order = int(self.G.det())
        if self.order > max_order:
            raise ValueError("Discriminant group exceeds the reference-code cap.")
        self.H = hermite_normal_form(self.G)
        self.Ginv = self.G.inv()
        self.zero = (0,) * self.n
        self.elements = tuple(itertools.product(
            *(range(int(self.H[i, i])) for i in range(self.n))))
        assert len(self.elements) == self.order

    def reduce(self, v: Iterable[int]) -> Vector:
        v = list(map(int, v))
        for j in reversed(range(self.n)):
            q = v[j] // int(self.H[j, j])
            for i in range(self.n):
                v[i] -= q * int(self.H[i, j])
        assert all(0 <= v[i] < self.H[i, i] for i in range(self.n))
        return tuple(v)

    def add(self, a: Vector, b: Vector) -> Vector:
        return self.reduce(x + y for x, y in zip(a, b))

    def pairing(self, a: Vector, b: Vector) -> Rational:
        q = (Matrix(a).T * self.Ginv * Matrix(b))[0]
        return q % 1

    def extend(self, subgroup: frozenset[Vector], g: Vector,
               max_size: int) -> frozenset[Vector] | None:
        """Generate subgroup + <g>, aborting if it exceeds max_size."""
        generated = set(subgroup)
        queue = list(subgroup)
        for h in queue:
            v = self.add(h, g)
            if v not in generated:
                generated.add(v)
                queue.append(v)
                if len(generated) > max_size:
                    return None
        return frozenset(generated)

    def isotropic_subgroups(self, target_order: int) -> list[frozenset[Vector]]:
        """Enumerate subgroups of exactly target_order on which b is zero.

        Breadth-first deduplication replaces the theorem's simpler padded tuple
        enumeration. It has identical coverage but is more convenient in tiny
        examples. The group is fully materialized, so this is not scalable code.
        """
        if target_order < 1 or self.order % target_order:
            return []
        trivial = frozenset([self.zero])
        queue = [trivial]
        seen = {trivial}
        answers = []
        for subgroup in queue:
            if len(subgroup) == target_order:
                answers.append(subgroup)
                continue
            for g in self.elements:
                if g in subgroup or self.pairing(g, g):
                    continue
                if any(self.pairing(g, h) for h in subgroup):
                    continue
                extended = self.extend(subgroup, g, target_order)
                if extended is None or target_order % len(extended):
                    continue
                if extended not in seen:
                    seen.add(extended)
                    queue.append(extended)
        return sorted(answers, key=lambda H: sorted(H))

    def overlattice(self, subgroup: frozenset[Vector]) -> tuple[Matrix, Matrix]:
        """Return C, C^T G C, where columns of C are a basis of the preimage."""
        denominator = self.order
        columns = [denominator * Matrix.eye(self.n)]
        for r in sorted(subgroup):
            lift = denominator * self.Ginv * Matrix(r)
            assert all(a.is_Integer for a in lift)
            columns.append(lift)
        generators = Matrix.hstack(*columns)
        # Inverse-matrix arithmetic may leave an internal QQ domain even when
        # every entry is integral. Rebuild over ZZ for SymPy's HNF routine.
        generators = Matrix(generators.rows, generators.cols,
                            [int(a) for a in generators])
        integral_basis = hermite_normal_form(generators)
        C = integral_basis / denominator
        gram = C.T * self.G * C
        assert all(a.is_Integer for a in gram)
        assert gram.det() == Rational(self.order, len(subgroup) ** 2)
        return C, gram


def classical_unit_vectors(G: Matrix, max_grid: int = 2_000_000) -> list[Vector]:
    """Enumerate all norm-one vectors up to sign by exact bounded search.

    Cauchy-Schwarz gives |x_i|^2 <= (G^{-1})_ii when x^T G x=1.
    This is only a classical substitute used to validate the reduction.
    """
    G = checked_gram(G)
    inverse = G.inv()
    bounds = [math.isqrt(int(inverse[i, i].p) // int(inverse[i, i].q))
              for i in range(G.rows)]
    grid_size = math.prod(2 * b + 1 for b in bounds)
    if grid_size > max_grid:
        raise ValueError(f"Classical unit-vector grid has {grid_size} points; cap {max_grid}.")
    units = set()
    for v in itertools.product(*(range(-b, b + 1) for b in bounds)):
        if not any(v):
            continue
        if sum(v[i] * int(G[i, j]) * v[j]
               for i in range(G.rows) for j in range(G.cols)) == 1:
            units.add(canonical_sign(v))
    return sorted(units)


def square_factors_by_gluing(value: Sequence[Sequence[int]] | Matrix,
                             max_discriminant: int = 4096,
                             max_grid: int = 2_000_000) -> tuple[list[IntMatrix], dict]:
    """Execute the square-factorization reduction with a classical oracle."""
    G = checked_gram(value)
    delta = int(G.det())
    D = math.isqrt(delta)
    details = {"determinant": delta, "is_square": D * D == delta,
               "isotropic_subgroups": 0, "standard_overlattices": 0}
    if D * D != delta:
        return [], details
    disc = DiscriminantGroup(G, max_order=max_discriminant)
    subgroups = disc.isotropic_subgroups(D)
    details["isotropic_subgroups"] = len(subgroups)
    factors = set()
    for subgroup in subgroups:
        C, gram = disc.overlattice(subgroup)
        assert gram.det() == 1
        units = classical_unit_vectors(gram, max_grid=max_grid)
        assert len(units) <= G.rows
        if len(units) != G.rows:
            continue
        W = Matrix.hstack(*(Matrix(v) for v in units))
        assert W.T * gram * W == Matrix.eye(G.rows)
        B = (C * W).inv()
        assert all(a.is_Integer for a in B)
        assert verify_factor(G, B)
        factors.add(canonical_rows(B))
        details["standard_overlattices"] += 1
    assert len(factors) == details["standard_overlattices"]
    details["factor_classes"] = len(factors)
    return sorted(factors), details


def codimension_one_factors_by_gluing(
        value: Sequence[Sequence[int]] | Matrix,
        max_discriminant: int = 4096,
        max_grid: int = 2_000_000) -> tuple[list[IntMatrix], dict]:
    """Execute the actual rectangular gluing reduction for one extra row.

    Enumerate integral saturations P of L, of index h with h^2 | det G.
    With d=det P, the unique rank-one complement Gram representative is [d].
    Enumerate integral unimodular overlattices of P perpendicular [d], test
    standardness by the explicit classical substitute, and restrict to L.

    Some accepted gluings may make a selected P nonprimitive. This is allowed:
    they still yield valid factors and only introduce deduplicated repetitions.
    """
    G = checked_gram(value)
    n = G.rows
    delta = int(G.det())
    disc_L = DiscriminantGroup(G, max_order=max_discriminant)
    factors = set()
    details = {"determinant": delta, "rows": n + 1,
               "saturation_candidates": 0, "unimodular_gluings": 0,
               "standard_gluings": 0, "stages": []}
    unit_cache: dict[IntMatrix, list[Vector]] = {}
    for h in range(1, math.isqrt(delta) + 1):
        if delta % (h * h):
            continue
        for H in disc_L.isotropic_subgroups(h):
            C_P, Q_P = disc_L.overlattice(H)
            d = int(Q_P.det())
            assert d == delta // (h * h)
            Q_N = Matrix.diag(Q_P, Matrix([[d]]))
            # Coordinates of the original basis of L in the P plus K basis.
            R_N = Matrix.vstack(C_P.inv(), Matrix.zeros(1, n))
            assert all(a.is_Integer for a in R_N)
            assert R_N.T * Q_N * R_N == G
            disc_N = DiscriminantGroup(Q_N, max_order=max_discriminant)
            gluings = disc_N.isotropic_subgroups(d)
            stage = {"saturation_index": h, "complement_determinant": d,
                     "unimodular_gluings": len(gluings), "standard_gluings": 0}
            details["saturation_candidates"] += 1
            details["unimodular_gluings"] += len(gluings)
            for J in gluings:
                C_M, Q_M = disc_N.overlattice(J)
                assert Q_M.det() == 1
                R_M = C_M.inv() * R_N
                assert all(a.is_Integer for a in R_M)
                assert R_M.T * Q_M * R_M == G
                cache_key = immutable_matrix(Q_M)
                if cache_key not in unit_cache:
                    unit_cache[cache_key] = classical_unit_vectors(Q_M, max_grid)
                units = unit_cache[cache_key]
                assert len(units) <= n + 1
                if len(units) != n + 1:
                    continue
                U = Matrix.hstack(*(Matrix(v) for v in units))
                assert U.T * Q_M * U == Matrix.eye(n + 1)
                B = U.T * Q_M * R_M
                assert all(a.is_Integer for a in B)
                assert verify_factor(G, B)
                factors.add(canonical_rows(B))
                stage["standard_gluings"] += 1
                details["standard_gluings"] += 1
            details["stages"].append(stage)
    details["factor_classes"] = len(factors)
    return sorted(factors), details


def sphere_vectors(dimension: int, squared_norm: int,
                   max_grid: int = 2_000_000) -> list[Vector]:
    if dimension < 1 or squared_norm < 0:
        raise ValueError("Invalid dimension or squared norm.")
    bound = math.isqrt(squared_norm)
    grid_size = (2 * bound + 1) ** dimension
    if grid_size > max_grid:
        raise ValueError(f"Direct sphere grid has {grid_size} points; cap {max_grid}.")
    return [v for v in itertools.product(range(-bound, bound + 1), repeat=dimension)
            if sum(x * x for x in v) == squared_norm]


def rectangular_factors_direct(value: Sequence[Sequence[int]] | Matrix,
                               rows: int,
                               max_grid: int = 2_000_000) -> list[IntMatrix]:
    """Independent exact enumeration of B^T B=G, for tiny examples only.

    Enumerate each column on its integer sphere and enforce its prescribed
    inner products with earlier columns. This does not use discriminant groups
    or the theoretical rectangular-overlattice algorithm.
    """
    G = checked_gram(value)
    if rows < G.rows:
        return []
    candidates = [sphere_vectors(rows, int(G[j, j]), max_grid)
                  for j in range(G.cols)]
    answers = set()

    def visit(columns: list[Vector]) -> None:
        j = len(columns)
        if j == G.cols:
            B = Matrix.hstack(*(Matrix(v) for v in columns))
            assert verify_factor(G, B)
            answers.add(canonical_rows(B))
            return
        for v in candidates[j]:
            if all(sum(a * b for a, b in zip(columns[i], v)) == G[i, j]
                   for i in range(j)):
                visit(columns + [v])

    visit([])
    return sorted(answers)


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gram", help='JSON matrix, e.g. "[[5,0],[0,5]]"')
    parser.add_argument("--rows", type=int,
                        help="Use independent direct enumeration with this many rows.")
    parser.add_argument("--codimension-one", action="store_true",
                        help="Use actual rectangular gluing with one extra row.")
    options = parser.parse_args()
    G = json.loads(options.gram)
    if options.rows is not None and options.codimension_one:
        parser.error("Choose either --rows or --codimension-one.")
    if options.codimension_one:
        factors, details = codimension_one_factors_by_gluing(G)
    elif options.rows is None:
        factors, details = square_factors_by_gluing(G)
    else:
        factors = rectangular_factors_direct(G, options.rows)
        details = {"method": "direct classical enumeration", "rows": options.rows}
    print(json.dumps({"details": details, "factors": factors}, indent=2))
