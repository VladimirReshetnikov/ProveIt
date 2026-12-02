#!/usr/bin/env python3
"""Exact small-instance reference for the integral Gram-factorization reduction.

This is NOT an implementation of the assumed quantum algorithm.  Its cubic
recognition subroutine exhaustively enumerates lattice unit vectors, after
exact LLL reduction.  Consequently it has no quasipolynomial runtime guarantee.

The complement enumerator is implemented only for excess dimensions 0, 1, 2.
No finite-box or timeout failure is interpreted as a proof of nonexistence.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass, asdict
from itertools import product
from math import isqrt, prod
from typing import Iterable, Optional

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form


class ReferenceLimit(RuntimeError):
    """The deliberately small reference implementation reached a stated limit."""


@dataclass
class Limits:
    max_excess: int = 2
    max_discriminant_order: int = 10000
    max_complements: int = 100000
    max_subgroups: int = 100000
    max_unit_box: int = 2000000
    max_lll_steps: int = 10000


@dataclass
class Stats:
    complements: int = 0
    discriminant_groups: int = 0
    discriminant_elements: int = 0
    isotropic_subgroups: int = 0
    cubic_calls: int = 0
    unit_box_points: int = 0
    even_unimodular_rejections: int = 0


def int_matrix(M: sp.Matrix) -> sp.Matrix:
    M = sp.Matrix(M)
    if any(x.q != 1 for x in M):
        raise ValueError("Expected an integer matrix.")
    return M.applyfunc(int)


def validate_gram(G: sp.Matrix) -> tuple[sp.Matrix, int]:
    G = int_matrix(G)
    if G.rows < 1 or G.rows != G.cols or G != G.T:
        raise ValueError("Expected a nonempty symmetric integer matrix.")
    if any(G[:j, :j].det() <= 0 for j in range(1, G.rows + 1)):
        raise ValueError("Expected a positive definite Gram matrix.")
    return G, int(G.det())


def is_square(x: int) -> bool:
    return x >= 0 and isqrt(x) ** 2 == x


def possible_complement_determinants(D: int) -> list[int]:
    # In a standard unimodular ambient lattice, det(K)=D/a^2 for an integer a.
    return sorted({D // (a * a) for a in range(1, isqrt(D) + 1)
                   if D % (a * a) == 0})


def complement_grams(D: int, k: int, limits: Limits) -> Iterable[sp.Matrix]:
    """Complete finite list (with isometric duplicates), for k in {0,1,2}.

    The paper proves that a suitable LLL-reduced complementary Gram matrix
    satisfies |H_ij| <= 2^(k-1) D for k>=1.  This enumeration uses that box.
    """
    if not 0 <= k <= limits.max_excess or k > 2:
        raise ReferenceLimit("Complement enumeration supports excess 0, 1, 2 only.")
    if k == 0:
        yield sp.zeros(0)
        return
    ds = possible_complement_determinants(D)
    if k == 1:
        for d in ds:
            yield sp.Matrix([[d]])
        return
    M = (1 << (k - 1)) * D
    count = 0
    # For H=[[a,b],[b,c]], fix d=det(H) and c=(d+b^2)/a.
    # This visits the entire bounded positive definite box without a cubic loop.
    for d in ds:
        for a in range(1, M + 1):
            for b in range(-M, M + 1):
                numerator = d + b * b
                if numerator % a:
                    continue
                c = numerator // a
                if not 1 <= c <= M:
                    continue
                count += 1
                if count > limits.max_complements:
                    raise ReferenceLimit("Too many complementary Gram matrices.")
                yield sp.Matrix([[a, b], [b, c]])


def add_mod(x: tuple[int, ...], y: tuple[int, ...], q: int) -> tuple[int, ...]:
    return tuple((a + b) % q for a, b in zip(x, y))


def discriminant_group(Q: sp.Matrix, limits: Limits) -> tuple[int, list[tuple[int, ...]]]:
    """Represent Q^{-1}Z^N/Z^N by integer numerators modulo q=det(Q)."""
    q = int(Q.det())
    if not 1 <= q <= limits.max_discriminant_order:
        raise ReferenceLimit(f"Discriminant order {q} exceeds reference limit.")
    N = Q.rows
    zero = (0,) * N
    adj = int_matrix(q * Q.inv())
    generators = [tuple(int(adj[i, j]) % q for i in range(N)) for j in range(N)]
    seen = {zero}
    todo = deque([zero])
    while todo:
        x = todo.popleft()
        for g in generators:
            y = add_mod(x, g, q)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    if len(seen) != q:
        raise AssertionError("Discriminant group cardinality mismatch.")
    return q, sorted(seen)


def pairing_zero(Q: sp.Matrix, x: tuple[int, ...], y: tuple[int, ...], q: int) -> bool:
    value = sum(x[i] * int(Q[i, j]) * y[j] for i in range(Q.rows) for j in range(Q.cols))
    return value % (q * q) == 0


def extend_subgroup(H: frozenset[tuple[int, ...]], x: tuple[int, ...],
                    q: int, target: int) -> Optional[frozenset[tuple[int, ...]]]:
    """Return H+<x>, or None if it already exceeds the required order."""
    if x in H:
        return H
    result = set(H)
    multiple = x
    while multiple not in H:
        result.update(add_mod(h, multiple, q) for h in H)
        if len(result) > target:
            return None
        multiple = add_mod(multiple, x, q)
    return frozenset(result)


def isotropic_subgroups(Q: sp.Matrix, q: int, group: list[tuple[int, ...]],
                        limits: Limits) -> Iterable[tuple[tuple[int, ...], ...]]:
    """All bilinear-isotropic subgroups of order sqrt(q), represented by generators.

    This is bilinear isotropy modulo Z, deliberately not the even-lattice
    quadratic-form condition modulo 2Z.
    """
    if not is_square(q):
        return
    target = isqrt(q)
    zero = (0,) * Q.rows
    H0 = frozenset([zero])
    seen = {H0}
    todo = deque([(H0, ())])
    self_isotropic = [x for x in group if pairing_zero(Q, x, x, q)]
    while todo:
        H, generators = todo.popleft()
        if len(H) == target:
            yield generators
            continue
        for x in self_isotropic:
            if x in H or any(not pairing_zero(Q, x, y, q) for y in generators):
                continue
            K = extend_subgroup(H, x, q, target)
            if K is None or target % len(K) or K in seen:
                continue
            seen.add(K)
            if len(seen) > limits.max_subgroups:
                raise ReferenceLimit("Too many discriminant subgroups.")
            todo.append((K, generators + (x,)))


def overlattice_basis(Q: sp.Matrix, q: int, generators: tuple[tuple[int, ...], ...]
                      ) -> tuple[sp.Matrix, sp.Matrix]:
    """Columns of C span the overlattice in original coordinates; F=C^t Q C."""
    columns = [q * sp.eye(Q.rows)[:, j] for j in range(Q.rows)]
    columns += [sp.Matrix(g) for g in generators]
    A = hermite_normal_form(sp.Matrix.hstack(*columns))
    C = A / q
    F = int_matrix(C.T * Q * C)
    if int(F.det()) != 1:
        raise AssertionError("A maximal isotropic subgroup did not give determinant one.")
    if any(x.q != 1 for x in C.inv()):
        raise AssertionError("The candidate does not contain the original lattice.")
    return C, F


def gso_data(F: sp.Matrix, R: sp.Matrix) -> tuple[sp.Matrix, list[sp.Rational]]:
    G = R.T * F * R
    n = G.rows
    mu = sp.zeros(n)
    d: list[sp.Rational] = []
    for i in range(n):
        for j in range(i):
            mu[i, j] = (G[i, j] - sum(mu[i, h] * mu[j, h] * d[h] for h in range(j))) / d[j]
        di = G[i, i] - sum(mu[i, j] ** 2 * d[j] for j in range(i))
        if di <= 0:
            raise AssertionError("GSO of a positive form became nonpositive.")
        d.append(di)
    return mu, d


def nearest_integer(x: sp.Rational) -> int:
    return int(sp.floor(x + sp.Rational(1, 2)))


def lll_gram(F: sp.Matrix, limits: Limits) -> tuple[sp.Matrix, sp.Matrix]:
    """Exact 3/4-LLL under the inner product defined by an integral Gram matrix."""
    n = F.rows
    R = sp.eye(n)
    k = 1
    steps = 0
    while k < n:
        steps += 1
        if steps > limits.max_lll_steps:
            raise ReferenceLimit("Exact LLL iteration limit reached.")
        for j in range(k - 1, -1, -1):
            mu, d = gso_data(F, R)
            q = nearest_integer(mu[k, j])
            if q:
                R[:, k] = R[:, k] - q * R[:, j]
        mu, d = gso_data(F, R)
        if d[k] >= (sp.Rational(3, 4) - mu[k, k - 1] ** 2) * d[k - 1]:
            k += 1
        else:
            R.col_swap(k, k - 1)
            k = max(1, k - 1)
    R = int_matrix(R)
    reduced = int_matrix(R.T * F * R)
    if abs(int(R.det())) != 1:
        raise AssertionError("LLL change of basis is not unimodular.")
    return R, reduced


def canonical_sign(v: tuple[int, ...]) -> tuple[int, ...]:
    for a in v:
        if a:
            return tuple(-x for x in v) if a < 0 else v
    return v


def cubic_basis_exact(F: sp.Matrix, limits: Limits, stats: Stats) -> Optional[sp.Matrix]:
    """Exact exponential substitute for the upstream quantum unit-vector program."""
    stats.cubic_calls += 1
    if int(F.det()) != 1:
        raise ValueError("Cubic recognition here expects determinant one.")
    N = F.rows
    # An even integral form has no vector of odd norm, in particular no unit.
    if all(int(F[i, i]) % 2 == 0 for i in range(N)):
        stats.even_unimodular_rejections += 1
        return None
    R, reduced = lll_gram(F, limits)
    inverse = reduced.inv()
    # Cauchy--Schwarz in the form metric:
    # z_i^2 <= (F^{-1})_ii * (z^t F z).
    bounds = [isqrt(int(inverse[i, i].p) // int(inverse[i, i].q)) for i in range(N)]
    box_size = prod(2 * b + 1 for b in bounds)
    if box_size > limits.max_unit_box:
        raise ReferenceLimit(f"Exact unit-vector box has {box_size} points.")
    stats.unit_box_points += box_size
    units: dict[tuple[int, ...], sp.Matrix] = {}
    for z in product(*(range(-b, b + 1) for b in bounds)):
        if not any(z):
            continue
        norm = sum(z[i] * int(reduced[i, j]) * z[j] for i in range(N) for j in range(N))
        if norm == 1:
            v = int_matrix(R * sp.Matrix(z))
            key = canonical_sign(tuple(int(x) for x in v))
            units[key] = sp.Matrix(key)
    if len(units) < N:
        return None
    if len(units) != N:
        raise AssertionError("An integral lattice has more than N unit directions.")
    U = sp.Matrix.hstack(*(units[key] for key in sorted(units)))
    if U.T * F * U != sp.eye(N) or abs(int(U.det())) != 1:
        raise AssertionError("Unit directions failed exact orthonormal verification.")
    return U


def fixed_excess_factor(G: sp.Matrix, k: int, limits: Optional[Limits] = None,
                        stats: Optional[Stats] = None) -> Optional[sp.Matrix]:
    limits = limits or Limits()
    stats = stats or Stats()
    G, D = validate_gram(G)
    n = G.rows
    for H in complement_grams(D, k, limits):
        stats.complements += 1
        Q = sp.diag(G, H) if k else G
        q = int(Q.det())
        if not is_square(q):
            continue
        q, A = discriminant_group(Q, limits)
        stats.discriminant_groups += 1
        stats.discriminant_elements += len(A)
        for generators in isotropic_subgroups(Q, q, A, limits):
            stats.isotropic_subgroups += 1
            C, F = overlattice_basis(Q, q, generators)
            U = cubic_basis_exact(F, limits, stats)
            if U is None:
                continue
            inclusion = sp.eye(n + k)[:, :n]
            B = int_matrix(U.inv() * C.inv() * inclusion)
            if B.T * B != G:
                raise AssertionError("Final factor failed exact verification.")
            return B
    return None


def minimum_factor(G: sp.Matrix, limits: Optional[Limits] = None
                   ) -> tuple[Optional[sp.Matrix], dict]:
    """Exact minimum for cases resolved before the reference limits.

    If the support bound D-1 requires excess >2 and no earlier answer is found,
    raise ReferenceLimit. Never report NONE after only checking a truncated range.
    """
    limits = limits or Limits()
    G, D = validate_gram(G)
    stats = Stats()
    for k in range(D):
        if k > min(2, limits.max_excess):
            raise ReferenceLimit(
                "No answer in the demonstrated dimensions; full nonexistence was not checked.")
        B = fixed_excess_factor(G, k, limits, stats)
        if B is not None:
            rows = [i for i in range(B.rows) if any(B[i, j] for j in range(B.cols))]
            B = B[rows, :]
            return B, {"status": "factor", "minimum_rows": B.rows, "determinant": D,
                       "stats": asdict(stats)}
    return None, {"status": "no_integer_gram_factor", "determinant": D, "stats": asdict(stats)}


def matrix_json(M: Optional[sp.Matrix]) -> Optional[list[list[int]]]:
    if M is None:
        return None
    return [[int(M[i, j]) for j in range(M.cols)] for i in range(M.rows)]


if __name__ == "__main__":
    examples = {"scalar_1": sp.Matrix([[1]]), "scalar_2": sp.Matrix([[2]]),
                "scalar_3": sp.Matrix([[3]]), "A2": sp.Matrix([[2, -1], [-1, 2]])}
    import json
    outputs = {}
    for name, G in examples.items():
        B, report = minimum_factor(G)
        outputs[name] = {"gram": matrix_json(G), "factor": matrix_json(B), **report}
    print(json.dumps(outputs, indent=2))

