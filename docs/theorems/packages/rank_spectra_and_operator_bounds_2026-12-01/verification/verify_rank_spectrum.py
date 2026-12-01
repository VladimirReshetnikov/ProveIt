#!/usr/bin/env python3
"""Exact, dependency-free checks for quadratic-plus-decomposable-cubic patterns.

This checks finite Boolean algebra, not elliptic-curve rank computations or the
imported arithmetic realization theorems.  Run:

    python3 verify_rank_spectrum.py --output rank_spectrum_verification.json

All arithmetic is over F_2 or exact Python integers.  The exhaustive stage
enumerates EVERY quadratic correction for the canonical cubic x_0*x_1*x_2,
and every quadratic, in dimensions 3 through 6.  It does not rely on random
sampling for the finite weight spectra in those dimensions.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
import math
from pathlib import Path
import random


def parity(x: int) -> int:
    return x.bit_count() & 1


def bit_positions(x: int):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def xor_insert(terms: set[int], monomial: int) -> None:
    if monomial in terms:
        terms.remove(monomial)
    else:
        terms.add(monomial)


def affine_product(a: set[int], b: set[int]) -> set[int]:
    """Multiply multilinear affine polynomials modulo x_i^2=x_i."""
    result: set[int] = set()
    for u in a:
        for v in b:
            xor_insert(result, u | v)
    return result


@dataclass(frozen=True)
class Quadratic:
    n: int
    terms: frozenset[int]

    def __post_init__(self):
        if any(t < 0 or t >= 1 << self.n or t.bit_count() > 2
               for t in self.terms):
            raise ValueError("Invalid quadratic monomial")

    def evaluate(self, x: int) -> int:
        if not 0 <= x < 1 << self.n:
            raise ValueError("Point outside Boolean vector space")
        return sum((x & t) == t for t in self.terms) & 1

    @property
    def constant(self) -> int:
        return int(0 in self.terms)

    def polar_rows(self) -> list[int]:
        rows = [0] * self.n
        for t in self.terms:
            if t.bit_count() == 2:
                i, j = bit_positions(t)
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        return rows

    def restrict_affine(self, basis: list[int], offset: int = 0) -> Quadratic:
        """Return Q(offset + sum y_i*basis_i), using O(n^3) field work."""
        d = len(basis)
        c = self.evaluate(offset)
        terms = {0} if c else set()
        rows = self.polar_rows()
        for i, u in enumerate(basis):
            if self.evaluate(offset ^ u) ^ c:
                terms.add(1 << i)
            polar_u = 0
            for k in bit_positions(u):
                polar_u ^= rows[k]
            for j in range(i):
                if parity(polar_u & basis[j]):
                    terms.add((1 << i) | (1 << j))
        return Quadratic(d, frozenset(terms))


def quadratic_gauss_sum(q: Quadratic) -> int:
    """Sum (-1)^Q exactly by pair elimination, with no enumeration."""
    terms = set(q.terms)
    active = (1 << q.n) - 1
    factor = 1
    while True:
        pair = next((t for t in terms if t.bit_count() == 2), None)
        if pair is None:
            if any(t != 0 for t in terms):
                return 0
            return factor * (1 << active.bit_count()) * (-1 if 0 in terms else 1)
        i, j = bit_positions(pair)
        bi, bj = 1 << i, 1 << j
        left: set[int] = set()
        right: set[int] = set()
        residual: set[int] = set()
        for monomial in terms:
            if monomial == pair:
                continue
            if monomial & bi:
                left.add(monomial ^ bi)
            elif monomial & bj:
                right.add(monomial ^ bj)
            else:
                residual.add(monomial)
        # Sum_{u,v} (-1)^(uv+uL+vM+R) = 2 (-1)^(R+LM).
        terms = residual ^ affine_product(left, right)
        active ^= pair
        factor *= 2


def affine_solutions(n: int, equations: list[tuple[int, int]]):
    """Return an affine solution (offset,basis), or None, for binary equations."""
    rows = [[a, b & 1] for a, b in equations]
    pivot_columns: list[int] = []
    rank = 0
    for col in range(n):
        candidate = next((i for i in range(rank, len(rows))
                          if (rows[i][0] >> col) & 1), None)
        if candidate is None:
            continue
        rows[rank], rows[candidate] = rows[candidate], rows[rank]
        for i in range(len(rows)):
            if i != rank and ((rows[i][0] >> col) & 1):
                rows[i][0] ^= rows[rank][0]
                rows[i][1] ^= rows[rank][1]
        pivot_columns.append(col)
        rank += 1
    if any(a == 0 and b for a, b in rows):
        return None
    offset = sum(rows[i][1] << col for i, col in enumerate(pivot_columns))
    pivot_set = set(pivot_columns)
    basis = []
    for free in range(n):
        if free in pivot_set:
            continue
        v = 1 << free
        for i, col in enumerate(pivot_columns):
            if (rows[i][0] >> free) & 1:
                v ^= 1 << col
        basis.append(v)
    return offset, basis


def independent(vectors: list[int]) -> bool:
    pivots: dict[int, int] = {}
    for v in vectors:
        w = v
        while w:
            p = w.bit_length() - 1
            if p in pivots:
                w ^= pivots[p]
            else:
                pivots[p] = w
                break
        if w == 0:
            return False
    return True


@dataclass(frozen=True)
class RankPattern:
    quadratic: Quadratic
    forms: tuple[int, int, int]

    @property
    def n(self) -> int:
        return self.quadratic.n

    def cubic_evaluate(self, x: int) -> int:
        a, b, c = self.forms
        return parity(a & x) & parity(b & x) & parity(c & x)

    def evaluate(self, x: int) -> int:
        return self.quadratic.evaluate(x) ^ self.cubic_evaluate(x)

    @property
    def constant(self) -> int:
        return self.quadratic.constant

    def rank_on_subspace(self, basis: list[int]) -> int:
        """Return sum_{x in span(basis)} q(x) in polynomial time.

        Use (-1)^(Q+ABC) = (-1)^Q (1-2*1_{A=B=C=1}), so two
        quadratic Gauss sums suffice, including dependent/zero A,B,C.
        """
        if any(v < 0 or v >= 1 << self.n for v in basis) or not independent(basis):
            raise ValueError("Expected an independent basis in the ambient space")
        d = len(basis)
        restricted = self.quadratic.restrict_affine(basis)
        total_q = quadratic_gauss_sum(restricted)
        equations = []
        for form in self.forms:
            row = sum(parity(form & v) << i for i, v in enumerate(basis))
            equations.append((row, 1))
        cell = affine_solutions(d, equations)
        cell_q = 0 if cell is None else quadratic_gauss_sum(
            restricted.restrict_affine(cell[1], cell[0]))
        signed_sum = total_q - 2 * cell_q
        return ((1 << d) - signed_sum) // 2


class QuadraticFieldRankOracle:
    """A simulated arithmetic oracle. The base rank c is supplied separately."""

    def __init__(self, pattern: RankPattern):
        self.pattern = pattern
        self.calls = 0

    def __call__(self, nonzero_character: int) -> int:
        if not 0 < nonzero_character < 1 << self.pattern.n:
            raise ValueError("A quadratic subfield requires a nonzero character")
        self.calls += 1
        return self.pattern.constant + self.pattern.evaluate(nonzero_character)


def learn_pattern(n: int, constant: int, rank_oracle, delta: float,
                  rng: random.Random):
    """Learn the promised pattern with failure probability at most delta.

    At most binom(n,2)+22*n+7*t quadratic-field rank queries are made,
    t=ceil(log(delta)/log(43/64)), with known base rank constant.
    """
    if not 0 < delta < 1:
        raise ValueError("delta must be strictly between zero and one")
    cache = {0: constant}

    def value(x: int) -> int:
        if x not in cache:
            y = rank_oracle(x) - constant
            if y not in (0, 1):
                raise ValueError("Oracle violates the minimal-constituent promise")
            cache[x] = y
        return cache[x]

    def triple_difference(a: int, b: int, c: int) -> int:
        return (value(0) ^ value(a) ^ value(b) ^ value(c) ^ value(a ^ b)
                ^ value(a ^ c) ^ value(b ^ c) ^ value(a ^ b ^ c))

    t = math.ceil(math.log(delta) / math.log(Fraction(43, 64))) if n >= 3 else 0
    frame = None
    tests = 0
    for _ in range(t):
        a, b, c = (rng.randrange(1 << n) for _ in range(3))
        tests += 1
        if triple_difference(a, b, c):
            frame = a, b, c
            break
    forms = [0, 0, 0]
    if frame is not None:
        a, b, c = frame
        for i in range(n):
            e = 1 << i
            forms[0] |= triple_difference(e, b, c) << i
            forms[1] |= triple_difference(a, e, c) << i
            forms[2] |= triple_difference(a, b, e) << i

    def residual_value(x: int) -> int:
        cubic = parity(forms[0] & x) & parity(forms[1] & x) & parity(forms[2] & x)
        return value(x) ^ cubic

    terms = {0} if constant else set()
    singles = [residual_value(1 << i) for i in range(n)]
    for i in range(n):
        if singles[i] ^ constant:
            terms.add(1 << i)
        for j in range(i):
            if residual_value((1 << i) | (1 << j)) ^ singles[i] ^ singles[j] ^ constant:
                terms.add((1 << i) | (1 << j))
    learned = RankPattern(Quadratic(n, frozenset(terms)), tuple(forms))
    return learned, {
        "tests": tests,
        "test_budget": t,
        "nonzero_frame_found": frame is not None,
        "queries": len(cache) - 1,
        "query_bound": math.comb(n, 2) + 22 * n + 7 * t,
    }


def predicted_biases(n: int) -> set[Fraction]:
    m = (n + 1) // 2
    positive = {Fraction(1, 1 << k) for k in range(m + 1)}
    positive |= {Fraction(3, 1 << k) for k in range(2, m + 1)}
    return {Fraction(0)} | positive | {-x for x in positive}


def exhaustive_spectrum(n: int) -> dict:
    monomials = [0] + [1 << i for i in range(n)] + [
        (1 << i) | (1 << j) for i in range(n) for j in range(i)]
    truth_masks = [sum(1 << x for x in range(1 << n) if (x & t) == t)
                   for t in monomials]
    cubic_truth = sum(1 << x for x in range(1 << n) if x & 7 == 7)
    affine_cells = {sum(1 << x for x in range(1 << n) if x & 7 == y)
                    for y in range(8)}
    hist = [{}, {}]
    min_count = 0
    current = 0
    for k in range(1 << len(monomials)):
        if k:
            current ^= truth_masks[(k & -k).bit_length() - 1]
        for which, table in enumerate((current, current ^ cubic_truth)):
            w = table.bit_count()
            hist[which][w] = hist[which].get(w, 0) + 1
            if w == 1 << (n - 3):
                assert table in affine_cells, (n, k, which)
                min_count += 1
    biases = {Fraction((1 << n) - 2 * w, 1 << n) for h in hist for w in h}
    assert biases == predicted_biases(n)
    assert min_count == 8
    return {
        "dimension": n,
        "quadratic_coefficient_bits": len(monomials),
        "patterns_checked": 2 << len(monomials),
        "quadratic_weight_histogram": dict(sorted(hist[0].items())),
        "single_cubic_weight_histogram": dict(sorted(hist[1].items())),
        "biases": [str(x) for x in sorted(biases)],
        "spectrum_matches_formula": True,
        "minimal_weight_patterns": min_count,
        "all_minimal_supports_are_affine_codimension_three": True,
    }


def random_pattern(n: int, rng: random.Random, cubic: bool = True) -> RankPattern:
    available = [0] + [1 << i for i in range(n)] + [
        (1 << i) | (1 << j) for i in range(n) for j in range(i)]
    terms = frozenset(t for t in available if rng.randrange(2))
    forms = tuple(rng.randrange(1 << n) for _ in range(3)) if cubic else (0, 0, 0)
    return RankPattern(Quadratic(n, terms), forms)


def random_subspace(n: int, d: int, rng: random.Random) -> list[int]:
    basis = []
    while len(basis) < d:
        v = rng.randrange(1 << n)
        if independent(basis + [v]):
            basis.append(v)
    return basis


def affine_cell_pattern(n: int, forms: tuple[int, int, int], target: int) -> RankPattern:
    """Indicator of {x:(A(x),B(x),C(x))=target}, in the required representation."""
    a, b, c = ({1 << i for i in bit_positions(f)} for f in forms)
    sa, sb, sc = (1 ^ ((target >> i) & 1) for i in range(3))
    quadratic: set[int] = set()
    for take, termset in ((sc, affine_product(a, b)), (sb, affine_product(a, c)),
                          (sa, affine_product(b, c)), (sb & sc, a),
                          (sa & sc, b), (sa & sb, c), (sa & sb & sc, {0})):
        if take:
            quadratic ^= termset
    return RankPattern(Quadratic(n, frozenset(quadratic)), forms)


def brute_rank(pattern: RankPattern, basis: list[int]) -> int:
    points = [0]
    for v in basis:
        points += [x ^ v for x in points]
    return sum(pattern.evaluate(x) for x in points)


def run_checks(seed: int = 20261201, exhaustive_max: int = 6) -> dict:
    rng = random.Random(seed)
    exhaustive = [exhaustive_spectrum(n) for n in range(3, exhaustive_max + 1)]
    tomography_cases = 0
    gauss_checks = 0
    subspace_checks = 0
    extremal_geometry_cases = 0
    max_queries = 0
    for n in range(1, 11):
        for case in range(30):
            original = random_pattern(n, rng, cubic=(case % 3 != 0))
            expected_gauss = sum((-1) ** original.quadratic.evaluate(x)
                                 for x in range(1 << n))
            assert quadratic_gauss_sum(original.quadratic) == expected_gauss
            gauss_checks += 1
            oracle = QuadraticFieldRankOracle(original)
            learned, stats = learn_pattern(n, original.constant, oracle, 1e-12, rng)
            assert all(learned.evaluate(x) == original.evaluate(x) for x in range(1 << n))
            assert stats["queries"] == oracle.calls <= stats["query_bound"]
            max_queries = max(max_queries, oracle.calls)
            tomography_cases += 1
            for _ in range(8):
                d = rng.randrange(n + 1)
                basis = random_subspace(n, d, rng)
                exact = brute_rank(original, basis)
                assert original.rank_on_subspace(basis) == exact
                assert learned.rank_on_subspace(basis) == exact
                subspace_checks += 1
    for n in range(3, 11):
        forms = tuple(random_subspace(n, 3, rng))
        for target in range(8):
            extreme = affine_cell_pattern(n, forms, target)
            assert extreme.rank_on_subspace([1 << i for i in range(n)]) == 1 << (n - 3)
            for _ in range(5):
                basis = random_subspace(n, rng.randrange(n + 1), rng)
                equations = [(sum(parity(form & v) << j for j, v in enumerate(basis)),
                              (target >> i) & 1) for i, form in enumerate(forms)]
                cell = affine_solutions(len(basis), equations)
                geometric_count = 0 if cell is None else 1 << len(cell[1])
                assert extreme.rank_on_subspace(basis) == geometric_count
                assert brute_rank(extreme, basis) == geometric_count
                extremal_geometry_cases += 1
    # Check that the polynomial-time evaluator handles a large dimension with
    # no truth-table construction.  Add 47 independent hyperbolic pairs to
    # the canonical cubic, then 3 unused variables: n = 100.
    hyperbolic = frozenset((1 << i) | (1 << (i + 1)) for i in range(3, 97, 2))
    large = RankPattern(Quadratic(100, hyperbolic), (1, 2, 4))
    full_basis = [1 << i for i in range(100)]
    expected = (1 << 99) - 3 * (1 << 50)
    assert large.rank_on_subspace(full_basis) == expected
    return {
        "scope": "Finite Boolean verification; no imported arithmetic theorem is checked here.",
        "seed": seed,
        "exhaustive": exhaustive,
        "tomography_random_cases": tomography_cases,
        "quadratic_gauss_sum_bruteforce_checks": gauss_checks,
        "subspace_rank_bruteforce_checks": subspace_checks,
        "extremal_affine_geometry_checks": extremal_geometry_cases,
        "largest_observed_tomography_query_count": max_queries,
        "tomography_error_budget_per_case": "1e-12",
        "large_dimension_exact_check": {
            "dimension": 100,
            "hyperbolic_pairs": 47,
            "bias": "3/2^49",
            "rank": str(expected),
            "verified_without_enumeration": True,
        },
        "all_checks_passed": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", default="rank_spectrum_verification.json")
    parser.add_argument("--exhaustive-max", type=int, default=6, choices=range(3, 7))
    args = parser.parse_args()
    result = run_checks(exhaustive_max=args.exhaustive_max)
    Path(args.output).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "exhaustive"}, indent=2))
    print("Exhaustive dimensions:", [r["dimension"] for r in result["exhaustive"]])
    print("Total exhaustive patterns:", sum(r["patterns_checked"] for r in result["exhaustive"]))


if __name__ == "__main__":
    main()
