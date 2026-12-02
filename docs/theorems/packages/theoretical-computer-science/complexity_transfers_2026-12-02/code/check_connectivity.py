#!/usr/bin/env python3
"""Finite exact checks for parity compilation and hash-assisted enumeration.

This is a correctness reference, not an implementation of the imported fast
model counter or of the asymptotic linear-size hash construction.  Hash tests
use the complete dense-affine family on tiny Boolean cubes.  All arithmetic in
the compiler, moments, and probability assertions is exact integer arithmetic.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import random
import time


Term = int | bool


def neg(a: Term) -> Term:
    return not a if isinstance(a, bool) else -a


class CNF:
    def __init__(self, n: int):
        self.nvars = n
        self.clauses: list[tuple[int, ...]] = []

    def var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *literals: Term) -> None:
        out: set[int] = set()
        for a in literals:
            if isinstance(a, bool):
                if a:
                    return
                continue
            if -a in out:
                return
            out.add(a)
        self.clauses.append(tuple(sorted(out)))

    def gate(self, kind: str, a: Term, b: Term) -> Term:
        fn = {
            "xor": lambda x, y: x ^ y,
            "and": lambda x, y: x and y,
            "or": lambda x, y: x or y,
        }[kind]
        if isinstance(a, bool) and isinstance(b, bool):
            return bool(fn(a, b))
        if isinstance(a, bool):
            if kind == "xor":
                return neg(b) if a else b
            if kind == "and":
                return b if a else False
            return True if a else b
        if isinstance(b, bool):
            return self.gate(kind, b, a)
        z = self.var()
        for av, bv in product((False, True), repeat=2):
            # Exclude the one incorrect output for each pair of inputs.
            zv = not bool(fn(av, bv))
            self.add(neg(a) if av else a,
                     neg(b) if bv else b,
                     -z if zv else z)
        return z

    def cardinality(self, inputs: list[int], size: int) -> None:
        def add_binary(a: list[Term], b: list[Term]) -> list[Term]:
            carry: Term = False
            result: list[Term] = []
            for i in range(max(len(a), len(b))):
                ai = a[i] if i < len(a) else False
                bi = b[i] if i < len(b) else False
                t = self.gate("xor", ai, bi)
                result.append(self.gate("xor", t, carry))
                carry = self.gate("or", self.gate("and", ai, bi),
                                  self.gate("and", t, carry))
            result.append(carry)
            return result

        if size < 0 or size > len(inputs):
            self.add()
            return
        level: list[list[Term]] = [[x] for x in inputs]
        if not level:
            if size:
                self.add()
            return
        while len(level) > 1:
            level = [add_binary(level[i], level[i + 1])
                     if i + 1 < len(level) else level[i]
                     for i in range(0, len(level), 2)]
        for i, bit in enumerate(level[0]):
            self.add(bit if ((size >> i) & 1) else neg(bit))

    def affine_hash(self, n: int, rows: tuple[tuple[int, int], ...]) -> None:
        # A row is (input-mask, offset), with required output zero.
        for mask, offset in rows:
            bit: Term = bool(offset)
            for i in range(n):
                if (mask >> i) & 1:
                    bit = self.gate("xor", bit, i + 1)
            self.add(neg(bit))


def model_count(cnf: CNF, xmask: int | None = None, n: int = 0) -> int:
    clauses = tuple(cnf.clauses)
    if xmask is not None:
        clauses += tuple(((i + 1) if ((xmask >> i) & 1) else -(i + 1),)
                         for i in range(n))

    def solve(cs: tuple[tuple[int, ...], ...], assigned: dict[int, bool]) -> int:
        while True:
            if any(not c for c in cs):
                return 0
            units = [c[0] for c in cs if len(c) == 1]
            if not units:
                break
            for lit in units:
                v, val = abs(lit), lit > 0
                if v in assigned and assigned[v] != val:
                    return 0
                assigned[v] = val
            reduced = []
            for c in cs:
                if any(abs(lit) in assigned and assigned[abs(lit)] == (lit > 0)
                       for lit in c):
                    continue
                reduced.append(tuple(lit for lit in c if abs(lit) not in assigned))
            cs = tuple(reduced)
        if not cs:
            return 1 << (cnf.nvars - len(assigned))
        freq = Counter(abs(lit) for c in cs for lit in c)
        v = max(freq, key=freq.get)
        return (solve(cs + ((v,),), assigned.copy()) +
                solve(cs + ((-v,),), assigned.copy()))

    return solve(clauses, {})


def graph_edges(n: int, mask: int) -> tuple[tuple[int, int], ...]:
    return tuple(e for i, e in enumerate(combinations(range(n), 2))
                 if (mask >> i) & 1)


def bfs_connected(n: int, edges: tuple[tuple[int, int], ...], selected: int) -> bool:
    if selected == 0:
        return False
    start = (selected & -selected).bit_length() - 1
    seen = 1 << start
    queue = [start]
    for v in queue:
        for a, b in edges:
            u = b if a == v else a if b == v else -1
            if u >= 0 and ((selected >> u) & 1) and not ((seen >> u) & 1):
                seen |= 1 << u
                queue.append(u)
    return seen == selected


def dominates(n: int, edges: tuple[tuple[int, int], ...], selected: int) -> bool:
    reached = selected
    for u, v in edges:
        if (selected >> u) & 1:
            reached |= 1 << v
        if (selected >> v) & 1:
            reached |= 1 << u
    return reached == (1 << n) - 1


def graph_formulas(n: int, edges: tuple[tuple[int, int], ...], family: str,
                   mode: str = "plain",
                   hashes: tuple[tuple[tuple[int, int], ...], ...] = ()) -> list[CNF]:
    """Compile exactly the p=2 selector-and-color construction.

    Root tuples are enumerated externally.  The witness is the n input bits;
    auxiliary assignments are counted, rather than sampled or identified.
    """
    signs = (1, -1) if family == "connected_bipartitions" else (1,)
    formulas = []
    for roots in product(range(n), repeat=len(signs)):
        f = CNF(n)
        for sign, root in zip(signs, roots):
            literals = [sign * (v + 1) for v in range(n)]
            colors = [f.var() for _ in range(n)]
            f.add(literals[root])
            for v in range(root):
                f.add(-literals[v])
            f.add(-colors[root])
            for v in range(n):
                f.add(literals[v], -colors[v])
            for u, v in edges:
                f.add(-literals[u], -literals[v], -colors[u], colors[v])
                f.add(-literals[u], -literals[v], colors[u], -colors[v])
        if family == "connected_dominating":
            for v in range(n):
                selector = f.var()
                neighborhood = {v}
                for a, b in edges:
                    if a == v:
                        neighborhood.add(b)
                    if b == v:
                        neighborhood.add(a)
                # If all selected-neighbor literals are false, the selector
                # has two extensions and cancels modulo two.
                for u in neighborhood:
                    f.add(-selector, -(u + 1))
        if mode == "cardinality":
            f.cardinality(list(range(1, n + 1)), n // 2)
        elif mode == "pins":
            f.add(1)
            f.add(-n)
        elif mode == "xor_filter":
            f.add(f.gate("xor", 1, n))
        elif mode == "and_filter":
            f.add(f.gate("and", 1, -min(2, n)))
        elif mode != "plain":
            raise ValueError(mode)
        for h in hashes:
            f.affine_hash(n, h)
        formulas.append(f)
    return formulas


def brute_property(n: int, edges: tuple[tuple[int, int], ...], x: int,
                   family: str, mode: str) -> bool:
    good = bfs_connected(n, edges, x)
    if family == "connected_dominating":
        good = good and dominates(n, edges, x)
    elif family == "connected_bipartitions":
        good = good and bfs_connected(n, edges, ((1 << n) - 1) ^ x)
    if n == 0:
        return False
    if mode == "cardinality":
        good = good and x.bit_count() == n // 2
    elif mode == "pins":
        good = good and bool(x & 1) and not bool((x >> (n - 1)) & 1)
    elif mode == "xor_filter":
        good = good and bool((x & 1) ^ ((x >> (n - 1)) & 1))
    elif mode == "and_filter":
        good = good and bool(x & 1) and not bool((x >> (min(2, n) - 1)) & 1)
    return bool(good)


def check_compiler() -> dict:
    families = ("connected_sets", "connected_dominating", "connected_bipartitions")
    modes = ("plain", "cardinality", "pins", "xor_filter", "and_filter")
    rng = random.Random(2026120201)
    instances = [(n, g) for n in range(5) for g in range(1 << (n * (n - 1) // 2))]
    selected_five = sorted({0, (1 << 10) - 1, *[rng.randrange(1 << 10) for _ in range(12)]})
    instances.extend((5, g) for g in selected_five)
    checks = 0
    formulas_checked = 0
    max_width = 0
    max_vars = 0
    table = Counter()
    for n, g in instances:
        edges = graph_edges(n, g)
        for family, mode in product(families, modes):
            formulas = graph_formulas(n, edges, family, mode)
            formulas_checked += len(formulas)
            for f in formulas:
                max_vars = max(max_vars, f.nvars)
                max_width = max(max_width, max(map(len, f.clauses), default=0))
            for x in range(1 << n):
                actual = sum(model_count(f, x, n) for f in formulas) % 2
                expected = brute_property(n, edges, x, family, mode)
                assert actual == int(expected), (n, g, x, family, mode, actual, expected)
                checks += 1
                table[family] += 1
    assert max_width <= 4
    # A separate circuit-filter check includes two independently sampled hashes,
    # matching the outer-bucket plus inner-isolation variable ledger.
    hash_checks = 0
    for _ in range(80):
        n = rng.choice((2, 3, 4))
        edges = graph_edges(n, rng.randrange(1 << (n * (n - 1) // 2)))
        hashes = tuple(tuple((rng.randrange(1 << n), rng.randrange(2))
                             for _ in range(rng.randrange(n + 3))) for _ in range(2))
        fs = graph_formulas(n, edges, "connected_dominating", hashes=hashes)
        for x in range(1 << n):
            expected = brute_property(n, edges, x, "connected_dominating", "plain")
            expected = expected and all(hash_zero(x, h) for h in hashes)
            actual = sum(model_count(f, x, n) for f in fs) % 2
            assert actual == int(expected)
            hash_checks += 1
    return {
        "all_graphs_n_le_4": sum(1 << (n * (n - 1) // 2) for n in range(5)),
        "selected_n5_graph_masks": selected_five,
        "fixed_witness_parity_checks": checks,
        "root_formulas_constructed": formulas_checked,
        "by_family": dict(table),
        "modes": list(modes),
        "maximum_clause_width": max_width,
        "maximum_variables_in_non_hash_checks": max_vars,
        "nested_hash_cnf_parity_checks": hash_checks,
        "reference": "Exact DPLL extension counts compared with an independent BFS predicate.",
    }


def hash_zero(x: int, rows: tuple[tuple[int, int], ...]) -> bool:
    return all((((x & mask).bit_count() & 1) ^ offset) == 0 for mask, offset in rows)


def zero_bucket_distribution(n: int, k: int) -> Counter:
    rows = tuple((mask, offset) for mask in range(1 << n) for offset in range(2))
    distribution: Counter = Counter()
    for h in product(rows, repeat=k):
        bucket = sum(1 << x for x in range(1 << n) if hash_zero(x, h))
        distribution[bucket] += 1
    assert sum(distribution.values()) == 1 << ((n + 1) * k)
    return distribution


def check_moments() -> dict:
    rng = random.Random(2026120202)
    families = {
        2: list(range(1 << (1 << 2))),
        3: sorted({0, 255, 1, 128, 0x69, 0x96, *[rng.randrange(256) for _ in range(18)]}),
    }
    moment_checks = isolation_checks = map_count = 0
    smallest_isolation = Fraction(1)
    for n, sets in families.items():
        for k in range(n + 2):
            d = zero_bucket_distribution(n, k)
            total_maps = sum(d.values())
            map_count += total_maps
            for s in sets:
                m = s.bit_count()
                hist = Counter()
                for bucket, multiplicity in d.items():
                    hist[(s & bucket).bit_count()] += multiplicity
                e1 = Fraction(sum(x * count for x, count in hist.items()), total_maps)
                e2 = Fraction(sum(x * x * count for x, count in hist.items()), total_maps)
                mu = Fraction(m, 1 << k)
                expected_e2 = mu + Fraction(m * (m - 1), 1 << (2 * k))
                assert e1 == mu and e2 == expected_e2
                p1 = Fraction(hist[1], total_maps)
                assert p1 >= mu - mu * mu
                moment_checks += 1
                if m and k == (m - 1).bit_length() + 1:
                    assert p1 >= Fraction(3, 16)
                    isolation_checks += 1
                    smallest_isolation = min(smallest_isolation, p1)
    return {
        "n2_families_exhaustive": len(families[2]),
        "n3_selected_family_masks": families[3],
        "affine_maps_enumerated": map_count,
        "exact_first_and_second_moment_checks": moment_checks,
        "right_scale_singleton_checks": isolation_checks,
        "minimum_observed_right_scale_singleton_probability": str(smallest_isolation),
        "proven_bound_checked": "P(X=1) >= E[X] - E[X]^2 >= 3/16 at the chosen scale.",
        "hash_backend": "Complete dense-affine family; only finite validation, not the asymptotic linear-size construction.",
    }


def prefix_matches(x: int, prefix: tuple[int, ...]) -> bool:
    return all(((x >> i) & 1) == bit for i, bit in enumerate(prefix))


def parity_find(n: int, s: set[int], prefix: tuple[int, ...],
                outer: tuple[tuple[int, int], ...], rng: random.Random,
                stats: Counter, inject_failure: bool = False) -> int | None:
    eligible = {x for x in s if prefix_matches(x, prefix) and hash_zero(x, outer)}
    stats["find_calls"] += 1
    if inject_failure and stats["find_calls"] % 5 == 0:
        if eligible:
            stats["false_negative_calls"] += 1
        return None
    for _ in range(24):
        k = rng.randrange(1, n + 2)
        inner = tuple((rng.randrange(1 << n), rng.randrange(2)) for _ in range(k))
        bucket = {x for x in eligible if hash_zero(x, inner)}
        stats["parity_calls"] += 1
        if len(bucket) % 2 == 0:
            continue
        p = prefix
        # An odd parent has one odd child.  No randomized existence oracle is
        # needed for extraction, and the exact parity invariant never fails.
        while len(p) < n:
            left = p + (0,)
            odd_left = sum(prefix_matches(x, left) for x in bucket) % 2
            stats["parity_calls"] += 1
            p = left if odd_left else p + (1,)
        answer = sum(bit << i for i, bit in enumerate(p))
        assert answer in eligible and answer in bucket
        stats["successful_find_calls"] += 1
        return answer
    if eligible:
        stats["false_negative_calls"] += 1
    return None


def capped_enumerate(n: int, s: set[int], prefix: tuple[int, ...],
                     outer: tuple[tuple[int, int], ...], cap: int, seed: int,
                     inject_failure: bool = False) -> tuple[list[int], Counter]:
    rng = random.Random(seed)
    tasks = [prefix]
    answers: list[int] = []
    stats: Counter = Counter()
    while tasks and len(answers) < cap:
        p = tasks.pop()
        witness = parity_find(n, s, p, outer, rng, stats, inject_failure)
        if witness is None:
            continue
        assert witness not in answers
        answers.append(witness)
        # Partition all other members of this prefix class by the first bit
        # where they differ from the returned witness; these are disjoint.
        for i in reversed(range(len(p), n)):
            sibling = tuple((witness >> j) & 1 for j in range(i)) + (1 - ((witness >> i) & 1),)
            tasks.append(sibling)
    assert stats["find_calls"] <= 1 + n * len(answers)
    return answers, stats


def check_enumeration() -> dict:
    rng = random.Random(2026120203)
    cases = checks = successes = injected = 0
    totals: Counter = Counter()
    for n in (2, 3):
        masks = list(range(16)) if n == 2 else sorted({0, 255, 1, 0x69, *[rng.randrange(256) for _ in range(12)]})
        prefixes = [p for d in range(n + 1) for p in product((0, 1), repeat=d)]
        for smask in masks:
            s = {x for x in range(1 << n) if (smask >> x) & 1}
            for prefix in prefixes:
                outer = tuple((rng.randrange(1 << n), rng.randrange(2))
                              for _ in range(rng.randrange(3)))
                eligible = {x for x in s if prefix_matches(x, prefix) and hash_zero(x, outer)}
                for cap in (1, 2, 4, (1 << n) + 1):
                    for failures in (False, True):
                        answers, stats = capped_enumerate(n, s, prefix, outer, cap,
                                                         rng.randrange(1 << 32), failures)
                        assert len(answers) == len(set(answers))
                        assert set(answers) <= eligible
                        assert len(answers) <= min(cap, len(eligible))
                        assert stats["find_calls"] <= 1 + n * cap
                        if not stats["false_negative_calls"]:
                            assert len(answers) == min(cap, len(eligible))
                            successes += 1
                        if failures:
                            injected += 1
                        totals.update(stats)
                        checks += 1
                cases += 1
    return {
        "family_prefix_outer_hash_cases": cases,
        "capped_enumeration_runs": checks,
        "runs_without_false_negatives": successes,
        "runs_with_adversarial_false_negative_injection_enabled": injected,
        "aggregate_operations": dict(totals),
        "always_verified": ["all returned witnesses are valid", "no duplicate witnesses",
                            "cap respected", "at most 1 + n*cap Find calls on every tape"],
        "verified_when_no_oracle_error": "The returned count is min(cap, actual bucket size).",
        "backend": "Exact parity on tiny explicit witness sets; randomized dense-affine isolation plus deterministic parity extraction.",
    }


def check_gate_truth_tables() -> dict:
    checks = 0
    for kind in ("and", "or", "xor"):
        for a in (1, -1):
            for b in (2, -2):
                for x in range(4):
                    for target in (False, True):
                        f = CNF(2)
                        z = f.gate(kind, a, b)
                        f.add(z if target else neg(z))
                        av = bool(x & 1) ^ (a < 0)
                        bv = bool(x & 2) ^ (b < 0)
                        expected = {"and": av and bv, "or": av or bv, "xor": av ^ bv}[kind] == target
                        assert model_count(f, x, 2) == int(expected)
                        checks += 1
    for n in range(1, 8):
        for k in range(n + 1):
            f = CNF(n)
            f.cardinality(list(range(1, n + 1)), k)
            for x in range(1 << n):
                assert model_count(f, x, n) == int(x.bit_count() == k)
                checks += 1
    return {"signed_gate_and_unique_cardinality_extension_checks": checks}


def check_odd_fibers() -> dict:
    """Check the odd-support identity for small CNFs with hidden variables.

    Fiber cardinalities are independently obtained by enumerating assignments
    to the hidden variables.  The other side is a DPLL count of the whole CNF
    with a unique-extension hash circuit and visible-variable pins adjoined.
    Positive even fibers are deliberately included and must cancel.
    """
    rng = random.Random(2026120204)
    formula_count = restricted_checks = fiber_count_checks = enum_checks = 0
    odd_fibers = positive_even_fibers = zero_fibers = 0
    max_width = 0
    enum_false_negatives = 0
    parameter_pairs = ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2))
    for n, m in parameter_pairs:
        total_vars = n + m
        candidates = [CNF(total_vars), CNF(total_vars)]
        candidates[1].add()  # Unsatisfiable formula, including N=0.
        if total_vars:
            f = CNF(total_vars)
            f.add(total_vars)
            candidates.append(f)
        if n and m:
            # F=(x_1 OR y_1) has an odd fiber for x_1=0 and a positive
            # even fiber for x_1=1 when m=1.
            f = CNF(total_vars)
            f.add(1, n + 1)
            candidates.append(f)
            f = CNF(total_vars)
            f.add(-1, n + 1)
            f.add(1, -(n + 1))  # y_1=x_1; other hidden bits remain free.
            candidates.append(f)
        for _ in range(8):
            f = CNF(total_vars)
            for _ in range(rng.randrange(8)):
                width = rng.randrange(min(3, total_vars) + 1)
                variables = rng.sample(range(1, total_vars + 1), width)
                f.add(*(v if rng.randrange(2) else -v for v in variables))
            candidates.append(f)
        for f in candidates:
            formula_count += 1
            max_width = max(max_width, max(map(len, f.clauses), default=0))
            fibers = {}
            for x in range(1 << n):
                count = 0
                for y in range(1 << m):
                    assignment = x | (y << n)
                    count += all(any(bool((assignment >> (abs(lit) - 1)) & 1) == (lit > 0)
                                         for lit in clause) for clause in f.clauses)
                fibers[x] = count
                assert model_count(f, x, n) == count
                fiber_count_checks += 1
                if count & 1:
                    odd_fibers += 1
                elif count:
                    positive_even_fibers += 1
                else:
                    zero_fibers += 1
            odd_support = {x for x, count in fibers.items() if count & 1}
            for filter_index in range(4):
                # First test has no restrictions.  The others use arbitrary
                # prefix pins and an independently generated affine filter.
                prefix = () if filter_index == 0 else tuple(rng.randrange(2)
                                                            for _ in range(rng.randrange(n + 1)))
                outer = () if filter_index == 0 else tuple(
                    (rng.randrange(1 << n), rng.randrange(2))
                    for _ in range(rng.randrange(n + 2)))
                filtered = CNF(total_vars)
                filtered.clauses = list(f.clauses)
                for i, bit in enumerate(prefix):
                    filtered.add((i + 1) if bit else -(i + 1))
                filtered.affine_hash(n, outer)
                expected_support = {x for x in odd_support
                                    if prefix_matches(x, prefix) and hash_zero(x, outer)}
                assert model_count(filtered) % 2 == len(expected_support) % 2
                restricted_checks += 1
                for cap in (1, 2, (1 << n) + 1):
                    returned, stats = capped_enumerate(n, odd_support, prefix, outer,
                                                       cap, rng.randrange(1 << 32))
                    assert set(returned) <= expected_support
                    assert len(returned) == len(set(returned))
                    assert len(returned) <= min(cap, len(expected_support))
                    if not stats["false_negative_calls"]:
                        assert len(returned) == min(cap, len(expected_support))
                    enum_false_negatives += stats["false_negative_calls"]
                    enum_checks += 1
    assert positive_even_fibers > 0 and odd_fibers > 0
    assert max_width <= 3
    return {
        "visible_hidden_variable_counts": [list(pair) for pair in parameter_pairs],
        "fixed_width_formulas": formula_count,
        "maximum_base_clause_width": max_width,
        "independent_brute_fiber_count_checks": fiber_count_checks,
        "restricted_cnf_parity_equals_odd_support_parity_checks": restricted_checks,
        "odd_fibers_seen": odd_fibers,
        "positive_even_fibers_seen_and_excluded": positive_even_fibers,
        "zero_fibers_seen": zero_fibers,
        "odd_support_finder_and_enumeration_runs": enum_checks,
        "finder_false_negatives_observed": enum_false_negatives,
        "identity": "#F(x,y) with visible filter and pins, modulo 2, equals the filtered visible odd-support cardinality modulo 2.",
        "scope": "Odd-support only: positive even fibers are excluded, so this is not existential projected counting.",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "verification" / "connectivity_checks.json")
    args = parser.parse_args()
    start = time.monotonic()
    report = {
        "status": "pass",
        "scope": "Finite exact validation; not a proof of the asymptotic imported algorithms.",
        "gate_checks": check_gate_truth_tables(),
        "connectivity_compiler": check_compiler(),
        "hash_moments": check_moments(),
        "witness_enumeration": check_enumeration(),
        "odd_fiber_support": check_odd_fibers(),
        "limitations": [
            "The fast bounded-width model counter is an imported premise, not implemented here.",
            "Dense-affine hashes are used only for tiny reference checks; the asymptotic theorem uses a uniform linear-size hash family.",
            "Finite checks do not certify priority or replace the mathematical proofs."
        ],
    }
    report["elapsed_seconds"] = round(time.monotonic() - start, 3)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "output": str(args.output),
                      "elapsed_seconds": report["elapsed_seconds"],
                      "cnf_parity_checks": report["connectivity_compiler"]["fixed_witness_parity_checks"],
                      "enumeration_runs": report["witness_enumeration"]["capped_enumeration_runs"]}))


if __name__ == "__main__":
    main()
