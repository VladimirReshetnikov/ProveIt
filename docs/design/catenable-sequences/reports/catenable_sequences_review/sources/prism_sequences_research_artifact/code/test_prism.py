#!/usr/bin/env python3
"""Independent, dependency-free semantic and invariant tests for Prism.

Run from any directory:
    python3 test_prism.py --output ../results/verification.json

This tests the implementation against flat-list semantics, independently decodes
its lazy trees, exhaustively checks the projection algebra, and inspects actual
reachable payloads after erasure. It is not a machine-checked asymptotic proof.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
import time
from collections import Counter
from dataclasses import asdict, is_dataclass
from pathlib import Path
from typing import Any, Iterable

from prism_core import Prism, ProjectionFamily, Record, Stats


COUNTS: Counter[str] = Counter()


def check(condition: bool, message: str = "check failed") -> None:
    COUNTS["assertions"] += 1
    if not condition:
        raise AssertionError(message)


def pairs(records: Iterable[Record]) -> list[tuple[int, Any]]:
    return [(r.label, r.payload) for r in records]


def flat_map(records: list[Record], mapping: tuple[int | None, ...]) -> list[Record]:
    return [Record(mapping[r.label], r.payload) for r in records
            if mapping[r.label] is not None and mapping[r.label] != -1]


def project(records: list[Record], mask: int) -> list[Record]:
    return [r for r in records if (mask >> r.label) & 1]


def compose(g: tuple[int | None, ...], f: tuple[int | None, ...]) -> tuple[int | None, ...]:
    return tuple(None if x is None or x == -1 else g[x] for x in f)


def preimage(mapping: tuple[int | None, ...], mask: int) -> int:
    return sum(1 << a for a, b in enumerate(mapping)
               if b is not None and b != -1 and ((mask >> b) & 1))


def maps(q: int) -> list[tuple[int | None, ...]]:
    return list(itertools.product((None, *range(q)), repeat=q))


def words(q: int, max_length: int) -> Iterable[tuple[int, ...]]:
    for n in range(max_length + 1):
        yield from itertools.product(range(q), repeat=n)


def histogram(records: list[Record], q: int) -> tuple[int, ...]:
    return tuple(sum(r.label == a for r in records) for a in range(q))


def decode(node: Any, q: int, outer: tuple[int, ...] | None = None) -> list[Record]:
    """Interpret tags without calling the implementation's query methods."""
    if node is None:
        return []
    outer = tuple(range(q)) if outer is None else outer
    tag = node.tag
    effective = outer if tag is None else tuple(outer[tag[a]] for a in range(q))
    if node.record is not None:
        return [Record(effective[node.record.label], node.record.payload)]
    result = decode(node.left, q, effective) + decode(node.right, q, effective)
    if node.rev:
        result.reverse()
    return result


def inspect_tree(node: Any, q: int, seen: set[int]) -> None:
    if node is None or id(node) in seen:
        return
    seen.add(id(node))
    check(node.length > 0, "nonempty node must have positive length")
    if node.record is not None:
        check(node.left is None and node.right is None, "leaf has children")
        check(node.length == 1, "leaf length")
        check(node.height == 1, "leaf height")
        raw = tuple(int(a == node.record.label) for a in range(q))
    else:
        check(node.left is not None and node.right is not None, "unary/empty internal node")
        inspect_tree(node.left, q, seen)
        inspect_tree(node.right, q, seen)
        check(node.length == node.left.length + node.right.length, "cached length")
        check(node.height == 1 + max(node.left.height, node.right.height), "cached height")
        check(abs(node.left.height - node.right.height) <= 1, "AVL balance")
        raw = tuple(node.left.hist[a] + node.right.hist[a] for a in range(q))
    tag = node.tag
    if tag is not None:
        check(len(tag) == q and all(isinstance(a, int) and 0 <= a < q for a in tag),
              "tag must be a total map")
        transformed = [0] * q
        for a in range(q):
            transformed[tag[a]] += raw[a]
        raw = tuple(transformed)
    check(tuple(node.hist) == raw, "cached histogram under lazy tag")
    check(sum(node.hist) == node.length, "histogram mass")
    COUNTS["structural_nodes_checked"] += 1


def verify(sequence: Prism, expected: list[Record], *, structural: bool = True,
           all_projections: bool = True) -> None:
    q = sequence.q
    check(len(sequence) == len(expected), "public length")
    check(pairs(sequence.to_list()) == pairs(expected), "full sequence semantics")
    check(tuple(sequence.histogram) == histogram(expected, q), "public histogram")
    if not all_projections:
        return
    check(len(sequence.roots) == len(sequence.family.masks), "projection root count")
    seen: set[int] = set()
    for mask, root in zip(sequence.family.masks, sequence.roots):
        wanted = project(expected, mask)
        check(pairs(decode(root, q)) == pairs(wanted), f"projection semantics, mask={mask}")
        check((0 if root is None else root.length) == len(wanted), "projection length")
        if structural:
            inspect_tree(root, q, seen)
    COUNTS["versions_fully_verified"] += 1


def expect_raises(exception: type[Exception] | tuple[type[Exception], ...], function: Any) -> None:
    try:
        function()
    except exception:
        COUNTS["expected_errors"] += 1
    else:
        raise AssertionError("expected exception was not raised")


def stats_dict(stats: Stats) -> dict[str, int]:
    if is_dataclass(stats):
        return {k: int(v) for k, v in asdict(stats).items()}
    return {name: int(getattr(stats, name)) for name in (
        "node_copies", "action_applications", "projection_routes", "join_visits",
        "split_visits", "index_visits", "leaf_reads")}


def algebra_checks() -> dict[str, int]:
    result: Counter[str] = Counter()
    for q in range(1, 4):
        all_maps = maps(q)
        all_masks = range(1 << q)
        for f in all_maps:
            for g in all_maps:
                h = compose(g, f)
                for mask in all_masks:
                    check(preimage(h, mask) == preimage(f, preimage(g, mask)),
                          "inverse-image composition")
                    result["inverse_image_composition_cases"] += 1
                for word in words(q, 4):
                    records = [Record(a, i) for i, a in enumerate(word)]
                    check(pairs(flat_map(flat_map(records, f), g)) == pairs(flat_map(records, h)),
                          "flat semantic composition")
                    result["flat_composition_cases"] += 1
        for word in words(q, 4):
            records = [Record(a, i) for i, a in enumerate(word)]
            for f in all_maps:
                mapped = flat_map(records, f)
                total = tuple(0 if b is None else b for b in f)
                for mask in all_masks:
                    check(pairs(project(mapped, mask)) ==
                          pairs(flat_map(project(records, preimage(f, mask)), total)),
                          "projection/erasure routing identity")
                    result["routing_identity_cases"] += 1
                for k in range(len(mapped) + 1):
                    prefix_hist = histogram(mapped[:k], q)
                    for mask in all_masks:
                        projected = project(mapped, mask)
                        cut = sum(prefix_hist[a] for a in range(q) if (mask >> a) & 1)
                        check(pairs(projected[:cut]) == pairs(project(mapped[:k], mask)),
                              "split synchronization identity")
                        check(pairs(projected[cut:]) == pairs(project(mapped[k:], mask)),
                              "split synchronization suffix")
                        result["split_synchronization_cases"] += 1
    return dict(result)


def exhaustive_implementation() -> dict[str, int]:
    result: Counter[str] = Counter()
    for q in range(1, 4):
        all_maps = maps(q)
        for word in words(q, 4):
            expected = [Record(a, i) for i, a in enumerate(word)]
            original = Prism.from_records(expected, q)
            verify(original, expected)
            verify(original.reverse(), list(reversed(expected)))
            result["source_words"] += 1
            for f in all_maps:
                transformed = original.relabel(f)
                wanted = flat_map(expected, f)
                verify(transformed, wanted)
                result["erasing_map_cases"] += 1
                for i, record in enumerate(wanted):
                    check(pairs([transformed.at(i)]) == pairs([record]), "indexed access after erasure")
                    result["indexed_access_cases"] += 1
                for k in range(len(wanted) + 1):
                    left, right = transformed.split(k)
                    verify(left, wanted[:k])
                    verify(right, wanted[k:])
                    verify(left.concat(right), wanted)
                    result["split_rejoin_cases"] += 1
                # The input and every shared leaf still have their original meaning.
                check(pairs(original.to_list()) == pairs(expected), "source changed by branch transform")
        # Actual implementation composition on a sequence containing every class,
        # with repeated classes and distinct payloads to detect order errors.
        base = [Record(a, i) for i, a in enumerate(list(range(q)) * 3)]
        original = Prism.from_records(base, q)
        for f in all_maps:
            intermediate = original.relabel(f)
            for g in all_maps:
                twice = intermediate.relabel(g)
                once = original.relabel(compose(g, f))
                wanted = flat_map(flat_map(base, f), g)
                verify(twice, wanted)
                verify(once, wanted)
                result["implementation_composition_cases"] += 1
        verify(original.concat(original), base + base)
    return dict(result)


def closure_by_definition(family: ProjectionFamily, mapping: tuple[int | None, ...]) -> bool:
    masks_set = set(family.masks)
    return all(preimage(mapping, mask) in masks_set for mask in masks_set)


def monotone_suffix(mapping: tuple[int | None, ...]) -> bool:
    values = [-1 if a is None else a for a in mapping]
    return all(a <= b for a, b in zip(values, values[1:]))


def monotone_interval(mapping: tuple[int | None, ...]) -> bool:
    survivors = [i for i, a in enumerate(mapping) if a is not None]
    if not survivors:
        return True
    if survivors != list(range(survivors[0], survivors[-1] + 1)):
        return False
    values = [mapping[i] for i in survivors]
    return (all(a <= b for a, b in zip(values, values[1:])) or
            all(a >= b for a, b in zip(values, values[1:])))


def family_checks() -> dict[str, Any]:
    result: dict[str, Any] = {"enumeration": []}
    for q in range(1, 4):
        for kind, make, characterization in (
            ("suffixes", ProjectionFamily.suffixes, monotone_suffix),
            ("intervals", ProjectionFamily.intervals, monotone_interval),
        ):
            family = make(q)
            source = [Record(a, i) for i, a in enumerate(list(range(q)) * 2)]
            sequence = Prism.from_records(source, q, family=family)
            allowed = rejected = 0
            for f in maps(q):
                admissible = closure_by_definition(family, f)
                check(admissible == characterization(f), f"{kind} exact map characterization")
                if admissible:
                    routed = tuple(family.preimages(f))
                    check(routed == tuple(preimage(f, mask) for mask in family.masks), "family preimages")
                    wanted = flat_map(source, f)
                    transformed = sequence.relabel(f)
                    verify(transformed, wanted)
                    for k in range(len(wanted) + 1):
                        left, right = transformed.split(k)
                        verify(left, wanted[:k])
                        verify(right, wanted[k:])
                        verify(left.concat(right), wanted)
                    allowed += 1
                else:
                    expect_raises(ValueError, lambda f=f: family.preimages(f))
                    expect_raises(ValueError, lambda f=f: sequence.relabel(f))
                    rejected += 1
            result["enumeration"].append({"q": q, "family": kind,
                                          "roots": len(family.masks),
                                          "admissible_maps": allowed, "rejected_maps": rejected})
    return result


def filter_and_compiler_checks() -> dict[str, int]:
    result: Counter[str] = Counter()
    for q in range(1, 4):
        full = (1 << q) - 1
        for word in words(q, 4):
            records = [Record(a, i) for i, a in enumerate(word)]
            source = Prism.from_records(records, q)
            for mask in range(1 << q):
                stats = Stats()
                filtered = source.filter_mask(mask, stats=stats)
                verify(filtered, project(records, mask))
                check(stats.node_copies == 0, "pure filter allocates AVL nodes")
                check(stats.leaf_reads == 0 and stats.node_visits == 0,
                      "pure filter scans tree nodes")
                check(stats.projection_routes == 1 << q, "pure filter route count")
                result["pure_filter_cases"] += 1
            check(pairs(source.to_list()) == pairs(records), "filter mutated source")
        for factory in (ProjectionFamily.suffixes, ProjectionFamily.intervals):
            family = factory(q)
            records = [Record(a, a) for a in range(q)]
            source = Prism.from_records(records, q, family=family)
            for mask in range(1 << q):
                admissible = all((part & mask) in family.masks for part in family.masks)
                if admissible:
                    verify(source.filter_mask(mask), project(records, mask))
                else:
                    expect_raises(ValueError, lambda mask=mask: source.filter_mask(mask))
                result["restricted_filter_cases"] += 1
        # Independent minimality check: enumerate every possible candidate family
        # containing empty/full, not merely replay the compiler's traversal.
        optional = [mask for mask in range(1 << q) if mask not in (0, full)]
        candidates = [{0, full} | {mask for i, mask in enumerate(optional) if (choice >> i) & 1}
                      for choice in range(1 << len(optional))]
        for f in maps(q):
            generated = set(ProjectionFamily.from_generators(q, [f]).masks)
            closed_candidates = [family for family in candidates
                                 if all(preimage(f, mask) in family for mask in family)]
            least = set.intersection(*closed_candidates)
            check(generated == least, "compiler does not produce least closed family")
            result["generator_minimality_cases"] += 1
        erase_one = [tuple(None if a == erased else a for a in range(q))
                     for erased in range(q)]
        generated_full = ProjectionFamily.from_generators(q, erase_one)
        check(generated_full.masks == tuple(range(1 << q)),
              "independent erasures must generate all subsets")
        suffix_generators = [tuple(None if a < threshold else a for a in range(q))
                             for threshold in range(1, q)]
        check(ProjectionFamily.from_generators(q, suffix_generators).masks ==
              ProjectionFamily.suffixes(q).masks, "suffix generator closure")
        total_generators = list(itertools.product(range(q), repeat=q))
        compact = ProjectionFamily.from_generators(q, total_generators)
        check(compact.masks == (0, full), "total relabeling requires no proper projections")
        records = [Record(a, i) for i, a in enumerate(list(range(q)) * 2)]
        source = Prism.from_records(records, q, family=compact)
        for f in total_generators:
            verify(source.relabel(f), flat_map(records, f))
            result["compact_total_map_cases"] += 1
    return dict(result)


def boundary_and_error_checks() -> dict[str, int]:
    q = 3
    empty = Prism.empty(q)
    verify(empty, [])
    for mapping in maps(q):
        verify(empty.relabel(mapping), [])
    expect_raises((IndexError, ValueError), lambda: empty.at(0))
    expect_raises((IndexError, ValueError), lambda: empty.pop_front())
    expect_raises((IndexError, ValueError), lambda: empty.pop_back())
    sequence = Prism.from_records([Record(0, "a"), Record(1, "b"), Record(2, "c")], q)
    expect_raises((IndexError, ValueError), lambda: sequence.split(-1))
    expect_raises((IndexError, ValueError), lambda: sequence.split(4))
    expect_raises((IndexError, ValueError), lambda: sequence.at(3))
    expect_raises(ValueError, lambda: sequence.relabel((0, 1)))
    expect_raises(ValueError, lambda: sequence.relabel((0, 1, 3)))
    verify(sequence.relabel((-1, 1, -1)), [Record(1, "b")])
    # Noninjective maps exercise histogram mass transfer and repeated projection routing.
    verify(sequence.relabel((2, 2, 2)), [Record(2, x) for x in ("a", "b", "c")])
    verify(sequence.relabel((None, None, None)), [])
    return {"completed": 1}


def random_branches(seed: int = 0x505249534D, operations: int = 12000) -> dict[str, Any]:
    rng = random.Random(seed)
    q = 4
    next_payload = 0
    op_counts: Counter[str] = Counter()

    def fresh_record() -> Record:
        nonlocal next_payload
        next_payload += 1
        return Record(rng.randrange(q), next_payload)

    pool: list[tuple[Prism, list[Record]]] = []
    for _ in range(24):
        contents = [fresh_record() for _ in range(rng.randrange(1, 81))]
        pool.append((Prism.from_records(contents, q), contents))
    max_length = max(len(x[1]) for x in pool)

    for step in range(operations):
        source, expected = rng.choice(pool)
        old_pairs = pairs(expected)
        choice = rng.randrange(100)
        if step % 97 == 0 and len(expected) <= 128:
            new, wanted = source.concat(source), expected + expected
            op = "self_concat"
        elif choice < 20 and len(expected) < 256:
            record = fresh_record()
            if choice % 2:
                new, wanted = source.push_front(record), [record] + expected
                op = "push_front"
            else:
                new, wanted = source.push_back(record), expected + [record]
                op = "push_back"
        elif choice < 37:
            k = rng.randrange(len(expected) + 1)
            left, right = source.split(k)
            verify(left, expected[:k], structural=False, all_projections=(step % 17 == 0))
            verify(right, expected[k:], structural=False, all_projections=(step % 17 == 0))
            new, wanted = (left, expected[:k]) if rng.randrange(2) else (right, expected[k:])
            op = "split"
        elif choice < 47:
            other, right_contents = rng.choice(pool)
            if len(expected) + len(right_contents) <= 256:
                new, wanted = source.concat(other), expected + right_contents
                op = "concat"
            else:
                k = rng.randrange(len(expected) + 1)
                new, wanted = source.split(k)[0], expected[:k]
                op = "bounded_split"
        elif choice < 60:
            mapping = tuple(None if rng.randrange(8) == 0 else rng.randrange(q) for _ in range(q))
            new, wanted = source.relabel(mapping), flat_map(expected, mapping)
            op = "relabel"
        elif choice < 67 and expected:
            k, record = rng.randrange(len(expected)), fresh_record()
            new, wanted = source.set(k, record), expected[:k] + [record] + expected[k + 1:]
            op = "set"
        elif choice < 74:
            new, wanted = source.reverse(), list(reversed(expected))
            op = "reverse"
        elif choice < 81:
            left = rng.randrange(len(expected) + 1)
            right = rng.randrange(left, len(expected) + 1)
            mapping = tuple(None if rng.randrange(5) == 0 else rng.randrange(q) for _ in range(q))
            new = source.range_transform(left, right, mapping)
            wanted = expected[:left] + flat_map(expected[left:right], mapping) + expected[right:]
            op = "range_transform"
        elif choice < 89 and expected:
            if choice % 2:
                record, new = source.pop_front()
                check(pairs([record]) == pairs(expected[:1]), "pop_front value")
                wanted = expected[1:]
                op = "pop_front"
            else:
                record, new = source.pop_back()
                check(pairs([record]) == pairs(expected[-1:]), "pop_back value")
                wanted = expected[:-1]
                op = "pop_back"
        elif choice < 94 and expected:
            k = rng.randrange(len(expected))
            check(pairs([source.at(k)]) == pairs([expected[k]]), "random at")
            new, wanted = source, list(expected)
            op = "at"
        else:
            wanted = [fresh_record() for _ in range(rng.randrange(1, 81))]
            new = Prism.from_records(wanted, q)
            op = "fresh"
        op_counts[op] += 1
        verify(new, wanted, structural=(step % 17 == 0), all_projections=(step % 17 == 0))
        check(pairs(source.to_list()) == old_pairs, "historical source was mutated")
        if step % 53 == 0:
            historical, historical_contents = rng.choice(pool)
            verify(historical, historical_contents)
        if len(pool) < 128:
            pool.append((new, wanted))
        else:
            pool[rng.randrange(len(pool))] = (new, wanted)
        max_length = max(max_length, len(wanted))
    for sequence, expected in pool:
        verify(sequence, expected)
    return {"seed": seed, "operations": operations, "operation_counts": dict(op_counts),
            "retained_branch_pool": len(pool), "maximum_sequence_length": max_length,
            "distinct_payloads_created": next_payload}


class Payload:
    __slots__ = ("serial",)

    def __init__(self, serial: int):
        self.serial = serial


def reachable_payloads(sequence: Prism) -> tuple[set[int], int, int]:
    stack = list(sequence.roots)
    seen: set[int] = set()
    payloads: set[int] = set()
    leaves = 0
    while stack:
        node = stack.pop()
        if node is None or id(node) in seen:
            continue
        seen.add(id(node))
        if node.record is not None:
            payloads.add(id(node.record.payload))
            leaves += 1
        else:
            stack.extend((node.left, node.right))
    return payloads, len(seen), leaves


def sparse_survivor_checks() -> dict[str, Any]:
    result = []
    for n in (1, 32, 1024, 16384):
        payloads = [Payload(i) for i in range(n)]
        winner = n // 2
        records = [Record(2 if i == winner else i % 2, p) for i, p in enumerate(payloads)]
        source = Prism.from_records(records, 3)
        stats = Stats()
        singleton = source.relabel((None, None, 1), stats=stats)
        verify(singleton, [Record(1, payloads[winner])])
        reachable, node_count, leaf_count = reachable_payloads(singleton)
        check(reachable == {id(payloads[winner])}, "filtered result retains an erased payload")
        root = singleton.roots[singleton.family.full_index]
        check(root is not None and root.height == 1, "singleton retains historic height")
        query_stats = Stats()
        check(singleton.at(0, stats=query_stats).payload is payloads[winner], "singleton payload")
        check(query_stats.index_visits <= 1, "singleton query traverses ghosts")
        erased_stats = Stats()
        erased = source.relabel((None, None, None), stats=erased_stats)
        verify(erased, [])
        check(reachable_payloads(erased)[0] == set(), "empty result retains payload")
        # A second alphabet collision and erasure must still retain no removed data.
        surviving_again = singleton.relabel((0, 2, 0)).relabel((None, None, 0))
        verify(surviving_again, [Record(0, payloads[winner])])
        check(reachable_payloads(surviving_again)[0] == {id(payloads[winner])},
              "composed erasure retains removed payload")
        result.append({"source_length": n, "surviving_length": len(singleton),
                       "reachable_nodes": node_count, "reachable_leaf_nodes": leaf_count,
                       "distinct_reachable_payloads": len(reachable),
                       "root_height": root.height, "transform_counts": stats_dict(stats),
                       "query_counts": stats_dict(query_stats),
                       "erase_all_counts": stats_dict(erased_stats)})
    return {"cases": result}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parents[1] / "results" / "verification.json")
    parser.add_argument("--random-operations", type=int, default=12000)
    arguments = parser.parse_args()
    started = time.perf_counter()
    report: dict[str, Any] = {"status": "running", "test_file": Path(__file__).name,
                             "python": sys.version, "sections": {}}
    sections = [
        ("algebra", algebra_checks),
        ("boundary_errors", boundary_and_error_checks),
        ("families", family_checks),
        ("filter_and_compiler", filter_and_compiler_checks),
        ("exhaustive_implementation", exhaustive_implementation),
        ("random_branches", lambda: random_branches(operations=arguments.random_operations)),
        ("sparse_survivors", sparse_survivor_checks),
    ]
    try:
        for name, function in sections:
            before = time.perf_counter()
            section = function()
            section["elapsed_seconds"] = round(time.perf_counter() - before, 6)
            report["sections"][name] = section
            print(f"PASS {name}: {section}", flush=True)
        report["status"] = "passed"
    except Exception as error:
        report["status"] = "failed"
        report["error"] = {"type": type(error).__name__, "message": str(error)}
        raise
    finally:
        report["counts"] = dict(COUNTS)
        report["elapsed_seconds"] = round(time.perf_counter() - started, 6)
        arguments.output.parent.mkdir(parents=True, exist_ok=True)
        arguments.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"RESULT {report['status']} {arguments.output.resolve()}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
