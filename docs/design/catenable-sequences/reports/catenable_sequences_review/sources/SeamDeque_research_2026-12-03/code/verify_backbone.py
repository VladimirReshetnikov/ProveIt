"""Independent differential and persistent-replay tests for finger_tree.py."""
from __future__ import annotations

from dataclasses import dataclass
import random

import finger_tree as ft


@dataclass(frozen=True)
class Segment:
    data: tuple[int, ...]

    @property
    def weight(self):
        return len(self.data)

    def reversed(self):
        # Test leaves are tiny; the actual interval protocol uses an O(1) view.
        return Segment(tuple(reversed(self.data)))


def mirror(xs):
    return [x.reversed() for x in reversed(xs)]


def check(t, xs):
    # Constant-time endpoint inspection relies on an evaluated public root.
    assert t._cell.value is not None
    assert list(ft.iter_items(t)) == xs
    assert ft.count_atoms(t) == len(xs)
    assert ft.total_weight(t) == sum(x.weight for x in xs)
    if xs:
        assert ft.front(t) == xs[0]
        assert ft.back(t) == xs[-1]


def split_check(t, xs, k):
    before, pivot, offset, after = ft.split_weight(t, k)
    assert ft.locate_weight(t, k) == (pivot, offset)
    left, right = list(ft.iter_items(before)), list(ft.iter_items(after))
    assert left + [pivot] + right == xs
    assert sum(x.weight for x in left) + offset == k
    assert 0 <= offset < pivot.weight
    assert ft.total_weight(before) + pivot.weight + ft.total_weight(after) == ft.total_weight(t)
    assert ft.count_atoms(before) + 1 + ft.count_atoms(after) == ft.count_atoms(t)


def exhaustive_small():
    checks = 0
    for n in range(33):
        xs = [Segment(tuple(range(i * 8, i * 8 + i % 5 + 1))) for i in range(n)]
        t = ft.from_items(xs)
        for tree, expected in [(t, xs), (ft.reverse(t), mirror(xs))]:
            check(tree, expected)
            for k in range(ft.total_weight(tree)):
                split_check(tree, expected, k)
                checks += 1
            if expected:
                first, tail = ft.view_left(tree)
                init, last = ft.view_right(tree)
                assert first == expected[0] and last == expected[-1]
                check(tail, expected[1:])
                check(init, expected[:-1])
        for m in range(n + 1):
            a = ft.from_items(xs[:m])
            b = ft.from_items(xs[m:])
            check(ft.concat(a, b), xs)
            check(ft.concat(ft.reverse(b), ft.reverse(a)), mirror(xs))
            checks += 2
    return checks


def randomized(seed=20261203, steps=6000):
    rng = random.Random(seed)
    versions = [(ft.empty(), [])]
    splits = 0
    for step in range(steps):
        t, xs = rng.choice(versions)
        op = rng.randrange(8)
        x = Segment(tuple(rng.randrange(1000) for _ in range(rng.randrange(1, 9))))
        if op == 0:
            u, ys = ft.prepend(t, x), [x] + xs
        elif op == 1:
            u, ys = ft.append(t, x), xs + [x]
        elif op == 2:
            u, ys = ft.reverse(t), mirror(xs)
        elif op == 3:
            v, zs = rng.choice(versions)
            if len(xs) + len(zs) > 500:
                v, zs = ft.empty(), []
            u, ys = ft.concat(t, v), xs + zs
        elif op == 4 and xs:
            first, u = ft.view_left(t)
            assert first == xs[0]
            ys = xs[1:]
        elif op == 5 and xs:
            u, last = ft.view_right(t)
            assert last == xs[-1]
            ys = xs[:-1]
        elif op == 6 and xs:
            k = rng.randrange(ft.total_weight(t))
            split_check(t, xs, k)
            l, pivot, off, r = ft.split_weight(t, k)
            if rng.randrange(2):
                u = ft.concat(ft.append(l, pivot), r)
                ys = xs[:]
            else:
                u = ft.concat(r, ft.append(l, pivot))
                p = ft.count_atoms(l) + 1
                ys = xs[p:] + xs[:p]
            splits += 1
        else:
            u, ys = t, xs[:]
        check(u, ys)
        if xs:
            k = rng.randrange(ft.total_weight(t))
            split_check(t, xs, k)
            splits += 1
        # Check the parent after the operation to detect accidental mutation.
        check(t, xs)
        versions.append((u, ys))
    for t, xs in rng.sample(versions, min(1000, len(versions))):
        check(t, xs)
    return {"operations": steps, "splits": splits, "versions": len(versions)}


def persistence_counts():
    ft.enable_counters()
    rows = []
    for n in (64, 256, 1024, 4096, 16384):
        ft.reset_counters()
        t = ft.empty()
        atom = Segment((7,))
        for _ in range(n):
            t = ft.append(t, atom)
        build = ft.counters()
        assert build["created_cells"] < 6 * n
        # A complete sweep forces all deferred paths, and must stay linear.
        ft.reset_counters()
        q = t
        for _ in range(n):
            item, q = ft.view_left(q)
            assert item == atom
        assert not q
        pop = ft.counters()
        assert pop["created_cells"] < 10 * n
        # Repeated branches from the same original and reversed handles.
        for ref in (t, ft.reverse(t)):
            ft.view_left(ref)
            ft.view_right(ref)
            ft.reset_counters()
            for _ in range(1000):
                ft.view_left(ref)
                ft.view_right(ref)
            replay = ft.counters()
            assert replay["forced_thunks"] == 0
            assert replay["created_cells"] == 0
            assert replay["tree_visits"] == 2000
        # Branching updates from a fixed state also reuse forced shared work.
        for add in (ft.append, ft.prepend):
            add(t, atom)
            ft.reset_counters()
            for _ in range(1000):
                add(t, atom)
            branch = ft.counters()
            assert branch["forced_thunks"] == 0
            assert branch["created_cells"] <= 2000
            assert branch["tree_visits"] <= 3000
        rows.append({"n": n, "build_cells": build["created_cells"],
                     "build_forces": build["forced_thunks"],
                     "sweep_cells": pop["created_cells"],
                     "sweep_forces": pop["forced_thunks"],
                     "replay_forces": replay["forced_thunks"]})
    ft.enable_counters(False)
    return rows


def compressed_sharing():
    # A large logical sequence with O(log n) shared source descriptions.
    a, b = Segment((1, 2)), Segment((3, 4, 5))
    t = ft.from_items([a, b])
    for _ in range(90):
        t = ft.concat(t, t)
    assert t.atoms == 2 ** 91 and t.weight == 5 * 2 ** 90
    for ref, pattern in [(t, [a, b]), (ft.reverse(t), mirror([a, b]))]:
        q = ref
        for i in range(100):
            leaf, q = ft.view_left(q)
            assert leaf == pattern[i % 2]
        for k in (0, 1, 2, 3, 4, 5, 12345, ref.weight // 2, ref.weight - 1):
            l, pivot, off, r = ft.split_weight(ref, k)
            assert ft.locate_weight(ref, k) == (pivot, off)
            assert l.weight + off == k
            assert l.weight + pivot.weight + r.weight == ref.weight
            expected = pattern[0] if k % 5 < pattern[0].weight else pattern[1]
            assert pivot == expected
    return {"logical_atoms": t.atoms, "logical_weight": t.weight}


def read_only_lookup():
    xs = [Segment(tuple(range(i, i + i % 7 + 1))) for i in range(4096)]
    t = ft.from_items(xs)
    # Materialize existing lazy cells once. The measurement below isolates
    # lookup itself, rather than charging it earlier deferred endpoint work.
    assert list(ft.iter_items(t)) == xs
    variants = [t, ft.reverse(t)]
    rng = random.Random(84193)
    expected = []
    for q in variants:
        row = []
        for _ in range(1000):
            k = rng.randrange(q.weight)
            _, leaf, offset, _ = ft.split_weight(q, k)
            row.append((k, leaf, offset))
        expected.append(row)
    ft.reset_stats()
    for q, row in zip(variants, expected):
        for k, leaf, offset in row:
            assert ft.locate_weight(q, k) == (leaf, offset)
    result = ft.stats_snapshot()
    assert result["created_cells"] == 0
    assert result["created_nodes"] == 0
    assert result["created_refs"] == 0
    assert result["forced_thunks"] == 0
    ft.enable_counters(False)
    return {"queries": 2000, **result}


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = {"exhaustive_checks": exhaustive_small(),
              "randomized": randomized(),
              "counts": persistence_counts(),
              "compressed": compressed_sharing(),
              "read_only_lookup": read_only_lookup()}
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))

