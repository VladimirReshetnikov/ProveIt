"""Run a small, checked SeamDeque demonstration; no third-party dependencies."""

from __future__ import annotations

import json

import finger_tree as ft
from seam_deque import SeamDeque


def show(label: str, q: SeamDeque) -> None:
    print(f"{label}: elements={len(q)}, pieces={q.pieces}, kappa={q.kappa}, "
          f"signed_lengths={q.describe_pieces()}")


def main() -> None:
    q = SeamDeque.empty()
    for value in range(20):
        q = q.push_right(value)
    assert q.pieces == 1 and q.kappa == 0
    show("Original historical snapshot", q)

    # Branch from a retained view, then grow at both logical ends.
    branch = q.slice(3, 17).reverse().push_left(-1).push_right(99)
    expected_branch = [-1] + list(range(3, 17))[::-1] + [99]
    assert list(branch) == expected_branch
    assert branch.pieces <= 2 and branch.kappa == 0
    assert list(q) == list(range(20))
    show("Reversed historical branch", branch)
    print("  values:", list(branch))

    # Count only the catenation itself, not source construction or inspection.
    arena = q._default_arena
    arena.stats.reset_work()
    ft.reset_stats()
    joined = q.concat(branch)
    join_stats = ft.stats_snapshot()
    ft.enable_counters(False)
    assert arena.stats.ancestor_queries == 0
    assert list(joined) == list(range(20)) + expected_branch
    show("Catenated result", joined)
    print("  catenation ancestry queries:", arena.stats.ancestor_queries)
    print("  catenation outer counters:", json.dumps(join_stats, sort_keys=True))

    # Cutting through an interval and restoring the same adjacency heals it.
    left, right = joined.split_at(7)
    restored = left.concat(right)
    assert list(restored) == list(joined)
    assert restored.describe_pieces() == joined.describe_pieces()
    assert left.kappa + right.kappa <= joined.kappa
    show("Left split", left)
    show("Right split", right)
    show("Rejoined normal form", restored)

    mirrored = joined.reverse()
    assert list(mirrored) == list(joined)[::-1]
    assert mirrored.kappa == joined.kappa
    show("Whole reversal", mirrored)

    # A bulk source path is directly indexed; dynamic additions use Myers links.
    source = SeamDeque.from_values(range(10000), indexed=True)
    view = source.slice(100, 9000).reverse()
    source._default_arena.stats.reset_work()
    value = view[123]
    assert value == 8999 - 123
    assert source._default_arena.stats.ancestor_steps == 0
    show("Indexed imported-path view", view)
    print(f"  view[123]={value}; ancestor queries="
          f"{source._default_arena.stats.ancestor_queries}, "
          f"direct indexed hits={source._default_arena.stats.indexed_hits}, "
          f"Myers link steps={source._default_arena.stats.ancestor_steps}")

    # Logical occurrences, rather than distinct payload vertices, control b.
    before = arena.stats.published
    shared = q
    for _ in range(4):
        shared = shared.concat(shared)
    assert len(shared) == 20 * 16 and shared.pieces == 16
    assert arena.stats.published == before
    show("Four shared self-catenations", shared)
    print("  new payload vertices allocated:", arena.stats.published - before)
    print("All demonstration checks passed; every retained input remains usable.")


if __name__ == "__main__":
    main()
