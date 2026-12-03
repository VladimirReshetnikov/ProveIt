"""Exhaustive branching-persistence differential test suite for BranchJaccardIndex."""

from __future__ import annotations

import random
from typing import List

from branch_jaccard import BranchJaccardIndex


def run_randomized_tests(
    n: int = 80,
    num_updates: int = 120,
    num_queries: int = 800,
    block_size: int = 12,
    checkpoint_period: int = 10,
    seed: int = 2026,
) -> None:
    rng = random.Random(seed)
    init = [rng.randint(0, 35) for _ in range(n)]
    idx = BranchJaccardIndex(init, block_size=block_size, checkpoint_period=checkpoint_period)
    refs: List[List[int]] = [list(init)]

    # Build a branching version tree with BOTH deep chains (triggering multiple
    # checkpoints) and wide forks from arbitrary historical versions!
    for step in range(num_updates):
        if rng.random() < 0.72:
            parent = len(refs) - 1  # extend current branch
        else:
            parent = rng.randrange(len(refs))  # fork arbitrary historical version
        pos = rng.randrange(n)
        val = rng.randint(0, 45)
        vid = idx.update(parent, pos, val)
        assert vid == len(refs)
        child = list(refs[parent])
        child[pos] = val
        refs.append(child)

    assert idx.num_checkpoints >= 4, f"Expected >= 4 checkpoints, got {idx.num_checkpoints}"

    # Verify point reads across all versions
    for vid, arr in enumerate(refs):
        for _ in range(5):
            p = rng.randrange(n)
            assert idx.get(vid, p) == arr[p]

    # Exhaustive cross-version range set-algebra queries
    for q in range(num_queries):
        v1 = rng.randrange(len(refs))
        v2 = rng.randrange(len(refs))
        l1 = rng.randint(0, n)
        r1 = rng.randint(l1, n)
        l2 = rng.randint(0, n)
        r2 = rng.randint(l2, n)

        s1 = set(refs[v1][l1:r1])
        s2 = set(refs[v2][l2:r2])

        assert idx.range_distinct(v1, l1, r1) == len(s1), f"q={q}: distinct1 mismatch"
        assert idx.range_distinct(v2, l2, r2) == len(s2), f"q={q}: distinct2 mismatch"
        assert idx.range_intersect(v1, l1, r1, v2, l2, r2) == len(s1 & s2), f"q={q}: intersect mismatch"
        assert idx.range_union(v1, l1, r1, v2, l2, r2) == len(s1 | s2), f"q={q}: union mismatch"
        assert idx.range_sym_diff(v1, l1, r1, v2, l2, r2) == len(s1 ^ s2), f"q={q}: sym_diff mismatch"
        exp_j = 1.0 if (not s1 and not s2) else len(s1 & s2) / len(s1 | s2)
        assert abs(idx.range_jaccard(v1, l1, r1, v2, l2, r2) - exp_j) < 1e-12
        assert idx.range_subset(v1, l1, r1, v2, l2, r2) == (s1 <= s2)

    print(
        f"PASS [BranchJaccard n={n}, B={block_size}, T={checkpoint_period}]: "
        f"{num_updates} branching updates ({idx.num_checkpoints} checkpoints) & "
        f"{num_queries} cross-version set-algebra queries verified."
    )


def main() -> None:
    run_randomized_tests(n=80, num_updates=120, num_queries=800, block_size=12, checkpoint_period=10, seed=101)
    run_randomized_tests(n=53, num_updates=80, num_queries=500, block_size=9, checkpoint_period=7, seed=202)
    rng = random.Random(303)
    init = [rng.randint(0, 200) for _ in range(300)]
    bj = BranchJaccardIndex(init)
    v1 = bj.update(0, 15, 999)
    v2 = bj.update(0, 150, 888)
    arr1 = list(init); arr1[15] = 999
    arr2 = list(init); arr2[150] = 888
    assert bj.range_intersect(v1, 10, 250, v2, 20, 280) == len(set(arr1[10:250]) & set(arr2[20:280]))
    assert bj.range_union(v1, 10, 250, v2, 20, 280) == len(set(arr1[10:250]) | set(arr2[20:280]))
    print("ALL BRANCHJACCARD TESTS PASSED!")


if __name__ == "__main__":
    main()
