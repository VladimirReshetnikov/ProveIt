"""Exhaustive branching-persistence differential test suite for PKGIT."""

from __future__ import annotations

import random
from typing import List, Optional, Tuple

from pkgit import PersistentKleeGapIntervalTree
from pkgit_baselines import PersistentIntervalTreeBaseline


def naive_window_metrics(
    intervals: List[Tuple[int, int, int]],
    a: int,
    b: int,
    min_len: int,
) -> Tuple[int, int, int, Optional[int], Tuple[int, Optional[Tuple[int, int]]]]:
    """Exact ground-truth computation over integer grid [a, b)."""
    # Compute exact coverage count and weight at every unit cell [x, x+1) in [a, b)
    length = b - a
    covs = [0] * length
    weights = [0] * length
    for lo, hi, w in intervals:
        s = max(lo, a)
        e = min(hi, b)
        for x in range(s, e):
            covs[x - a] += 1
            weights[x - a] += w

    klee = sum(1 for c in covs if c > 0)
    peak_w = max(weights) if weights else 0
    min_c = min(covs) if covs else 0

    # Longest free gap (cov == 0)
    best_free = 0
    best_free_start = None
    cur = 0
    for i, c in enumerate(covs):
        if c == 0:
            cur += 1
            if cur > best_free:
                best_free = cur
                best_free_start = a + i - cur + 1
        else:
            cur = 0

    # Earliest min-conflict slot of length >= min_len achieving min_c
    earliest_slot = None
    cur = 0
    for i, c in enumerate(covs):
        if c == min_c:
            cur += 1
            if cur >= min_len:
                st = a + i - min_len + 1
                earliest_slot = (st, st + min_len)
                break
        else:
            cur = 0

    return klee, peak_w, best_free, best_free_start, (min_c, earliest_slot)


def run_randomized_differential_tests(num_ops: int = 2500, seed: int = 777) -> None:
    rng = random.Random(seed)
    # Pool of live persistent versions: (pkgit, baseline_it, list_of_intervals)
    versions: List[Tuple[PersistentKleeGapIntervalTree, PersistentIntervalTreeBaseline, List[Tuple[int, int, int]]]] = [
        (PersistentKleeGapIntervalTree.empty(), PersistentIntervalTreeBaseline.empty(), [])
    ]

    for step in range(num_ops):
        vi = rng.randrange(len(versions))
        tree, base, ref = versions[vi]
        assert len(tree) == len(ref)
        # Verify strict size invariant: segment_count <= max(0, 2*n - 1)
        assert tree.segment_count() <= max(0, 2 * len(ref) - 1), (
            f"step {step}: segment_count {tree.segment_count()} > 2*{len(ref)}-1"
        )

        op = rng.choice(["insert", "insert", "delete", "query"])
        if op == "insert" or (op == "delete" and not ref):
            lo = rng.randint(0, 40)
            hi = rng.randint(lo + 1, 50)
            w = rng.randint(1, 10)
            nt = tree.insert(float(lo), float(hi), float(w))
            nb = base.insert(float(lo), float(hi), float(w))
            nref = ref + [(lo, hi, w)]
            # Verify old version untouched!
            assert len(tree) == len(ref)
            if len(versions) < 35:
                versions.append((nt, nb, nref))
            else:
                versions[rng.randrange(1, len(versions))] = (nt, nb, nref)
        elif op == "delete":
            idx = rng.randrange(len(ref))
            lo, hi, w = ref[idx]
            nt = tree.delete(float(lo), float(hi), float(w))
            nb = base.delete(float(lo), float(hi), float(w))
            nref = ref[:idx] + ref[idx + 1:]
            assert nt.segment_count() <= max(0, 2 * len(nref) - 1)
            if len(versions) < 35:
                versions.append((nt, nb, nref))
            else:
                versions[rng.randrange(1, len(versions))] = (nt, nb, nref)
        else:
            # Verify global O(1) queries
            g_klee, g_peak, _, _, _ = naive_window_metrics(ref, 0, 55, 1)
            assert abs(tree.klee_measure() - g_klee) < 1e-9, f"klee mismatch: {tree.klee_measure()} != {g_klee}"
            assert abs(base.klee_measure() - g_klee) < 1e-9
            pw, pw_x = tree.peak_overlap()
            assert abs(pw - g_peak) < 1e-9, f"peak mismatch: {pw} != {g_peak}"
            if pw_x is not None:
                _, sw = tree.stab(pw_x)
                assert abs(sw - pw) < 1e-9

            # Verify point stabbing
            x = rng.randint(0, 54)
            c_got, w_got = tree.stab(float(x))
            c_exp = sum(1 for lo, hi, _ in ref if lo <= x < hi)
            w_exp = sum(w for lo, hi, w in ref if lo <= x < hi)
            assert c_got == c_exp and abs(w_got - w_exp) < 1e-9
            c_b, w_b = base.stab(float(x))
            assert c_b == c_exp and abs(w_b - w_exp) < 1e-9

            # Verify windowed queries: klee, peak, longest_free_gap, earliest_min_conflict_slot, earliest_free_slot
            a = rng.randint(0, 45)
            b = rng.randint(a + 1, 55)
            d = rng.randint(1, max(1, (b - a) // 2 + 1))
            wk, wp, wfg, wfg_s, (wmc, wes) = naive_window_metrics(ref, a, b, d)

            assert abs(tree.klee_measure_range(float(a), float(b)) - wk) < 1e-9
            p_got, p_wit = tree.peak_overlap_range(float(a), float(b))
            assert abs(p_got - wp) < 1e-9
            assert a <= p_wit < b
            assert abs(tree.stab(p_wit)[1] - p_got) < 1e-9
            assert abs(base.peak_overlap_range(float(a), float(b)) - wp) < 1e-9

            fg_len, fg_start = tree.longest_free_gap_range(float(a), float(b))
            assert abs(fg_len - wfg) < 1e-9
            if wfg > 0:
                assert fg_start is not None and abs(fg_start - wfg_s) < 1e-9

            mc_got, slot_got = tree.earliest_min_conflict_slot(float(a), float(b), float(d))
            assert mc_got == wmc, f"step {step}: min_conflict {mc_got} != {wmc}"
            if wes is None:
                assert slot_got is None, f"step {step}: expected None, got {slot_got}"
            else:
                assert slot_got is not None
                assert abs(slot_got[0] - wes[0]) < 1e-9 and abs(slot_got[1] - wes[1]) < 1e-9

            ef_got = tree.earliest_free_slot(float(a), float(b), float(d))
            ef_base = base.earliest_free_slot(float(a), float(b), float(d))
            if wmc == 0 and wes is not None:
                assert ef_got is not None and abs(ef_got[0] - wes[0]) < 1e-9
                assert ef_base is not None and abs(ef_base[0] - wes[0]) < 1e-9
            else:
                assert ef_got is None and ef_base is None

    # Final delete-all check on a non-empty snapshot to verify clean return to empty!
    for tree, _, ref in versions:
        cur = tree
        for lo, hi, w in ref:
            cur = cur.delete(float(lo), float(hi), float(w))
        assert len(cur) == 0 and cur.segment_count() == 0 and cur.klee_measure() == 0.0

    print(f"PASS [PKGIT]: {num_ops} randomized branching ops across {len(versions)} live snapshots verified (including full drain to empty).")


if __name__ == "__main__":
    run_randomized_differential_tests()
    print("ALL PKGIT TESTS PASSED!")
