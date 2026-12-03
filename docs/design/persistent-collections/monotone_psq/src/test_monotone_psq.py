"""Exhaustive branching-persistence differential test suite for MonotonePSQ."""

from __future__ import annotations

import random
from typing import Dict, List, Tuple

from monotone_psq import AffineClampAction, MonotonePrioritySearchQueue


def rand_action(rng: random.Random) -> Tuple[float, float, float, float]:
    kind = rng.choice(["shift", "affine", "clamp", "const", "combo"])
    if kind == "shift":
        return AffineClampAction.shift(float(rng.randint(-15, 15)))
    if kind == "affine":
        return AffineClampAction.affine(rng.choice([0.0, 0.5, 1.0, 2.0]), float(rng.randint(-10, 10)))
    if kind == "clamp":
        a, b = rng.randint(-20, 20), rng.randint(-20, 20)
        lo, hi = (float(a), float(b)) if a <= b else (float(b), float(a))
        return AffineClampAction.clamp(lo, hi)
    if kind == "const":
        return AffineClampAction.const(float(rng.randint(-10, 10)))
    a, b = rng.randint(-20, 20), rng.randint(-20, 20)
    lo, hi = (float(a), float(b)) if a <= b else (float(b), float(a))
    return (rng.choice([0.5, 1.0, 2.0]), float(rng.randint(-5, 5)), lo, hi)


def run_randomized_tests(num_ops: int = 3000, seed: int = 4242) -> None:
    rng = random.Random(seed)
    ops = AffineClampAction()
    # Pool of live persistent versions: (mpsq, ground_truth_dict[key -> (prio, val)])
    versions: List[Tuple[MonotonePrioritySearchQueue, Dict[int, Tuple[float, int]]]] = [
        (MonotonePrioritySearchQueue.empty(ops), {})
    ]

    for step in range(num_ops):
        vi = rng.randrange(len(versions))
        psq, ref = versions[vi]
        assert len(psq) == len(ref)

        op = rng.choice([
            "upsert", "upsert", "delete", "delete_min", "transform_all",
            "transform_range", "lookup", "find_min", "range_min",
            "at_most", "extract_at_most", "extract_range_at_most",
        ])

        new_psq = None
        new_ref = None

        if op == "upsert":
            k = rng.randint(0, 60)
            p = float(rng.randint(-30, 30))
            v = step
            new_psq = psq.upsert(k, p, v)
            new_ref = dict(ref)
            new_ref[k] = (p, v)
        elif op == "delete":
            k = rng.randint(0, 60)
            new_psq = psq.delete(k)
            new_ref = dict(ref)
            new_ref.pop(k, None)
        elif op == "delete_min" and ref:
            (mk, mp, mv), new_psq = psq.delete_min()
            min_p = min(p for p, _ in ref.values())
            assert abs(mp - min_p) < 1e-9
            assert ref[mk] == (mp, mv)
            new_ref = dict(ref)
            del new_ref[mk]
        elif op == "transform_all":
            act = rand_action(rng)
            new_psq = psq.transform_all(act)
            new_ref = {k: (ops.apply(act, p), v) for k, (p, v) in ref.items()}
        elif op == "transform_range":
            k1, k2 = sorted((rng.randint(0, 60), rng.randint(0, 60)))
            act = rand_action(rng)
            new_psq = psq.transform_key_range(k1, k2, act)
            new_ref = {
                k: (ops.apply(act, p) if k1 <= k <= k2 else p, v)
                for k, (p, v) in ref.items()
            }
        elif op == "lookup":
            k = rng.randint(0, 60)
            got = psq.lookup(k)
            exp = ref.get(k)
            if exp is None:
                assert got is None
            else:
                assert got is not None and abs(got[0] - exp[0]) < 1e-9 and got[1] == exp[1]
        elif op == "find_min" and ref:
            mk, mp, mv = psq.find_min()
            min_p = min(p for p, _ in ref.values())
            assert abs(mp - min_p) < 1e-9
            assert abs(ref[mk][0] - mp) < 1e-9 and ref[mk][1] == mv
        elif op == "range_min":
            k1, k2 = sorted((rng.randint(0, 60), rng.randint(0, 60)))
            got = psq.range_min(k1, k2)
            cands = [(k, p, v) for k, (p, v) in ref.items() if k1 <= k <= k2]
            if not cands:
                assert got is None
            else:
                assert got is not None
                min_p = min(p for _, p, _ in cands)
                assert k1 <= got[0] <= k2 and abs(got[1] - min_p) < 1e-9
                assert abs(ref[got[0]][0] - got[1]) < 1e-9 and ref[got[0]][1] == got[2]
        elif op == "at_most":
            pm = float(rng.randint(-25, 25))
            got = psq.at_most(pm)
            exp = sorted((k, p, v) for k, (p, v) in ref.items() if p <= pm)
            assert len(got) == len(exp)
            for (gk, gp, gv), (ek, ep, ev) in zip(got, exp):
                assert gk == ek and abs(gp - ep) < 1e-9 and gv == ev
        elif op == "extract_at_most":
            pm = float(rng.randint(-25, 25))
            ev, new_psq = psq.extract_at_most(pm)
            exp_ev = sorted((k, p, v) for k, (p, v) in ref.items() if p <= pm)
            assert len(ev) == len(exp_ev)
            for (gk, gp, gv), (ek, ep, evv) in zip(ev, exp_ev):
                assert gk == ek and abs(gp - ep) < 1e-9 and gv == evv
            new_ref = {k: pv for k, pv in ref.items() if pv[0] > pm}
        elif op == "extract_range_at_most":
            k1, k2 = sorted((rng.randint(0, 60), rng.randint(0, 60)))
            pm = float(rng.randint(-25, 25))
            ev, new_psq = psq.extract_range_at_most(k1, k2, pm)
            exp_ev = sorted((k, p, v) for k, (p, v) in ref.items() if k1 <= k <= k2 and p <= pm)
            assert len(ev) == len(exp_ev)
            for (gk, gp, gv), (ek, ep, evv) in zip(ev, exp_ev):
                assert gk == ek and abs(gp - ep) < 1e-9 and gv == evv
            new_ref = {k: pv for k, pv in ref.items() if not (k1 <= k <= k2 and pv[0] <= pm)}

        if new_psq is not None and new_ref is not None:
            # Verify immutability of parent snapshot
            assert len(psq) == len(ref)
            assert len(new_psq) == len(new_ref)
            if len(versions) < 40:
                versions.append((new_psq, new_ref))
            else:
                versions[rng.randrange(1, len(versions))] = (new_psq, new_ref)

    # Final exhaustive check of all 40 live persistent snapshots!
    for psq, ref in versions:
        got = psq.at_most(float("inf"))
        exp = sorted((k, p, v) for k, (p, v) in ref.items())
        assert len(got) == len(exp)
        for (gk, gp, gv), (ek, ep, ev) in zip(got, exp):
            assert gk == ek and abs(gp - ep) < 1e-9 and gv == ev

    print(f"PASS [MonotonePSQ]: {num_ops} randomized branching ops across {len(versions)} live snapshots verified.")


if __name__ == "__main__":
    run_randomized_tests()
    print("ALL MONOTONEPSQ TESTS PASSED!")
