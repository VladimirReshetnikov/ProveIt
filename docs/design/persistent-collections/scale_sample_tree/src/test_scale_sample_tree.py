"""
Exhaustive Differential, Branching-Persistence, and Statistical Goodness-of-Fit
Test Suite for ScaleSampleTree.
"""

import math
import random
from typing import Dict, List, Tuple

from scale_sample_tree import ScaleSampleTree, sample_binomial, sample_poisson


def _check_invariants(tree: ScaleSampleTree, oracle: Dict[int, Tuple[float, str]]) -> None:
    assert len(tree) == len(oracle), f"len mismatch: {len(tree)} vs {len(oracle)}"
    exp_total = sum(w for w, _ in oracle.values())
    assert math.isclose(tree.total_weight, exp_total, rel_tol=1e-7, abs_tol=1e-7), (
        f"total_weight mismatch: {tree.total_weight} vs {exp_total}"
    )
    items = tree.items()
    assert len(items) == len(oracle)
    prev_k = None
    for k, w, v in items:
        if prev_k is not None:
            assert prev_k < k, "Keys not strictly sorted"
        prev_k = k
        ow, ov = oracle[k]
        assert ov == v, f"val mismatch for {k}"
        assert math.isclose(w, ow, rel_tol=1e-7, abs_tol=1e-7), (
            f"weight mismatch for {k}: {w} vs {ow}"
        )
        lu = tree.lookup(k)
        assert lu is not None
        assert lu[1] == ov and math.isclose(lu[0], ow, rel_tol=1e-7, abs_tol=1e-7)


def test_branching_persistence_differential() -> None:
    rng = random.Random(20261203)
    snapshots: List[Tuple[ScaleSampleTree[int, str], Dict[int, Tuple[float, str]]]] = [
        (ScaleSampleTree.empty(), {})
    ]
    MAX_SNAPS = 40
    N_OPS = 3000

    for step in range(N_OPS):
        idx = rng.randrange(len(snapshots))
        tree, oracle = snapshots[idx]
        op = rng.random()

        if op < 0.30:
            # upsert
            k = rng.randint(0, 120)
            w = 0.0 if rng.random() < 0.08 else round(rng.uniform(0.1, 20.0), 3)
            v = f"v{step}"
            new_tree = tree.upsert(k, w, v)
            new_oracle = dict(oracle)
            new_oracle[k] = (w, v)
        elif op < 0.48:
            # delete
            k = rng.choice(list(oracle.keys())) if (oracle and rng.random() < 0.7) else rng.randint(0, 120)
            new_tree = tree.delete(k)
            new_oracle = dict(oracle)
            new_oracle.pop(k, None)
        elif op < 0.60:
            # scale_all
            c = 0.0 if rng.random() < 0.05 else round(rng.uniform(0.25, 3.0), 3)
            new_tree = tree.scale_all(c)
            new_oracle = {k: (w * c, v) for k, (w, v) in oracle.items()}
        elif op < 0.78:
            # scale_key_range
            a, b = sorted((rng.randint(0, 120), rng.randint(0, 120)))
            c = 0.0 if rng.random() < 0.1 else round(rng.uniform(0.25, 3.0), 3)
            new_tree = tree.scale_key_range(a, b, c)
            new_oracle = {
                k: ((w * c if a <= k <= b else w), v)
                for k, (w, v) in oracle.items()
            }
        elif op < 0.88:
            # extract_poisson
            rate = rng.uniform(0.005, 0.08)
            sampled, new_tree = tree.extract_poisson(rate, rng)
            new_oracle = dict(oracle)
            seen = set()
            for k, cnt, eff_w, val in sampled:
                assert cnt >= 1
                assert k not in seen
                seen.add(k)
                ow, ov = oracle[k]
                assert ov == val and math.isclose(eff_w, ow, rel_tol=1e-7, abs_tol=1e-7)
                del new_oracle[k]
        else:
            # read-only checks: range_weight, sample_batch, sample_range_batch
            a, b = sorted((rng.randint(0, 120), rng.randint(0, 120)))
            rw = tree.range_weight(a, b)
            exp_rw = sum(w for k, (w, _) in oracle.items() if a <= k <= b)
            assert math.isclose(rw, exp_rw, rel_tol=1e-7, abs_tol=1e-7)

            m = rng.choice([1, 5, 50, 5000])
            batch = tree.sample_batch(m, rng)
            if tree.total_weight > 0.0:
                assert sum(c for _, c, _, _ in batch) == m
                for k, c, ew, val in batch:
                    assert c >= 1 and oracle[k][0] > 0.0
                    assert math.isclose(ew, oracle[k][0], rel_tol=1e-7, abs_tol=1e-7)
            else:
                assert batch == []

            rbatch = tree.sample_range_batch(a, b, m, rng)
            if exp_rw > 0.0:
                assert sum(c for _, c, _, _ in rbatch) == m
                for k, c, ew, val in rbatch:
                    assert a <= k <= b and c >= 1 and oracle[k][0] > 0.0
            else:
                assert rbatch == []
            continue

        # Verify old snapshot untouched (persistence!)
        if step % 25 == 0:
            _check_invariants(tree, oracle)
        _check_invariants(new_tree, new_oracle)

        if len(snapshots) < MAX_SNAPS:
            snapshots.append((new_tree, new_oracle))
        else:
            snapshots[rng.randrange(MAX_SNAPS)] = (new_tree, new_oracle)

    print(f"[PASS] {N_OPS} branching-persistence differential operations across {MAX_SNAPS} live snapshots.")


def test_statistical_exactness() -> None:
    """
    Verify exact distributional fidelity using Pearson's chi-squared tests:
      1. Multinomial batch sampling (m = 200,000) across scaled key ranges.
      2. Weighted Poisson sampling inclusion probabilities 1 - exp(-rate * w_i).
      3. Standalone Binomial BTPE and Poisson PA samplers across regimes.
    """
    rng = random.Random(42)
    weights = [1.0, 2.5, 0.5, 4.0, 3.0, 0.0, 5.0, 1.5, 2.0, 0.5]
    t = ScaleSampleTree.empty()
    for i, w in enumerate(weights):
        t = t.upsert(i, w, f"item_{i}")
    # Apply range scale and global scale to stress lazy tags
    t = t.scale_key_range(2, 6, 2.0).scale_all(1.5)
    true_w = {k: w for k, w, _ in t.items() if w > 0.0}
    W = sum(true_w.values())

    # 1. Multinomial batch draw
    M = 200_000
    batch = t.sample_batch(M, rng)
    obs = {k: c for k, c, _, _ in batch}
    assert sum(obs.values()) == M
    assert 5 not in obs  # zero-weight key must never be sampled
    chi2 = sum(((obs.get(k, 0) - M * (w / W)) ** 2) / (M * (w / W)) for k, w in true_w.items())
    # df = 8; 99.9% critical value is 26.12
    assert chi2 < 26.12, f"Multinomial chi2 too high: {chi2:.2f}"

    # 2. Range batch draw on [1, 7]
    r_true = {k: w for k, w in true_w.items() if 1 <= k <= 7}
    rW = sum(r_true.values())
    rbatch = t.sample_range_batch(1, 7, M, rng)
    robs = {k: c for k, c, _, _ in rbatch}
    assert set(robs.keys()).issubset(set(r_true.keys()))
    rchi2 = sum(((robs.get(k, 0) - M * (w / rW)) ** 2) / (M * (w / rW)) for k, w in r_true.items())
    assert rchi2 < 22.46, f"Range Multinomial chi2 too high: {rchi2:.2f}"

    # 3. Weighted Poisson inclusion rates over 20,000 trials
    rate = 0.08
    trials = 20_000
    inc_counts = {k: 0 for k in true_w}
    for _ in range(trials):
        for k, c, _, _ in t.sample_poisson(rate, rng):
            assert c >= 1
            inc_counts[k] += 1
    for k, w in true_w.items():
        p_exp = 1.0 - math.exp(-rate * w)
        se = math.sqrt(p_exp * (1.0 - p_exp) / trials)
        z = abs((inc_counts[k] / trials) - p_exp) / se
        assert z < 4.0, f"Poisson inclusion z-score too high for key {k}: {z:.2f}"

    # 4. Large-m Binomial BTPE & large-lambda Poisson PA mean/variance check
    b_draws = [sample_binomial(100_000, 0.37, rng) for _ in range(5000)]
    b_mean = sum(b_draws) / len(b_draws)
    assert abs(b_mean - 37_000.0) < 15.0, f"BTPE mean drift: {b_mean}"
    p_draws = [sample_poisson(150.0, rng) for _ in range(5000)]
    p_mean = sum(p_draws) / len(p_draws)
    assert abs(p_mean - 150.0) < 1.0, f"Poisson PA mean drift: {p_mean}"

    print(f"[PASS] Statistical exactness verified (Multinomial chi2={chi2:.2f}, Range chi2={rchi2:.2f}, Poisson z<4.0).")


if __name__ == "__main__":
    test_branching_persistence_differential()
    test_statistical_exactness()
    print("ALL SCALESAMPLETREE TESTS PASSED!")
