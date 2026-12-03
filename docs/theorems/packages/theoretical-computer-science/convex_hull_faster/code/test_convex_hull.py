"""
Verification and benchmark suite for `convex_hull.py`.
Checks exact vertex-set and facet-set equality against `scipy.spatial.ConvexHull`
across dimensions d = 2, 3, 4, 5, 6, verifies Caratheodory membership, and
benchmarks batched rectangular-MM Gift Wrapping vs. unbatched Gift Wrapping.
"""

import time
import numpy as np
from scipy.spatial import ConvexHull

from convex_hull import (
    batched_gift_wrapping,
    caratheodory_membership,
    extract_extreme_points,
)


def _canonical_facets(simplices: np.ndarray) -> set:
    return {tuple(sorted(int(x) for x in row)) for row in simplices}


def test_against_scipy():
    rng = np.random.default_rng(2026)
    configs = [
        # (dim, n_total, n_interior, label)
        (2, 60, 40, "2D random + interior"),
        (3, 50, 30, "3D random + interior"),
        (4, 35, 18, "4D random + interior"),
        (5, 22, 8,  "5D random + interior"),
        (6, 16, 4,  "6D random + interior"),
    ]
    print("=== Exact Verification Against scipy.spatial.ConvexHull ===")
    for d, n_total, n_int, label in configs:
        n_shell = n_total - n_int
        shell = rng.normal(size=(n_shell, d))
        shell /= np.linalg.norm(shell, axis=1, keepdims=True)
        # Add interior points strictly inside conv(shell)
        interior = 0.25 * rng.normal(size=(n_int, d))
        pts = np.vstack([shell, interior])
        rng.shuffle(pts)

        ref = ConvexHull(pts)
        res = batched_gift_wrapping(pts)

        ref_verts = set(int(i) for i in ref.vertices)
        our_verts = set(int(i) for i in res.vertex_indices)
        assert our_verts == ref_verts, f"{label}: vertex mismatch!"

        ref_facets = _canonical_facets(ref.simplices)
        our_facets = _canonical_facets(res.facets)
        assert our_facets == ref_facets, (
            f"{label}: facet mismatch ({len(our_facets)} vs {len(ref_facets)})!"
        )
        print(
            f"[PASS] {label:22s} | n={n_total:2d}, h={len(our_verts):2d}, "
            f"f={len(our_facets):4d}, batches={res.num_batches:2d}, bfs_levels={res.bfs_levels}"
        )


def test_caratheodory():
    print("\n=== Caratheodory Membership & Support-Reduction Test ===")
    rng = np.random.default_rng(7)
    d = 6
    n = 40
    pts = rng.normal(size=(n, d))

    # Interior point: random convex combination of all n points
    w_true = rng.dirichlet(np.ones(n))
    q_in = w_true @ pts
    m_in = caratheodory_membership(pts, q_in)
    assert m_in.inside, "Expected interior point to be inside!"
    assert len(m_in.support_indices) <= d + 1, "Support exceeded Caratheodory bound d + 1!"
    recon = m_in.weights @ pts[m_in.support_indices]
    err = float(np.linalg.norm(recon - q_in))
    assert err < 1e-8, f"Reconstruction error too large: {err}"
    print(f"[PASS] Interior point in R^{d}: support size = {len(m_in.support_indices)} <= {d+1}, err = {err:.2e}")

    # Exterior point
    q_out = np.full(d, 10.0)
    m_out = caratheodory_membership(pts, q_out)
    assert not m_out.inside, "Expected exterior point to be outside!"
    sep_margin = float(m_out.separator_normal @ q_out - np.max(pts @ m_out.separator_normal))
    assert sep_margin > 1e-6, f"Invalid separator margin: {sep_margin}"
    print(f"[PASS] Exterior point in R^{d}: verified Farkas separator margin = {sep_margin:.4f}")


def benchmark_batching():
    print("\n=== Benchmark: Batched Rectangular-MM vs. Unbatched (b=1) Gift Wrapping ===")
    rng = np.random.default_rng(99)
    d = 5
    h = 22
    pts = rng.normal(size=(h, d))
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)

    t0 = time.perf_counter()
    res_unbatched = batched_gift_wrapping(pts, batch_size=1, extract_vertices=False)
    t_unbatched = time.perf_counter() - t0

    t0 = time.perf_counter()
    res_batched = batched_gift_wrapping(pts, batch_size=None, extract_vertices=False)
    t_batched = time.perf_counter() - t0

    assert _canonical_facets(res_unbatched.facets) == _canonical_facets(res_batched.facets)
    print(
        f"d={d}, h={h}, f={len(res_batched.facets)} facets | "
        f"Unbatched (b=1): {t_unbatched*1000:.1f} ms ({res_unbatched.num_batches} matmuls) | "
        f"Batched: {t_batched*1000:.1f} ms ({res_batched.num_batches} matmuls) | "
        f"Speedup: {t_unbatched / max(t_batched, 1e-9):.2f}x"
    )


if __name__ == "__main__":
    test_against_scipy()
    test_caratheodory()
    benchmark_batching()
    print("\nALL TESTS PASSED!")
