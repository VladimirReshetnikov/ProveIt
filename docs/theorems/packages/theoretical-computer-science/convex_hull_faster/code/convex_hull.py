"""
High-Dimensional Convex Hull via Output-Sensitive Extreme-Point Filtering,
Sherman-Morrison Inverse-Basis Updates, and Optimal-Batch Rectangular
Matrix-Multiplication Gift Wrapping.

Implements the algorithms analyzed in:
  - "Improved Asymptotic Complexity for High-Dimensional Convex Hull Algorithms"
  - "Faster Convex Hull Algorithms via Optimal-Batch Rectangular Matrix
     Multiplication and Sub-Logarithmic Integer Arithmetic"

Dependencies: numpy, scipy (for the LP oracle in extreme-point extraction and
Caratheodory membership).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, List, Optional, Set, Tuple

import numpy as np
from scipy.optimize import linprog


@dataclass
class ConvexHullResult:
    """Result of the batched high-dimensional Gift Wrapping convex hull."""

    vertex_indices: np.ndarray  # Global indices into the input points array (shape: (h,))
    facets: np.ndarray          # Global vertex indices of each simplicial facet (shape: (f, d))
    normals: np.ndarray         # Outward normals u_F satisfying v @ u_F <= 1 in shifted coords (shape: (f, d))
    origin_shift: np.ndarray    # Interior point translated to the origin (shape: (d,))
    num_batches: int            # Number of rectangular matrix multiplications executed
    bfs_levels: int             # BFS diameter encountered from the initial facet


@dataclass
class MembershipResult:
    """Result of convex-hull membership & Caratheodory representation."""

    inside: bool
    support_indices: Optional[np.ndarray] = None  # At most d + 1 indices into P
    weights: Optional[np.ndarray] = None          # Convex combination weights summing to 1
    separator_normal: Optional[np.ndarray] = None # c such that c @ q > max_{p in P} c @ p
    separator_offset: Optional[float] = None      # beta = max_{p in P} c @ p


def _lex_argmax(points: np.ndarray, scores: np.ndarray, tol: float = 1e-12) -> int:
    """Return index maximizing `scores`, breaking ties lexicographically by coordinates."""
    max_score = float(np.max(scores))
    candidates = np.flatnonzero(scores >= max_score - tol)
    if len(candidates) == 1:
        return int(candidates[0])
    # Lexicographic tie-break: compare coordinates from column 0 to d-1
    best = int(candidates[0])
    for idx in candidates[1:]:
        idx_int = int(idx)
        for coord in range(points.shape[1]):
            if points[idx_int, coord] > points[best, coord] + tol:
                best = idx_int
                break
            if points[idx_int, coord] < points[best, coord] - tol:
                break
    return best


def _test_in_conv_with_separator(
    hull_pts: np.ndarray, query: np.ndarray, tol: float = 1e-9
) -> Tuple[bool, Optional[np.ndarray], Optional[np.ndarray], Optional[float]]:
    """
    Test whether `query` lies in conv(hull_pts) via a single LP.

    Returns:
      (True, lambdas, None, None) if query in conv(hull_pts),
      (False, None, c, beta)      if query not in conv(hull_pts), where
                                  c @ x <= beta for all x in hull_pts and c @ query > beta.
    """
    m, d = hull_pts.shape
    # Primal feasibility: sum_j lambda_j x_j = query, sum_j lambda_j = 1, lambda_j >= 0.
    # Solve the dual directly to get both membership and an explicit Farkas separator:
    #   maximize  c @ query - beta
    #   subject to  c @ x_j - beta <= 0  for all j = 1..m
    #               -1 <= c_k <= 1       (normalization so optimum is bounded)
    #               -1 <= beta <= 1 (actually bound ||c||_inf <= 1 and c @ query - beta <= 1)
    # Using primal-dual HiGHS on the primal LP directly gives dual marginals or we solve
    # the bounded separation LP:
    #   min  -(c @ query - beta)  s.t.  H c - beta * 1 <= 0,  c @ query - beta <= 1.
    A_ub = np.empty((m + 1, d + 1), dtype=np.float64)
    A_ub[:m, :d] = hull_pts
    A_ub[:m, d] = -1.0
    A_ub[m, :d] = query
    A_ub[m, d] = -1.0

    b_ub = np.zeros(m + 1, dtype=np.float64)
    b_ub[m] = 1.0

    c_obj = np.empty(d + 1, dtype=np.float64)
    c_obj[:d] = -query
    c_obj[d] = 1.0

    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method="highs")
    if not res.success:
        raise RuntimeError(f"LP solver failed: {res.message}")

    margin = -float(res.fun)
    if margin > tol:
        c_vec = res.x[:d]
        beta = float(res.x[d])
        return False, None, c_vec, beta

    # Query lies in conv(hull_pts); extract convex weights via primal LP if needed.
    return True, None, None, None


def extract_extreme_points(points: np.ndarray, tol: float = 1e-9) -> np.ndarray:
    """
    Clarkson's output-sensitive extreme-point enumeration (Theorem 3.1).

    Given n points in R^d with h extreme points, solves at most n - 1 LPs of size
    at most (h, d + 1) plus at most h linear scans of O(n d) work.

    Returns sorted global indices of all extreme points of conv(points).
    """
    pts = np.asarray(points, dtype=np.float64)
    n, d = pts.shape
    if n <= 1:
        return np.arange(n, dtype=np.int64)

    # Start with the lexicographically largest point (guaranteed extreme).
    first = _lex_argmax(pts, np.zeros(n, dtype=np.float64))
    discovered: List[int] = [first]
    discovered_set: Set[int] = {first}
    remaining: List[int] = [i for i in range(n) if i != first]

    while remaining:
        q_idx = remaining[-1]
        if q_idx in discovered_set:
            remaining.pop()
            continue

        hull_pts = pts[discovered]
        inside, _, sep_c, _ = _test_in_conv_with_separator(hull_pts, pts[q_idx], tol=tol)
        if inside:
            remaining.pop()
        else:
            assert sep_c is not None
            # Maximize sep_c @ x over all points P with lexicographic tie-breaking
            scores = pts @ sep_c
            new_ext = _lex_argmax(pts, scores)
            if new_ext in discovered_set:
                # Numerical edge case: q_idx itself was on the boundary within tol
                remaining.pop()
            else:
                discovered.append(new_ext)
                discovered_set.add(new_ext)
                if new_ext == q_idx:
                    remaining.pop()

    return np.array(sorted(discovered), dtype=np.int64)


def caratheodory_membership(
    points: np.ndarray, query: np.ndarray, tol: float = 1e-9
) -> MembershipResult:
    """
    Test whether `query` lies in conv(points) and return either:
      - an explicit separating hyperplane (c, beta), or
      - an explicit Caratheodory convex combination of at most d + 1 points (Theorem 3.2).
    """
    pts = np.asarray(points, dtype=np.float64)
    q = np.asarray(query, dtype=np.float64)
    n, d = pts.shape

    inside, _, sep_c, sep_beta = _test_in_conv_with_separator(pts, q, tol=tol)
    if not inside:
        assert sep_c is not None and sep_beta is not None
        return MembershipResult(
            inside=False,
            separator_normal=sep_c,
            separator_offset=float(np.max(pts @ sep_c)),
        )

    # Solve primal feasibility LP: sum_j lambda_j p_j = q, sum_j lambda_j = 1, lambda_j >= 0
    A_eq = np.vstack([pts.T, np.ones((1, n), dtype=np.float64)])
    b_eq = np.concatenate([q, [1.0]])
    res = linprog(np.zeros(n), A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    if not res.success:
        raise RuntimeError(f"Primal feasibility LP failed: {res.message}")

    lam = np.maximum(res.x, 0.0)
    support = list(np.flatnonzero(lam > tol))

    # Caratheodory support-reduction pivots (Theorem 3.2): reduce |support| to <= d + 1
    while len(support) > d + 1:
        s0 = support[: d + 2]
        # Build (d + 1) x (d + 2) homogeneous matrix; find a nonzero nullspace vector via SVD
        M = np.vstack([pts[s0].T, np.ones((1, d + 2), dtype=np.float64)])
        _, _, vt = np.linalg.svd(M, full_matrices=True)
        v = vt[-1]
        if np.max(v) <= 0:
            v = -v
        pos = v > tol
        theta = float(np.min(lam[s0][pos] / v[pos]))
        lam[s0] -= theta * v
        lam[np.abs(lam) <= tol] = 0.0
        support = list(np.flatnonzero(lam > tol))

    sup_arr = np.array(support, dtype=np.int64)
    weights = lam[sup_arr]
    weights /= np.sum(weights)
    return MembershipResult(inside=True, support_indices=sup_arr, weights=weights)


def _find_interior_origin(V: np.ndarray, tol: float = 1e-10) -> np.ndarray:
    """Find d + 1 affinely independent points in V and return their centroid."""
    h, d = V.shape
    chosen = [0]
    basis: List[np.ndarray] = []
    for i in range(1, h):
        vec = V[i] - V[chosen[0]]
        # Modified Gram-Schmidt against current basis
        proj = vec.copy()
        for b in basis:
            proj -= float(np.dot(proj, b)) * b
        norm = float(np.linalg.norm(proj))
        if norm > tol:
            basis.append(proj / norm)
            chosen.append(i)
            if len(chosen) == d + 1:
                break
    if len(chosen) < d + 1:
        raise ValueError(f"Points are not full-dimensional in R^{d} (affine rank {len(chosen) - 1}).")
    return np.mean(V[chosen], axis=0)


def _find_initial_facet(V: np.ndarray, tol: float = 1e-11) -> Tuple[int, ...]:
    """
    Construct one guaranteed valid simplicial facet of conv(V) (assuming 0 in int(conv(V))
    and general position) via d successive extreme-point / gift-wrapping steps in O(h d^2) time.
    """
    h, d = V.shape
    # Step 1: maximize a generic direction c_0 to obtain a first vertex v_0 on a facet
    rng = np.random.default_rng(12345)
    c = rng.normal(size=d)
    c /= np.linalg.norm(c)
    facet: List[int] = [int(np.argmax(V @ c))]

    # Step k = 1..d-1: rotate hyperplane around affine hull of current k vertices
    # using an orthogonal basis of their span, maximizing the angle ratio.
    # More concretely, maintain an outward supporting normal u such that:
    #   v @ u <= v_0 @ u for all v in V, with equality on `facet`.
    # Pick a unit vector w orthogonal to all (v_i - v_0) and u, and rotate u -> u + t w
    # until a new vertex hits the hyperplane!
    u = c.copy()
    for _ in range(d - 1):
        # Build orthonormal basis Q of span({u} union {V[i] - V[facet[0]] : i in facet[1:]})
        vecs = [u] + [V[idx] - V[facet[0]] for idx in facet[1:]]
        Q, _ = np.linalg.qr(np.column_stack(vecs))
        # Find a unit vector w orthogonal to Q
        w = rng.normal(size=d)
        w -= Q @ (Q.T @ w)
        wnorm = float(np.linalg.norm(w))
        while wnorm < tol:
            w = rng.normal(size=d)
            w -= Q @ (Q.T @ w)
            wnorm = float(np.linalg.norm(w))
        w /= wnorm

        # Rotate u(t) = u + t w (t > 0) until some v not in facet achieves v @ u(t) = v_0 @ u(t)
        # i.e. (v - v_0) @ u + t * ((v - v_0) @ w) = 0  =>  t = -((v - v_0) @ u) / ((v - v_0) @ w).
        diff = V - V[facet[0]]
        du = diff @ u  # <= 0 for all v, == 0 on facet
        dw = diff @ w

        # Choose sign of w so there exists at least one v with dw > 0
        mask_pos = dw > tol
        mask_pos[facet] = False
        if not np.any(mask_pos):
            w = -w
            dw = -dw
            mask_pos = dw > tol
            mask_pos[facet] = False

        ratios = np.full(h, np.inf, dtype=np.float64)
        ratios[mask_pos] = (-du[mask_pos]) / dw[mask_pos]
        next_v = int(np.argmin(ratios))
        t_star = float(ratios[next_v])
        u = u + t_star * w
        u /= np.linalg.norm(u)
        facet.append(next_v)

    return tuple(sorted(facet))


def batched_gift_wrapping(
    points: np.ndarray,
    batch_size: Optional[int] = None,
    extract_vertices: bool = True,
    tol: float = 1e-10,
) -> ConvexHullResult:
    """
    Optimal-Batch Rectangular-MM Gift Wrapping for simplicial d-polytopes.

    1. Optionally filters to extreme points V = ext(P) via Clarkson + LP (Theorem 3.1).
    2. Translates an interior centroid to the origin 0 in int(conv(V)).
    3. Runs BFS over the d-regular facet-adjacency graph, batching up to b open ridges
       per level into a single rectangular matrix multiplication (2b x d) @ (d x h),
       and updating inverse facet bases M_F in O(d^2) time via Sherman-Morrison.

    If `batch_size` is None, sets b = ceil(h^{gamma*}) with gamma* = max(1, delta/(1-delta))
    where delta = log_h(d) (capped at the actual frontier size at each BFS level).
    """
    pts = np.asarray(points, dtype=np.float64)
    n, d = pts.shape
    if n < d + 1:
        raise ValueError(f"Need at least d + 1 = {d + 1} points in R^{d}, got {n}.")

    if extract_vertices:
        ext_indices = extract_extreme_points(pts)
    else:
        ext_indices = np.arange(n, dtype=np.int64)

    V_orig = pts[ext_indices]
    h = len(ext_indices)
    if h < d + 1:
        raise ValueError("Convex hull is not full-dimensional.")

    origin = _find_interior_origin(V_orig)
    V = V_orig - origin
    V_T = np.ascontiguousarray(V.T)  # shape: (d, h) for fast BLAS matmul

    # Optimal batch cap from Theorem 2.2 (capped dynamically by frontier size)
    if batch_size is None:
        if d < h:
            delta = math.log(max(d, 2)) / math.log(max(h, 2))
            gamma_star = max(1.0, delta / max(1e-6, 1.0 - delta))
            # Cap practical memory at 65536 ridges per BLAS call while matching theory
            batch_cap = min(65536, max(h, int(math.ceil(h ** min(gamma_star, 3.0)))))
        else:
            batch_cap = max(h, 64)
    else:
        batch_cap = max(1, int(batch_size))

    # Build initial facet F_0 and its inverse basis M_{F_0} = A_{F_0}^{-1}
    f0 = _find_initial_facet(V)
    A0 = V[list(f0)]
    M0 = np.linalg.inv(A0)
    ones_d = np.ones(d, dtype=np.float64)

    discovered_facets: Dict[Tuple[int, ...], np.ndarray] = {f0: M0}
    facet_normals: Dict[Tuple[int, ...], np.ndarray] = {f0: M0 @ ones_d}
    # Map each ridge (sorted (d-1)-tuple of local vertex indices) -> number of incident facets (1 or 2)
    ridge_count: Dict[Tuple[int, ...], int] = {}
    # Current BFS frontier: list of (facet_tuple, local_pos_r, ridge_tuple)
    frontier: List[Tuple[Tuple[int, ...], int, Tuple[int, ...]]] = []

    for r in range(d):
        ridge = f0[:r] + f0[r + 1 :]
        ridge_count[ridge] = 1
        frontier.append((f0, r, ridge))

    num_batches = 0
    bfs_levels = 0

    while frontier:
        # Filter out ridges that already found their second facet earlier
        open_ridges = [item for item in frontier if ridge_count.get(item[2], 0) == 1]
        if not open_ridges:
            break

        bfs_levels += 1
        next_frontier: List[Tuple[Tuple[int, ...], int, Tuple[int, ...]]] = []

        for start in range(0, len(open_ridges), batch_cap):
            batch = open_ridges[start : start + batch_cap]
            # Re-check in case an earlier batch in the same level closed a ridge
            batch = [item for item in batch if ridge_count.get(item[2], 0) == 1]
            if not batch:
                continue

            b = len(batch)
            # Stack u_F (rows 0..b-1) and m_r (rows b..2b-1) into N of shape (2b, d)
            N = np.empty((2 * b, d), dtype=np.float64)
            for j, (f_tup, r_pos, _) in enumerate(batch):
                N[j] = facet_normals[f_tup]
                N[b + j] = discovered_facets[f_tup][:, r_pos]

            # Single rectangular matrix multiplication: (2b x d) @ (d x h) -> (2b x h)
            dots = N @ V_T
            num_batches += 1

            dots_u = dots[:b]   # shape: (b, h)
            dots_m = dots[b:]   # shape: (b, h)

            for j, (f_tup, r_pos, ridge) in enumerate(batch):
                if ridge_count.get(ridge, 0) >= 2:
                    continue

                dm = dots_m[j]
                du = dots_u[j]

                valid = dm < -tol
                valid[list(f_tup)] = False
                if not np.any(valid):
                    raise RuntimeError("No valid pivot vertex found; input may be degenerate.")

                ratios = np.full(h, np.inf, dtype=np.float64)
                ratios[valid] = (1.0 - du[valid]) / (-dm[valid])
                v_star = int(np.argmin(ratios))

                # Construct new facet F' = ridge U {v_star}
                new_list = list(f_tup)
                new_list[r_pos] = v_star
                # Sort vertices and track permutation so rows of M_{F'} match sorted order
                order = np.argsort(new_list)
                f_new = tuple(new_list[idx] for idx in order)

                ridge_count[ridge] = 2

                if f_new in discovered_facets:
                    continue

                # O(d^2) Sherman-Morrison update (Lemma 4.1(c))
                M_old = discovered_facets[f_tup]
                m_r = M_old[:, r_pos]
                v_vec = V[v_star]
                denom = float(np.dot(v_vec, m_r))
                row_diff = v_vec @ M_old
                row_diff[r_pos] -= 1.0
                M_unsorted = M_old - np.outer(m_r, row_diff) / denom
                # Permute columns of M_unsorted to match sorted row order of A_{F'}
                M_new = M_unsorted[:, order]

                # Periodically guard against floating-point drift if needed
                u_new = M_new @ ones_d
                if float(np.max(np.abs(V[list(f_new)] @ u_new - 1.0))) > 1e-7:
                    M_new = np.linalg.inv(V[list(f_new)])
                    u_new = M_new @ ones_d

                discovered_facets[f_new] = M_new
                facet_normals[f_new] = u_new

                for r_new in range(d):
                    sub_ridge = f_new[:r_new] + f_new[r_new + 1 :]
                    cnt = ridge_count.get(sub_ridge, 0) + 1
                    ridge_count[sub_ridge] = cnt
                    if cnt == 1:
                        next_frontier.append((f_new, r_new, sub_ridge))

        frontier = next_frontier

    # Convert local facet vertex indices back to global indices in input `points`
    facets_local = sorted(discovered_facets.keys())
    facets_global = np.array(
        [[ext_indices[idx] for idx in f] for f in facets_local], dtype=np.int64
    )
    normals_arr = np.array([facet_normals[f] for f in facets_local], dtype=np.float64)

    return ConvexHullResult(
        vertex_indices=ext_indices,
        facets=facets_global,
        normals=normals_arr,
        origin_shift=origin,
        num_batches=num_batches,
        bfs_levels=bfs_levels,
    )
