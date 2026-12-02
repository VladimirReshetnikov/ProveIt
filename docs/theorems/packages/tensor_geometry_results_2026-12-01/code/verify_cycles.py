#!/usr/bin/env python3
"""Reproduce cycle-capacity checks and the manuscript's geometry figure.

Dependencies: numpy, sympy, matplotlib (scipy is not required).
These numerical checks supplement, and do not replace, the proofs.
The four-vertex diameter example is checked with exact SymPy algebra.

Run from any directory:
    python3 code/verify_cycles.py
Optional output location:
    python3 code/verify_cycles.py --root /absolute/path/to/package
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import sympy as sp


def regular_polygon(n: int) -> np.ndarray:
    """Counterclockwise regular n-gon with unit side length."""
    theta = 2.0 * np.pi * np.arange(n) / n + np.pi / 2
    radius = 1.0 / (2.0 * np.sin(np.pi / n))
    return radius * np.column_stack((np.cos(theta), np.sin(theta)))


def cyclic_separation(i: int, j: int, n: int) -> int:
    return min((i - j) % n, (j - i) % n)


def laplacian(n: int, weighted_edges: list[tuple[int, int, float]]) -> np.ndarray:
    result = np.zeros((n, n), dtype=float)
    for i, j, weight in weighted_edges:
        result[i, i] += weight
        result[j, j] += weight
        result[i, j] -= weight
        result[j, i] -= weight
    return result


def capacity_closed_form(n: int, weights: np.ndarray) -> float:
    answer = 0.0
    for k, weight in enumerate(weights, start=1):
        multiplicity = n // 2 if 2 * k == n else n
        answer += multiplicity * weight * np.sin(k * np.pi / n) / np.sin(np.pi / n)
    return float(answer)


def verify_circulant_instance(n: int, weights: np.ndarray) -> dict:
    """Check an explicit regular-polygon primal and Fourier-Laplacian dual.

    For every demand edge at cyclic separation k with weight a_k:
        chord s_k = sin(k*pi/n)/sin(pi/n),
        mu_ij = a_k/(2*s_k), lambda_i = C/(2*n).
    The dual slack is lambda*L_cycle - L_demand(mu), which is PSD.
    Its dual objective equals C, giving an analytic optimality certificate.
    Zero weights are omitted from the dual's scalar terms.
    """
    points = regular_polygon(n)
    differences = points[:, None, :] - points[None, :, :]
    distances = np.linalg.norm(differences, axis=-1)
    capacity = capacity_closed_form(n, weights)

    primal = 0.0
    target_edges = []
    reciprocal_sum = 0.0
    for i in range(n):
        for j in range(i + 1, n):
            k = cyclic_separation(i, j, n)
            weight = float(weights[k - 1])
            if weight == 0.0:
                continue
            chord = float(np.sin(k * np.pi / n) / np.sin(np.pi / n))
            primal += weight * distances[i, j]
            mu = weight / (2.0 * chord)
            target_edges.append((i, j, mu))
            reciprocal_sum += weight**2 / (4.0 * mu)

    cycle_multiplier = capacity / (2.0 * n)
    cycle_edges = [(i, (i + 1) % n, cycle_multiplier) for i in range(n)]
    slack = laplacian(n, cycle_edges) - laplacian(n, target_edges)
    eigenvalues = np.linalg.eigvalsh(slack)
    dual = n * cycle_multiplier + reciprocal_sum
    edge_error = max(abs(distances[i, (i + 1) % n] - 1.0) for i in range(n))
    scale = max(1.0, capacity, np.linalg.norm(slack, ord=2))
    primal_error = abs(primal - capacity)
    dual_error = abs(dual - capacity)
    assert edge_error < 1e-12, (n, edge_error)
    assert primal_error < 1e-11 * scale, (n, primal_error)
    assert dual_error < 1e-11 * scale, (n, dual_error)
    assert float(eigenvalues[0]) > -1e-11 * scale, (n, eigenvalues[0])

    # Translation and the two first Fourier modes belong to the dual kernel.
    theta = 2.0 * np.pi * np.arange(n) / n
    kernel = np.column_stack((np.ones(n), np.cos(theta), np.sin(theta)))
    kernel_residual = float(np.max(np.abs(slack @ kernel)))
    assert kernel_residual < 1e-11 * scale, (n, kernel_residual)

    return {
        "n": n,
        "weights_by_cyclic_separation": weights.tolist(),
        "capacity": capacity,
        "primal_value": float(primal),
        "dual_value": float(dual),
        "cycle_dual_multiplier": float(cycle_multiplier),
        "minimum_dual_slack_eigenvalue": float(eigenvalues[0]),
        "maximum_side_length_error": float(edge_error),
        "primal_absolute_error": float(primal_error),
        "dual_absolute_error": float(dual_error),
        "dual_kernel_residual": kernel_residual,
    }


def exact_square_certificate() -> dict:
    """Exact certificate for two diagonals of a unit square: C = 2 sqrt(2)."""
    sqrt2 = sp.sqrt(2)
    points = [
        sp.Matrix([0, 0]),
        sp.Matrix([1, 0]),
        sp.Matrix([1, 1]),
        sp.Matrix([0, 1]),
    ]
    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    demands = [(0, 2), (1, 3)]
    assert all(sp.simplify((points[i] - points[j]).dot(points[i] - points[j])) == 1
               for i, j in cycle)
    primal = sum(sp.sqrt((points[i] - points[j]).dot(points[i] - points[j]))
                 for i, j in demands)
    lam = sqrt2 / 4
    mu = sqrt2 / 4
    slack = sp.zeros(4)
    for i, j in cycle:
        v = sp.zeros(4, 1)
        v[i], v[j] = 1, -1
        slack += lam * v * v.T
    for i, j in demands:
        v = sp.zeros(4, 1)
        v[i], v[j] = 1, -1
        slack -= mu * v * v.T
    v = sp.Matrix([1, -1, 1, -1])
    factorization = lam * v * v.T
    assert sp.simplify(slack - factorization) == sp.zeros(4)
    dual = 4 * lam + 2 / (4 * mu)
    assert sp.simplify(primal - 2 * sqrt2) == 0
    assert sp.simplify(dual - primal) == 0
    return {
        "arithmetic": "exact SymPy algebra",
        "n": 4,
        "source_cycle_side_caps": [1, 1, 1, 1],
        "demand_edges": [[0, 2], [1, 3]],
        "primal_coordinates": [[0, 0], [1, 0], [1, 1], [0, 1]],
        "capacity": str(primal),
        "leading_asymptotic_restriction_rate": str(sp.simplify(1 / primal)),
        "cycle_dual_multiplier": str(lam),
        "demand_dual_multiplier": str(mu),
        "dual_slack_factorization": "(sqrt(2)/4) * v * v.T",
        "v": [1, -1, 1, -1],
        "dual_objective": str(sp.simplify(dual)),
        "nonzero_dual_slack_eigenvalue": str(sqrt2),
        "exact_checks_passed": True,
    }


def plot_geometry(root: Path) -> None:
    n = 7
    points = regular_polygon(n)
    navy, teal, gray = "#15324f", "#007f83", "#658199"
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.titlesize": 12,
        "axes.labelsize": 10,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })
    fig, axes = plt.subplots(1, 3, figsize=(12.5, 4.3),
                             gridspec_kw={"width_ratios": [1, 1, 1.24]})

    def draw_nodes(ax: plt.Axes) -> None:
        ax.scatter(points[:, 0], points[:, 1], s=75, facecolor="white",
                   edgecolor=navy, linewidth=1.5, zorder=5)
        for i, (x, y) in enumerate(points):
            ax.annotate(str(i), (x, y), ha="center", va="center",
                        color=navy, fontsize=8, zorder=6)
        ax.set_aspect("equal")
        ax.set_axis_off()
        ax.margins(0.12)

    for i in range(n):
        j = (i + 1) % n
        axes[0].plot(points[[i, j], 0], points[[i, j], 1],
                     color=teal, linewidth=2.6)
    draw_nodes(axes[0])
    axes[0].set_title("Source: alternative edges", color=navy, pad=14)
    axes[0].text(0.5, -0.05, r"$U_{7,q}=\bigoplus_i E_{i,i+1}(q)$",
                 transform=axes[0].transAxes, ha="center", color=navy, fontsize=12)
    axes[0].text(0.5, -0.15, "Seven alternatives in a direct sum",
                 transform=axes[0].transAxes, ha="center", color=gray, fontsize=9)

    for i in range(n):
        for j in range(i + 1, n):
            axes[1].plot(points[[i, j], 0], points[[i, j], 1],
                         color=teal, alpha=0.65, linewidth=1.25)
    draw_nodes(axes[1])
    axes[1].set_title("Target: every pair together", color=navy, pad=14)
    axes[1].text(0.5, -0.05, r"$T_{7,q}=\bigotimes_{i<j} E_{ij}(q)$",
                 transform=axes[1].transAxes, ha="center", color=navy, fontsize=12)
    axes[1].text(0.5, -0.15, "Twenty-one independent wires",
                 transform=axes[1].transAxes, ha="center", color=gray, fontsize=9)

    ns = np.arange(3, 61)
    actual = 4 * np.sin(np.pi / (2 * ns))**2 / ns
    cut = 1 / np.floor(ns**2 / 4)
    ax = axes[2]
    ax.loglog(ns, cut, color=gray, linewidth=2.2,
              label="Best flattening bound")
    ax.loglog(ns, actual, color=teal, linewidth=2.4,
              label="Exact limiting rate")
    ax.scatter([7], [4 * np.sin(np.pi / 14)**2 / 7],
               color=teal, s=28, zorder=5)
    ax.set_title("A growing gap from cut ranks", color=navy, pad=14)
    ax.set_xlabel("Number of sites $n$")
    ax.set_ylabel("Output copies per input copy")
    ax.set_xticks([3, 5, 10, 20, 40, 60])
    ax.set_xticklabels(["3", "5", "10", "20", "40", "60"])
    ax.grid(which="both", color="#e8edf0", linewidth=0.7)
    ax.spines[["top", "right"]].set_visible(False)
    ax.legend(frameon=False, fontsize=9, loc="lower left")
    ax.text(0.5, -0.22, r"Limits as $q\to\infty$; gap $\sim 4n/\pi^2$",
            transform=ax.transAxes, ha="center", color=gray, fontsize=9)

    fig.suptitle("The limiting all-pairs conversion rate is "
                 r"$4\sin^2(\pi/(2n))/n$",
                 color=navy, fontsize=13, y=0.99)
    fig.subplots_adjust(left=0.035, right=0.985, bottom=0.24, top=0.84, wspace=0.30)
    out = root / "figures"
    out.mkdir(parents=True, exist_ok=True)
    fig.savefig(out / "cycle_geometry.pdf", bbox_inches="tight")
    fig.savefig(out / "cycle_geometry.png", dpi=210, bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    root = args.root.resolve()
    (root / "verification").mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(20261201)
    instances = []
    fourier_checks = 0
    maximum_multiplier_excess = 0.0
    all_pair_table = []

    for n in range(3, 41):
        for k in range(1, n // 2 + 1):
            j = np.arange(1, n)
            multiplier = np.abs(np.sin(k * j * np.pi / n) / np.sin(j * np.pi / n))
            bound = np.sin(k * np.pi / n) / np.sin(np.pi / n)
            excess = float(np.max(multiplier - bound))
            maximum_multiplier_excess = max(maximum_multiplier_excess, excess)
            assert excess < 1e-11 * max(1.0, bound), (n, k, excess)
            fourier_checks += len(j)

        all_ones = np.ones(n // 2)
        instances.append(verify_circulant_instance(n, all_ones))
        formula = n / (4 * np.sin(np.pi / (2 * n))**2)
        assert abs(instances[-1]["capacity"] - formula) < 1e-11 * formula
        actual_rate = 1.0 / formula
        flattening_limit = 1.0 / (n * n // 4)
        all_pair_table.append({
            "n": n,
            "capacity": float(formula),
            "leading_rate": float(actual_rate),
            "best_flattening_limit": float(flattening_limit),
            "flattening_to_exact_ratio": float(flattening_limit / actual_rate),
        })

        for _ in range(5):
            weights = rng.uniform(0.0, 3.0, n // 2)
            weights[rng.uniform(size=n // 2) < 0.3] = 0.0
            if not weights.any():
                weights[0] = 1.0
            instances.append(verify_circulant_instance(n, weights))

    report = {
        "status": "PASS",
        "scope": (
            "Numerical verification of explicit primal-dual certificates and "
            "Fourier multipliers; exact algebra for the square example. "
            "These checks supplement the proofs and are not formal verification."
        ),
        "random_seed": 20261201,
        "tested_n": {"min": 3, "max": 40},
        "circulant_instances_tested": len(instances),
        "fourier_multiplier_comparisons": fourier_checks,
        "maximum_multiplier_excess_from_roundoff": maximum_multiplier_excess,
        "exact_square_certificate": exact_square_certificate(),
        "all_pairs_values": all_pair_table,
        "circulant_instances": instances,
    }
    report_path = root / "verification" / "cycles.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    plot_geometry(root)
    print(json.dumps({
        "status": report["status"],
        "circulant_instances_tested": len(instances),
        "fourier_multiplier_comparisons": fourier_checks,
        "exact_square_certificate": "PASS",
        "report": str(report_path),
        "figure_pdf": str(root / "figures" / "cycle_geometry.pdf"),
        "figure_png": str(root / "figures" / "cycle_geometry.png"),
    }, indent=2))


if __name__ == "__main__":
    main()

