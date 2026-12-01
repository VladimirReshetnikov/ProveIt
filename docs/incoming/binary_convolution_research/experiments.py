#!/usr/bin/env python3
"""Reproduce the numerical illustration and consistency checks in this note.

This program does not prove the existence theorem, the analytic spectral bounds,
or any assertion for infinitely many sizes.  It checks finite instances of the
proved identities and inequalities, using double-precision linear algebra.

Dependencies: Python 3, NumPy, SciPy, Matplotlib.
Run: python3 experiments.py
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
from scipy.integrate import quad


SIGNS = np.array([1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1], dtype=int)
N = len(SIGNS)
A = 9 / 13
B = 25 / 13
MERIT_FACTOR = 169 / 12
KANTOROVICH_BOUND = 91 / 75
MERIT_VARIANCE_BOUND = 43 / 39
DECAY_RATIO = 1 / 4
DECAY_CONSTANT = 208 / 45
BANDWIDTH = N - 1
TOL = 1e-11
CHECKS = 0


def check(condition: bool, message: str) -> None:
    global CHECKS
    CHECKS += 1
    if not bool(condition):
        raise AssertionError(message)


def spectrum(theta: np.ndarray | float) -> np.ndarray:
    z = np.exp(1j * np.asarray(theta))
    p = np.polynomial.polynomial.polyval(z, SIGNS)
    return np.abs(p) ** 2 / N


CORRELATIONS = np.array(
    [np.dot(SIGNS[: N - lag], SIGNS[lag:]) for lag in range(N)], dtype=int
)


def gram_on_support(support: list[int] | np.ndarray) -> np.ndarray:
    support = np.asarray(support, dtype=int)
    differences = np.abs(support[:, None] - support[None, :])
    g = np.zeros(differences.shape, dtype=float)
    mask = differences < N
    g[mask] = CORRELATIONS[differences[mask]] / N
    return g


def full_linear_matrix(length: int) -> np.ndarray:
    matrix = np.zeros((length + N - 1, length))
    for j in range(length):
        matrix[j : j + N, j] = SIGNS / math.sqrt(N)
    return matrix


def twisted_cycle_matrix(size: int, phase: float) -> np.ndarray:
    shift = np.zeros((size, size), dtype=complex)
    shift[np.arange(1, size), np.arange(size - 1)] = 1
    shift[0, -1] = np.exp(1j * phase)
    power = np.eye(size, dtype=complex)
    result = np.zeros_like(shift)
    for sign in SIGNS:
        result += sign * power
        power = shift @ power
    return result / math.sqrt(N)


def logdet_hermitian(matrix: np.ndarray) -> float:
    sign, value = np.linalg.slogdet(matrix)
    check(abs(sign - 1) < TOL, "A tested Gram or Schur matrix is not positive definite.")
    return float(value)


def check_gram(g: np.ndarray, name: str) -> dict:
    eigenvalues = np.linalg.eigvalsh(g)
    diagonal_error = float(np.max(np.abs(np.diag(g) - 1)))
    check(diagonal_error < TOL, f"{name}: columns are not unit normalized.")
    check(float(eigenvalues[0]) >= A - TOL, f"{name}: lower spectral bound.")
    check(float(eigenvalues[-1]) <= B + TOL, f"{name}: upper spectral bound.")
    logdet = logdet_hermitian(g)
    chord_loss = -((B - 1) * math.log(A) + (1 - A) * math.log(B)) / (B - A)
    check(logdet <= TOL, f"{name}: determinant upper bound.")
    check(logdet >= -len(g) * chord_loss - TOL, f"{name}: determinant chord bound.")
    return {
        "minimum_eigenvalue": float(eigenvalues[0]),
        "maximum_eigenvalue": float(eigenvalues[-1]),
        "maximum_diagonal_error": diagonal_error,
        "log_determinant": logdet,
    }


def schur_trials(g: np.ndarray, full_variance: float, rng: np.random.Generator,
                 name: str, repetitions: int = 12) -> dict:
    """Select targets, nuisance columns, and unused columns independently."""
    max_variance = 1.0
    max_block_error = 0.0
    min_logdet = 0.0
    for trial in range(repetitions):
        permutation = rng.permutation(len(g))
        target_count = min(1 + trial % 5, len(g))
        nuisance_count = min(trial % 8, len(g) - target_count)
        target = permutation[:target_count]
        nuisance = permutation[target_count : target_count + nuisance_count]
        union = np.concatenate([target, nuisance])
        ss = g[np.ix_(target, target)]
        if nuisance_count:
            st = g[np.ix_(target, nuisance)]
            tt = g[np.ix_(nuisance, nuisance)]
            h = ss - st @ np.linalg.solve(tt, st.conj().T)
        else:
            h = ss
        inverse_h = np.linalg.inv(h)
        variances = np.real(np.diag(inverse_h))
        inverse_union = np.linalg.inv(g[np.ix_(union, union)])
        block_error = float(np.max(np.abs(inverse_h - inverse_union[:target_count, :target_count])))
        check(block_error < TOL, f"{name}, trial {trial}: Schur inverse block identity.")
        check(float(variances.min()) >= 1 - TOL, f"{name}, trial {trial}: variance lower bound.")
        check(float(variances.max()) <= KANTOROVICH_BOUND + TOL,
              f"{name}, trial {trial}: variance spectral bound.")
        check(float(variances.max()) <= full_variance + TOL,
              f"{name}, trial {trial}: full nuisance is worst case.")
        logdet_h = logdet_hermitian(h)
        check(logdet_h <= TOL, f"{name}, trial {trial}: conditional determinant upper bound.")
        check(logdet_h >= -target_count * math.log(KANTOROVICH_BOUND) - TOL,
              f"{name}, trial {trial}: conditional determinant spectral bound.")
        check(logdet_h >= -target_count * math.log(full_variance) - TOL,
              f"{name}, trial {trial}: conditional determinant exact variance bound.")
        max_variance = max(max_variance, float(variances.max()))
        max_block_error = max(max_block_error, block_error)
        min_logdet = min(min_logdet, logdet_h)
    return {
        "trials": repetitions,
        "largest_tested_target_variance": max_variance,
        "maximum_schur_inverse_block_error": max_block_error,
        "smallest_tested_conditional_log_determinant": min_logdet,
    }


def make_figure(destination: Path, infinite_variance: float, diagonal: np.ndarray) -> None:
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "legend.fontsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "pdf.fonttype": 42,
    })
    fig, axes = plt.subplots(1, 2, figsize=(11.4, 4.25), constrained_layout=True)
    theta = np.linspace(0, 2 * np.pi, 3001)
    axes[0].plot(theta / np.pi, spectrum(theta), color="#175E91", lw=1.7,
                 label=r"$g(\theta)=|P(e^{i\theta})|^2/13$")
    axes[0].axhline(A, color="#B16521", ls="--", lw=1.1, label=r"Bounds $9/13,\;25/13$")
    axes[0].axhline(B, color="#B16521", ls="--", lw=1.1)
    axes[0].axhline(1, color="#777777", lw=0.9, ls=":", label="Ideal value 1")
    axes[0].set(xlim=(0, 2), ylim=(0.60, 2.02), xlabel=r"Angle $\theta/\pi$",
                ylabel="Squared singular-value symbol", title="Barker-13 convolution spectrum")
    axes[0].legend(loc="upper right", frameon=True)
    axes[0].grid(alpha=0.15)

    positions = np.arange(len(diagonal))
    axes[1].plot(positions, diagonal, color="#175E91", lw=1.8,
                 label="65-column window; all other columns nuisance")
    axes[1].axhline(infinite_variance, color="#B16521", ls="--", lw=1.3,
                    label=rf"Infinite nuisance: $\nu\approx {infinite_variance:.6f}$")
    axes[1].axhline(1, color="#777777", ls=":", lw=1.1, label="Ideal variance factor 1")
    axes[1].set(xlim=(0, len(diagonal) - 1), ylim=(0.997, infinite_variance + 0.010),
                xlabel="Target column index", ylabel="Variance inflation factor",
                title="Finite-window estimation approaches the infinite limit")
    axes[1].legend(loc="lower center", frameon=True)
    axes[1].grid(alpha=0.15)
    fig.suptitle("Numerical illustration: one binary word, different boundary conditions", fontsize=12)
    fig.savefig(destination / "convolution_example.pdf", metadata={"Title": "Binary convolution numerical illustration"})
    fig.savefig(destination / "convolution_example.png", dpi=180)
    plt.close(fig)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-directory", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    output = args.output_directory
    figures = output / "figures"
    figures.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(20261130)

    check(CORRELATIONS.tolist() == [13, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
          "The Barker-13 autocorrelation vector differs from the expected exact integers.")
    check(N * N / (2 * np.dot(CORRELATIONS[1:], CORRELATIONS[1:])) == MERIT_FACTOR,
          "Merit factor arithmetic.")
    infinite_variance, quadrature_error = quad(
        lambda t: float(1 / spectrum(t)) / (2 * np.pi), 0, 2 * np.pi,
        epsabs=2e-13, epsrel=2e-13, limit=1000,
    )
    infinite_logdet_loss, loss_quadrature_error = quad(
        lambda t: -0.5 * math.log(float(spectrum(t))) / (2 * np.pi), 0, 2 * np.pi,
        epsabs=2e-13, epsrel=2e-13, limit=1000,
    )
    check(1 + 1 / (B * MERIT_FACTOR) - TOL <= infinite_variance <= MERIT_VARIANCE_BOUND + TOL,
          "Infinite nuisance merit-factor bounds.")
    check(infinite_variance <= KANTOROVICH_BOUND + TOL, "Infinite nuisance spectral bound.")
    determinant_lower = 1 / (4 * B * MERIT_FACTOR)
    determinant_upper = 1 / (4 * A * MERIT_FACTOR)
    check(determinant_lower - TOL <= infinite_logdet_loss <= determinant_upper + TOL,
          "Infinite limiting determinant bounds.")

    cycles = []
    for size in [13, 25, 26, 41]:
        for phase in [0.0, 0.37, math.pi]:
            matrix = twisted_cycle_matrix(size, phase)
            gram = matrix.conj().T @ matrix
            eigenvalues = spectrum((phase + 2 * np.pi * np.arange(size)) / size)
            row = {"size": size, "twist_radians": phase, **check_gram(gram, f"cycle {size}/{phase}")}
            check(np.max(np.abs(np.sort(eigenvalues) - np.linalg.eigvalsh(gram))) < TOL,
                  "Twisted-cycle Fourier eigenvalues.")
            inverse_diagonal = np.real(np.diag(np.linalg.inv(gram)))
            variance = float(np.mean(1 / eigenvalues))
            check(np.max(np.abs(inverse_diagonal - variance)) < TOL,
                  "Twisted-cycle inverse diagonal is constant.")
            boundary_difference = abs(variance - infinite_variance)
            boundary_bound = DECAY_CONSTANT * DECAY_RATIO ** math.ceil(size / BANDWIDTH)
            check(boundary_difference <= boundary_bound + TOL, "Twisted-cycle boundary decay.")
            logdet_loss = -0.5 * float(np.mean(np.log(eigenvalues)))
            if size >= 25:
                check(abs(float(np.mean((eigenvalues - 1) ** 2)) - 1 / MERIT_FACTOR) < TOL,
                      "No-aliasing reciprocal merit factor on a sufficiently long cycle.")
                check(determinant_lower - TOL <= logdet_loss <= determinant_upper + TOL,
                      "Cyclic determinant merit-factor bounds.")
                check(variance <= MERIT_VARIANCE_BOUND + TOL, "Cyclic variance merit-factor bound.")
            row.update({
                "exact_inverse_diagonal_numerical": variance,
                "difference_from_infinite_nuisance": boundary_difference,
                "proved_boundary_error_bound": boundary_bound,
                "negative_log_absolute_determinant_per_column": logdet_loss,
                "merit_factor_determinant_bounds_applicable": size >= 25,
                "schur_trials": schur_trials(gram, variance, rng, f"cycle {size}/{phase}"),
            })
            cycles.append(row)

    windows = []
    diagonal_65 = None
    for length in [1, 7, 13, 31, 65]:
        gram = gram_on_support(np.arange(length))
        matrix = full_linear_matrix(length)
        check(np.max(np.abs(matrix.T @ matrix - gram)) < TOL,
              "Full linear convolution and Toeplitz Gram agree.")
        diagonal = np.diag(np.linalg.inv(gram))
        distances = np.minimum(np.arange(length) + 1, length - np.arange(length))
        exponents = 2 * ((distances + BANDWIDTH - 1) // BANDWIDTH)
        bounds = DECAY_CONSTANT * DECAY_RATIO ** exponents
        differences = infinite_variance - diagonal
        check(float(differences.min()) >= -TOL, "Finite-window variance cannot exceed infinite nuisance.")
        check(bool(np.all(differences <= bounds + TOL)), "Finite-window boundary decay.")
        row = {
            "input_columns": length,
            "output_rows": length + N - 1,
            **check_gram(gram, f"linear window {length}"),
            "inverse_diagonal": diagonal.tolist(),
            "distance_to_complement": distances.tolist(),
            "difference_from_infinite_nuisance": differences.tolist(),
            "proved_boundary_error_bound": bounds.tolist(),
            "schur_trials": schur_trials(gram, infinite_variance, rng, f"linear window {length}"),
        }
        windows.append(row)
        if length == 65:
            diagonal_65 = diagonal

    support = [0, 1, 3, 8, 12, 13, 17, 22, 30, 31, 43, 51, 63, 64, 80, 83, 95, 96, 111, 130]
    nonconsecutive = {
        "support": support,
        **check_gram(gram_on_support(support), "nonconsecutive support"),
        "schur_trials": schur_trials(gram_on_support(support), infinite_variance, rng,
                                    "nonconsecutive support", repetitions=30),
    }
    assert diagonal_65 is not None
    make_figure(figures, infinite_variance, diagonal_65)
    results = {
        "status": "All listed finite numerical consistency checks passed.",
        "scope": "Numerical illustration only; infinite-size and existence claims require the analytic proofs.",
        "seed": 20261130,
        "assertion_count": CHECKS,
        "comparison_absolute_tolerance": TOL,
        "word": SIGNS.tolist(),
        "aperiodic_autocorrelations": CORRELATIONS.tolist(),
        "parameters": {
            "a": A, "b": B, "merit_factor": MERIT_FACTOR,
            "spectral_variance_bound": KANTOROVICH_BOUND,
            "merit_variance_bound": MERIT_VARIANCE_BOUND,
            "chebyshev_decay_ratio": DECAY_RATIO,
            "chebyshev_decay_constant": DECAY_CONSTANT,
            "determinant_loss_lower_bound": determinant_lower,
            "determinant_loss_upper_bound": determinant_upper,
        },
        "infinite_nuisance_variance": infinite_variance,
        "variance_quadrature_estimated_absolute_error": quadrature_error,
        "infinite_negative_log_determinant_rate": infinite_logdet_loss,
        "logdet_quadrature_estimated_absolute_error": loss_quadrature_error,
        "cycles": cycles,
        "linear_windows": windows,
        "nonconsecutive_support": nonconsecutive,
    }
    results_path = output / "numerical_results.json"
    results_path.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "assertion_count": CHECKS,
        "infinite_nuisance_variance": infinite_variance,
        "infinite_negative_log_determinant_rate": infinite_logdet_loss,
        "results": str(results_path),
        "figure_pdf": str(figures / "convolution_example.pdf"),
        "figure_png": str(figures / "convolution_example.png"),
    }, indent=2))


if __name__ == "__main__":
    main()
