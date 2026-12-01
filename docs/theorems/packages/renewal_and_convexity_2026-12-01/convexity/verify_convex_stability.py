#!/usr/bin/env python3
"""Numerical illustrations of the proved near-disk sharpness construction.

This is not a proof. The article proves positivity, convergence, and all bounds
analytically. This script checks the normalizations and constants on a spectral
grid, and records reproducible diagnostics for smooth examples.

Requires Python 3 and NumPy. Optional matplotlib creates the convergence plot.
Run: python3 verify_convex_stability.py --output OUTPUT_DIRECTORY
"""
from __future__ import annotations

import argparse
import csv
import json
from pathlib import Path
import numpy as np


def entropy_envelope(delta: float) -> float:
    if abs(delta) < 1e-5:
        return delta * delta / 8 - delta**4 / 576
    excess = np.expm1(delta)
    return float(np.log(excess / delta) - 1 + delta / excess)


def smooth_likelihood(delta: float, steepness: float, size: int,
                      mode: str) -> np.ndarray:
    phase = 2 * np.pi * np.arange(size) / size
    if mode == "tv_jeffreys":
        high_fraction = 1 / (1 + np.exp(delta / 2))
        low, high = np.exp(-delta / 2), np.exp(delta / 2)
    elif mode == "directed_kl":
        high_fraction = 1 / delta - 1 / np.expm1(delta)
        low, high = 1.0, np.exp(delta)
    else:
        raise ValueError(mode)
    indicator = (1 + np.tanh(steepness * (
        np.cos(phase) - np.cos(np.pi * high_fraction)))) / 2
    rho = low + (high - low) * indicator
    return rho / rho.mean()


def check_case(rho: np.ndarray, frequency: int, p: float) -> dict:
    size = rho.size
    modes = np.fft.fftfreq(size, d=1 / size)
    support_hat = np.fft.fft(rho) / (1 - (frequency * modes)**2)
    support = np.fft.ifft(support_hat).real
    if min(support) <= 0 or min(rho) <= 0:
        raise AssertionError("The computed example lacks positive support/curvature")
    # All averages use the uniform normal-angle law P of the unit disk.
    q = support * rho
    q /= q.mean()
    measured_ratio = support**(1 - p) * rho
    g = np.log(measured_ratio)
    delta = float(g.max() - g.min())
    tilted = measured_ratio / measured_ratio.mean()
    tv = float(np.abs(q - 1).mean() / 2)
    kl_pq = float(-np.log(q).mean())
    kl_qp = float((q * np.log(q)).mean())
    jeffreys = kl_pq + kl_qp
    pythagorean_slack = float(-np.log(tilted).mean() - kl_pq
                             - (q * np.log(q / tilted)).mean())
    result = dict(
        frequency=frequency, p=p, data_log_oscillation=delta,
        total_variation=tv, tv_bound=float(np.tanh(delta / 4)),
        jeffreys=jeffreys,
        jeffreys_bound=float(delta * np.tanh(delta / 4)),
        kl_pq=kl_pq, kl_qp=kl_qp, kl_bound=entropy_envelope(delta),
        pythagorean_slack=pythagorean_slack,
        hausdorff_distance=float(np.max(np.abs(support - 1))),
        minimum_support=float(support.min()),
        minimum_curvature_radius=float(rho.min()),
        probability_normalization_error=float(abs(q.mean() - 1)),
    )
    tol = 5e-9
    for name in ["total_variation", "jeffreys", "kl_pq", "kl_qp"]:
        bound = {"total_variation": "tv_bound", "jeffreys": "jeffreys_bound",
                 "kl_pq": "kl_bound", "kl_qp": "kl_bound"}[name]
        if result[name] > result[bound] + tol:
            raise AssertionError(f"Numerical bound failed: {name}: {result}")
    if pythagorean_slack < -tol:
        raise AssertionError(f"Numerical Pythagorean inequality failed: {result}")
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output", type=Path,
        default=Path(__file__).resolve().parent / "convex_diagnostics",
        help="Output directory; default is convex_diagnostics beside this script",
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    delta = 2.0
    rows = []
    for mode in ["tv_jeffreys", "directed_kl"]:
        for steepness in [16.0, 64.0, 256.0]:
            rho = smooth_likelihood(delta, steepness, 65536, mode)
            for frequency in [4, 16, 64]:
                for p in [0.0, 0.3, 1.0, 2.0, 3.0]:
                    row = check_case(rho, frequency, p)
                    row = dict(mode=mode, steepness=steepness, **row)
                    rows.append(row)
    with (args.output / "convex_sharpness.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    summary = {
        "status": "all numerical inequalities passed",
        "proof_status": "diagnostics only; analytic proofs are in the article",
        "cases": len(rows), "spectral_grid_size": 65536,
        "limiting_data_oscillation": delta,
        "limiting_tv": float(np.tanh(delta / 4)),
        "limiting_jeffreys": float(delta * np.tanh(delta / 4)),
        "limiting_directed_kl": entropy_envelope(delta),
        "maximum_probability_normalization_error": max(
            row["probability_normalization_error"] for row in rows),
        "minimum_pythagorean_slack": min(row["pythagorean_slack"] for row in rows),
        "numpy_version": np.__version__,
    }
    (args.output / "convex_sharpness_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
