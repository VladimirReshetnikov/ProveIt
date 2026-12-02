#!/usr/bin/env python3
"""Supporting exact checks and simulations for critical collision laws.

The proof is in paper.tex. Simulations concern the environmental renewal
maximum; they do not directly evaluate the infinite density energy.
Run from the paper directory: python3 code/verify_and_plot.py
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import math
import platform

import numpy as np
import scipy
from scipy.optimize import brentq
from scipy.special import ndtr
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
SEED = 20261201


def convolution(left, right):
    out = {}
    for x, p in left.items():
        for y, q in right.items():
            out[x + y] = out.get(x + y, F(0)) + p * q
    return out


def collision_mass(distribution, radius):
    return sum((p for x, p in distribution.items() if abs(x) <= radius), F(0))


def exact_finite_checks():
    """Compare direct sample pairs with independent first-difference sums."""
    us = [F(1, 2), F(2, 3), F(3, 5), F(4, 7), F(5, 9)]
    law = {F(0): F(1, 2), F(1, 2): F(1, 4), F(1): F(1, 4)}
    a = sum(p * p for p in law.values())
    residuals = [F(1)]
    fragments = []
    for u in us:
        fragments.append(residuals[-1] * (1 - u))
        residuals.append(residuals[-1] * u)
    atoms = {F(0): F(1)}
    for b in fragments:
        atoms = convolution(atoms, {b * x: p for x, p in law.items()})
    direct_diff = {}
    for x, p in atoms.items():
        for y, q in atoms.items():
            direct_diff[x - y] = direct_diff.get(x - y, F(0)) + p * q
    digit_diff = {}
    for x, p in law.items():
        for y, q in law.items():
            digit_diff[x - y] = digit_diff.get(x - y, F(0)) + p * q
    assert digit_diff[F(0)] == a
    difference_sum = {F(0): F(1)}
    for b in fragments:
        difference_sum = convolution(difference_sum, {b * x: p for x, p in digit_diff.items()})
    assert difference_sum == direct_diff
    assert sum(direct_diff.values()) == 1

    # At first difference j, earlier differences are zero and the current
    # difference is drawn from the nonzero conditional digit-difference law.
    conditional_differences = []
    for j, b in enumerate(fragments):
        current = {b * x: p / (1 - a) for x, p in digit_diff.items() if x}
        for later in fragments[j + 1:]:
            current = convolution(current, {later * x: p for x, p in digit_diff.items()})
        assert sum(current.values()) == 1
        conditional_differences.append(current)
    radii = [F(1), F(1, 4), F(1, 10), F(1, 30), F(1, 100), F(1, 300)]
    checks = []
    for radius in radii:
        direct = collision_mass(direct_diff, radius)
        decomposed = a ** len(us)
        for j, dist in enumerate(conditional_differences):
            decomposed += (1 - a) * a ** j * collision_mass(dist, radius)
        assert direct == decomposed
        prefix_lower = max(
            F(1, 2) * a ** j * min(F(1), radius / residuals[j])
            for j in range(len(us) + 1)
        )
        assert direct >= prefix_lower
        checks.append({"radius": str(radius), "collision_mass": str(direct),
                       "decomposition_exact": True, "max_prefix_lower_bound": str(prefix_lower)})
    return {"digits": {str(x): str(p) for x, p in law.items()},
            "uniform_variables": [str(x) for x in us],
            "atom_count": len(atoms), "difference_atom_count": len(direct_diff),
            "independent_distribution_equality": True, "checks": checks}


def kappa(h):
    # Divide the equation by k to remove its uninteresting zero root.
    def g(k):
        return -math.log1p(-k) / k - h
    return brentq(g, 1e-10, 1 - 1e-12, xtol=1e-14)


def brownian_max_cdf(x, lam, u=1.0):
    x = np.asarray(x, dtype=float)
    values = ndtr((x + lam * u) / math.sqrt(u)) - np.exp(-2 * lam * x) * ndtr((lam * u - x) / math.sqrt(u))
    return np.where(x >= 0, np.clip(values, 0, 1), 0)


def environmental_max_cdf(x, eps):
    x = np.asarray(x, dtype=float)
    kap = kappa(1 + eps)
    return np.where(x >= 0, 1 - (1 - kap) * np.exp(-kap * x / eps), 0)


def simulate_poisson_maxima(rng, T, lam, samples=12000, batch_size=300):
    """Exact finite-horizon Poisson paths, ignoring no event times."""
    h = 1 + lam / math.sqrt(T)
    result = []
    for start in range(0, samples, batch_size):
        count = min(batch_size, samples - start)
        # Poisson event count is sampled first. Given it, unordered event
        # times are independent uniform variables; sorting gives the exact law.
        ns = rng.poisson(T, size=count)
        for n in ns:
            events = np.sort(rng.uniform(0.0, T, size=n))
            left_values = events - h * np.arange(n)
            endpoint = T - h * n
            maximum = max(0.0, endpoint, float(np.max(left_values)) if n else 0.0)
            result.append(maximum / math.sqrt(T))
    return np.array(result)


def empirical_distance(samples, cdf):
    values = np.sort(samples)
    theoretical = cdf(values)
    n = len(values)
    return float(max(np.max(np.arange(1, n + 1) / n - theoretical),
                     np.max(theoretical - np.arange(n) / n)))


def make_figures():
    plt.rcParams.update({"font.size": 10, "axes.titlesize": 11,
                         "font.family": "DejaVu Sans", "axes.spines.top": False,
                         "axes.spines.right": False})
    x = np.linspace(0, 4, 500)
    fig, axs = plt.subplots(1, 2, figsize=(10.8, 3.8), constrained_layout=True)
    for lam, color in [(-1, "#b34b38"), (0, "#245c87"), (1, "#36866c")]:
        axs[0].plot(x, brownian_max_cdf(x, lam), color=color, lw=2,
                    label=rf"$\lambda={lam}$")
    axs[0].set(title="Critical window: Brownian running maximum",
               xlabel="Scaled logarithmic collision excess", ylabel="Cumulative probability",
               ylim=(-.015, 1.015))
    axs[0].legend(frameon=False)
    for eps, color in [(.1, "#a86629"), (.05, "#6078a7"), (.02, "#36866c")]:
        axs[1].plot(x, environmental_max_cdf(x, eps), color=color, lw=1.8,
                    label=rf"Renewal maximum, $\varepsilon={eps:g}$")
    axs[1].plot(x, 1 - np.exp(-2*x), "k--", lw=1.8, label="Exponential limit, rate 2")
    axs[1].set(title="Near-critical maximum and energy limit",
               xlabel="Scaled maximum / limiting scaled log energy", ylabel="Cumulative probability",
               ylim=(-.015, 1.015))
    axs[1].legend(frameon=False, fontsize=8.3, loc="lower right")
    for ax in axs:
        ax.grid(alpha=.18)
    (ROOT / "figures").mkdir(exist_ok=True)
    fig.savefig(ROOT / "figures/critical_laws.pdf")
    fig.savefig(ROOT / "figures/critical_laws.png", dpi=180)
    plt.close(fig)


def main():
    rng = np.random.default_rng(SEED)
    result = {"purpose": "Supporting exact checks and renewal-maximum simulations; not a formal proof",
              "seed": SEED, "python": platform.python_version(),
              "numpy": np.__version__, "scipy": scipy.__version__,
              "finite_exact_checks": exact_finite_checks()}
    p = (1 + math.sqrt(6 / math.e - 2)) / 3
    a = p*p + (1-p)**2 / 2
    assert abs(a - math.exp(-1)) < 2e-15
    result["critical_example"] = {"p": p, "other_probabilities": (1-p)/2,
                                  "collision_probability": a,
                                  "collision_entropy": -math.log(a),
                                  "equation_error": abs(a - math.exp(-1))}
    result["kappa_checks"] = []
    for eps in [.2, .1, .05, .02, .01, .005]:
        kap = kappa(1 + eps)
        assert 2*eps/(1+2*eps) - 1e-12 <= kap <= 2*eps + 1e-12
        result["kappa_checks"].append({"epsilon": eps, "kappa": kap,
                                     "kappa_over_epsilon": kap/eps,
                                     "equation_residual": abs(1-kap-math.exp(-(1+eps)*kap))})
    result["finite_horizon_simulations"] = []
    for lam in [-1.0, 0.0, 1.0]:
        for T in [256.0, 1024.0]:
            sample = simulate_poisson_maxima(rng, T, lam)
            result["finite_horizon_simulations"].append({
                "lambda": lam, "T": T, "samples": len(sample),
                "empirical_Kolmogorov_distance_to_Brownian_limit":
                    empirical_distance(sample, lambda x: brownian_max_cdf(x, lam)),
                "sample_median": float(np.median(sample)),
                "interpretation": "Exact Poisson maximum simulation; finite-T convergence diagnostic only"})
    make_figures()
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results/verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"exact_checks_passed": True, "critical_p": p,
                      "simulation_runs": len(result["finite_horizon_simulations"]),
                      "report": "results/verification.json"}, indent=2))


if __name__ == "__main__":
    main()
