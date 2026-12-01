#!/usr/bin/env python3
"""Reproduce finite-cube checks and figures for the common-noise theorem.

These are floating-point checks and exact symbolic identities, not a formal
verification of the paper or of the imported sharp BSC theorem.  All entropies
use natural logarithms.  No convergence rate for any external theorem is used.

Run from any working directory:
    python code/verify_common_noise.py
Optional:
    python code/verify_common_noise.py --output-dir /absolute/output/directory

Dependencies: Python 3.10+, numpy, scipy, matplotlib, sympy.
"""

from __future__ import annotations

import argparse
import csv
import itertools
import json
import math
import platform
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy
from scipy.special import xlogy
import sympy as sp


SEED = 20261130
TOLERANCE = 2e-10
LOG2 = math.log(2.0)


def psi(x):
    """Even binary entropy deficit, defined continuously at both endpoints."""
    z = np.clip(np.asarray(x, dtype=float), -1.0, 1.0)
    return 0.5 * (xlogy(1.0 + z, 1.0 + z)
                  + xlogy(1.0 - z, 1.0 - z))


def psi_inverse(y):
    """The nonnegative inverse on [0, log(2)], by vectorized bisection."""
    v = np.clip(np.asarray(y, dtype=float), 0.0, LOG2)
    lo = np.zeros_like(v)
    hi = np.ones_like(v)
    for _ in range(62):
        mid = (lo + hi) / 2.0
        below = psi(mid) < v
        lo = np.where(below, mid, lo)
        hi = np.where(below, hi, mid)
    return np.where(v == 0.0, 0.0, np.where(v == LOG2, 1.0, (lo + hi) / 2.0))


def radius(values):
    return psi_inverse(np.mean(psi(values), axis=-1))


def cube(n):
    """Rows are cube points, columns are Walsh characters indexed by masks."""
    size = 1 << n
    matrix = np.array([
        [1.0 if (x & mask).bit_count() % 2 == 0 else -1.0
         for mask in range(size)]
        for x in range(size)
    ])
    degree = np.array([mask.bit_count() for mask in range(size)], dtype=float)
    return matrix, degree


def apply_multiplier(values, walsh, multipliers):
    coefficients = np.asarray(values) @ walsh / walsh.shape[0]
    return (coefficients * multipliers) @ walsh.T


def noise_scenarios(degree):
    """Four probability laws with exactly the same mean reliability 1/2."""
    return {
        "independent": (0.5 ** degree),
        "two_regimes": (0.15 ** degree + 0.85 ** degree) / 2.0,
        "uniform_reliability": 1.0 / (degree + 1.0),
        "all_or_refresh": np.where(degree == 0.0, 1.0, 0.5),
    }


def fractional_multiplier(degree, alpha, time):
    # Explicitly fix the constant character at eigenvalue one, including alpha=0.
    power = np.where(degree == 0.0, 0.0, np.maximum(degree, 1.0) ** alpha)
    return np.exp(-time * power)


def check_nonnegative(name, values, report):
    a = np.asarray(values, dtype=float)
    minimum = float(np.min(a))
    report[name] = {"count": int(a.size), "minimum_slack": minimum}
    if not np.all(np.isfinite(a)) or minimum < -TOLERANCE:
        raise AssertionError(f"{name}: minimum slack {minimum}")


def check_residual(name, values, report):
    a = np.asarray(values, dtype=float)
    maximum = float(np.max(np.abs(a)))
    report[name] = {"count": int(a.size), "maximum_absolute_residual": maximum}
    if not np.all(np.isfinite(a)) or maximum > TOLERANCE:
        raise AssertionError(f"{name}: maximum residual {maximum}")


def symbolic_checks():
    r, m, p = sp.symbols("r m p", real=True)
    a = sp.atanh(r)
    k = (1-r*r)*a*a
    # The entropy coordinate is t=psi(r), hence d/dt=(1/atanh(r))*d/dr.
    first = sp.simplify(sp.diff(k, r) / a)
    second = sp.simplify(sp.diff(first, r) / a)
    first_expected = 2*(1-r*a)
    second_expected = -2*(1+r/((1-r*r)*a))
    assert sp.simplify(first-first_expected) == 0
    assert sp.simplify(second-second_expected) == 0

    def symbolic_psi(z):
        return ((1+z)*sp.log(1+z)+(1-z)*sp.log(1-z))/2

    # The biased Boolean law has P(f=1)=(1+m)/2.  A reveal-or-refresh
    # channel with reveal probability p has posterior m+p*(f-m).
    biased = ((1+m)/2*symbolic_psi(m+p*(1-m))
              +(1-m)/2*symbolic_psi(m+p*(-1-m))-symbolic_psi(m))
    first_at_zero = sp.simplify(sp.diff(biased, p).subs(p, 0))
    quadratic = sp.simplify(sp.diff(biased, p, 2).subs(p, 0)/2)
    cubic = sp.simplify(sp.diff(biased, p, 3).subs(p, 0)/6)
    assert first_at_zero == 0
    assert quadratic == sp.Rational(1, 2)
    assert sp.simplify(cubic + 2*m*m/(3*(1-m*m))) == 0
    return {
        "status": "exact symbolic identities checked by SymPy",
        "K_first_entropy_derivative": str(first_expected),
        "K_second_entropy_derivative": str(second_expected),
        "biased_linear_coefficient": str(first_at_zero),
        "biased_quadratic_coefficient": str(quadratic),
        "biased_cubic_coefficient": str(-2*m*m/(3*(1-m*m))),
        "domains": "0<r<1 for K derivatives; -1<m<1 for biased expansion",
    }


def exhaustive_boolean_checks(report):
    walsh, degree = cube(4)
    size = walsh.shape[0]
    functions = -np.ones((math.comb(size, size//2), size))
    for row, support in enumerate(itertools.combinations(range(size), size//2)):
        functions[row, list(support)] = 1.0
    coefficients = functions @ walsh / size
    dictator_distance = (1.0-np.max(np.abs(coefficients[:, [1, 2, 4, 8]]), axis=1))/2.0
    nonsigneddictator = dictator_distance > 1e-12
    scenario_details = {}
    for name, multiplier in noise_scenarios(degree).items():
        posterior = (coefficients * multiplier) @ walsh.T
        information = np.mean(psi(posterior), axis=1)
        gap = float(psi(0.5)) - information
        check_nonnegative(f"boolean_n4_{name}", gap, report)
        scenario_details[name] = {
            "mean_reliability": 0.5,
            "number_of_balanced_functions": len(functions),
            "number_attaining_bound_within_tolerance": int(np.sum(np.abs(gap)<TOLERANCE)),
            "minimum_gap_among_nondictators": float(np.min(gap[nonsigneddictator])),
            "minimum_gap_divided_by_dictator_distance_among_nondictators":
                float(np.min(gap[nonsigneddictator]/dictator_distance[nonsigneddictator])),
        }
    # A separate exact structural degeneracy check at another reveal probability.
    reveal = 0.42
    multiplier = np.where(degree == 0.0, 1.0, reveal)
    posterior = (coefficients * multiplier) @ walsh.T
    check_residual("all_or_refresh_all_balanced_boolean_posteriors",
                   posterior-reveal*functions, report)
    check_residual("all_or_refresh_all_balanced_boolean_information",
                   np.mean(psi(posterior), axis=1)-psi(reveal), report)
    return scenario_details


def random_soft_checks(rng, report):
    mixtures, semigroups, generators = [], [], []
    dictator_mixture, dictator_semigroup, dictator_generator = [], [], []
    alpha_values = (0.25, 0.5, 0.75)
    time_values = (0.08, 0.35, math.log(2.0), 1.7)
    for n in range(1, 7):
        walsh, degree = cube(n)
        size = walsh.shape[0]
        values = rng.normal(size=(160, size))
        values -= np.mean(values, axis=1, keepdims=True)
        values *= rng.uniform(0.1, 0.98, size=(160, 1))/np.max(np.abs(values), axis=1, keepdims=True)
        initial_radius = radius(values)
        coefficients = values @ walsh / size
        for multiplier in noise_scenarios(degree).values():
            posterior = (coefficients*multiplier) @ walsh.T
            mixtures.extend((0.5*initial_radius-radius(posterior)).tolist())
        for alpha in alpha_values:
            powers = np.where(degree == 0, 0.0, np.maximum(degree, 1.0)**alpha)
            generator_value = (coefficients*powers) @ walsh.T
            lhs = np.mean(np.arctanh(values)*generator_value, axis=1)
            rhs = initial_radius*np.arctanh(initial_radius)
            generators.extend((lhs-rhs).tolist())
            for time in time_values:
                posterior = (coefficients*fractional_multiplier(degree, alpha, time)) @ walsh.T
                semigroups.extend((math.exp(-time)*initial_radius-radius(posterior)).tolist())

        for amplitude in (0.1, 0.35, 0.8, 1.0):
            values = amplitude*walsh[:, 1]
            for multiplier in noise_scenarios(degree).values():
                posterior = apply_multiplier(values, walsh, multiplier)
                dictator_mixture.append(float(radius(posterior))-0.5*amplitude)
            for alpha in alpha_values:
                for time in time_values:
                    posterior = apply_multiplier(values, walsh, fractional_multiplier(degree, alpha, time))
                    dictator_semigroup.append(float(radius(posterior))-math.exp(-time)*amplitude)
                if amplitude < 1.0:
                    powers = np.where(degree == 0, 0.0, np.maximum(degree, 1.0)**alpha)
                    lhs = np.mean(np.arctanh(values)*apply_multiplier(values, walsh, powers))
                    dictator_generator.append(float(lhs-amplitude*np.arctanh(amplitude)))
    check_nonnegative("balanced_soft_mixture_contraction", mixtures, report)
    check_nonnegative("balanced_soft_fractional_semigroup_contraction", semigroups, report)
    check_nonnegative("balanced_soft_fractional_generator_inequality", generators, report)
    check_residual("soft_dictator_mixture_equality", dictator_mixture, report)
    check_residual("soft_dictator_fractional_semigroup_equality", dictator_semigroup, report)
    check_residual("soft_dictator_fractional_generator_equality", dictator_generator, report)

    u, v = rng.uniform(-0.99, 0.99, size=(2, 5000, 16))
    weight = rng.uniform(0, 1, size=5000)
    gap = weight*radius(u)+(1-weight)*radius(v)-radius(weight[:, None]*u+(1-weight[:, None])*v)
    check_nonnegative("entropy_gauge_convexity", gap, report)
    return {"balanced_soft_inputs": 960, "dimensions": [1, 2, 3, 4, 5, 6],
            "fractional_powers": list(alpha_values), "semigroup_times": list(time_values)}


def biased_counterexample():
    values = np.array([1.0, 1.0, 1.0, -1.0])
    mean = float(np.mean(values))
    reveal = 0.1
    posterior = mean+reveal*(values-mean)
    input_information = LOG2-float(psi(mean))
    output_information = float(np.mean(psi(posterior))-psi(mean))
    invalid_bound = float(psi(reveal*psi_inverse(input_information)))
    assert output_information > invalid_bound + 1e-5
    return {"input": values.tolist(), "mean": mean, "reveal_probability": reveal,
            "posterior": posterior.tolist(), "input_information_nats": input_information,
            "output_information_nats": output_information,
            "invalid_balanced_style_bound_nats": invalid_bound,
            "strict_violation": output_information-invalid_bound,
            "interpretation": "Counterexample to extending the initial-information formula to biased bits."}


def make_examples_and_figure(output_dir):
    walsh, degree = cube(4)
    functions = {
        "dictator": walsh[:, 1],
        "parity_2": walsh[:, 3],
        "parity_4": walsh[:, 15],
        "majority_3": np.sign(walsh[:, 1]+walsh[:, 2]+walsh[:, 4]),
    }
    labels = {"dictator": "Dictator", "parity_2": "2-bit parity",
              "parity_4": "4-bit parity", "majority_3": "3-bit majority"}
    colors = {"dictator": "#243E56", "parity_2": "#258C89",
              "parity_4": "#B67C3E", "majority_3": "#8B6BA2"}
    bound = float(psi(0.5))
    rows = []
    discrete = {name: [] for name in functions}
    for noise_name, multiplier in noise_scenarios(degree).items():
        for name, values in functions.items():
            posterior = apply_multiplier(values, walsh, multiplier)
            information = float(np.mean(psi(posterior)))
            discrete[name].append(information/bound)
            rows.append({"family": "common_noise", "noise": noise_name, "alpha": "",
                         "function": name, "mean_reliability": 0.5,
                         "information_nats": information, "dictator_bound_nats": bound,
                         "relative_information": information/bound})
    alphas = np.linspace(0.0, 1.0, 201)
    continuous = {name: [] for name in functions}
    for alpha in alphas:
        multiplier = fractional_multiplier(degree, float(alpha), math.log(2.0))
        for name, values in functions.items():
            information = float(np.mean(psi(apply_multiplier(values, walsh, multiplier))))
            continuous[name].append(information/bound)
            rows.append({"family": "fractional_noise", "noise": "fractional_number_operator",
                         "alpha": float(alpha), "function": name, "mean_reliability": 0.5,
                         "information_nats": information, "dictator_bound_nats": bound,
                         "relative_information": information/bound})
    with (output_dir/"examples.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)

    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9.5,
                         "axes.spines.top": False, "axes.spines.right": False,
                         "axes.titleweight": "semibold", "axes.labelcolor": "#263238",
                         "text.color": "#263238", "axes.edgecolor": "#BEC6CC",
                         "pdf.fonttype": 42, "ps.fonttype": 42})
    figure, axes = plt.subplots(1, 2, figsize=(12.2, 5.4), gridspec_kw={"width_ratios": [1.32, 1]})
    figure.subplots_adjust(left=0.065, right=0.985, bottom=0.22, top=0.73, wspace=0.28)
    x = np.arange(4)
    width = 0.19
    for index, name in enumerate(functions):
        axes[0].bar(x+(index-1.5)*width, discrete[name], width=width,
                    label=labels[name], color=colors[name], linewidth=0)
        axes[1].plot(alphas, continuous[name], color=colors[name], linewidth=2.1,
                     label=labels[name], linestyle="--" if name == "dictator" else "-")
    axes[0].set_xticks(x, ["Independent\n"+r"$\rho=1/2$", "Two regimes\n"+r"$\rho\in\{.15,.85\}$",
                          "Uniform\n"+r"$\rho\in[0,1]$", "All or refresh\n"+r"$\rho\in\{0,1\}$"])
    axes[0].set_title("A. Same mean reliability, different joint noise", loc="left", pad=12)
    axes[1].set_title("B. Fractional noise at fixed one-bit reliability", loc="left", pad=12)
    axes[1].set_xlabel(r"Fractional power $\alpha$ in $\exp[-(\log 2)\,\mathcal{N}^{\alpha}]$")
    axes[1].set_xlim(0, 1)
    for ax in axes:
        ax.set_ylim(0, 1.055)
        ax.set_ylabel("Information / sharp dictator bound")
        ax.set_yticks(np.linspace(0, 1, 6))
        ax.grid(axis="y", color="#E7EBEE", linewidth=0.7)
        ax.set_axisbelow(True)
    handles, legend_labels = axes[0].get_legend_handles_labels()
    figure.legend(handles, legend_labels, loc="upper left", bbox_to_anchor=(0.06, 0.85), ncol=4,
                  frameon=False, handlelength=1.1, columnspacing=1.2, fontsize=9)
    figure.suptitle("One hidden noise variable changes the fate of global summaries", x=0.065,
                    y=0.975, ha="left", fontsize=15, fontweight="semibold")
    figure.text(0.065, 0.905,
                r"Every channel shown has mean reliability $1/2$; the sharp bound is $\psi(1/2)=0.130812\ldots$ nats.",
                fontsize=10, color="#586570")
    figure.text(0.065, 0.052,
                "Values are exact finite-cube formulas evaluated numerically. At the all-or-refresh endpoint, every balanced Boolean summary ties.\n"
                "The fractional curve at alpha = 0 denotes its limiting channel. The numerical illustration is not a proof.",
                fontsize=8.5, linespacing=1.5, color="#586570")
    figure.savefig(output_dir/"common_noise_information.pdf")
    figure.savefig(output_dir/"common_noise_information.png", dpi=200)
    plt.close(figure)
    return {"example_rows": len(rows), "dictator_bound_nats": bound,
            "figure": "common_noise_information.pdf", "png": "common_noise_information.png"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path,
                        default=Path(__file__).resolve().parents[1]/"artifacts")
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(SEED)
    report = {"status": "in progress", "scope": "Finite numerical checks; not a formal proof",
              "random_seed": SEED, "floating_point_tolerance": TOLERANCE,
              "logarithm_base": "natural", "environment": {
                  "python": platform.python_version(), "numpy": np.__version__,
                  "scipy": scipy.__version__, "matplotlib": matplotlib.__version__,
                  "sympy": sp.__version__}}
    report["symbolic"] = symbolic_checks()
    checks = {}
    report["exhaustive_balanced_boolean"] = exhaustive_boolean_checks(checks)
    report["soft_input_configuration"] = random_soft_checks(rng, checks)
    report["biased_counterexample"] = biased_counterexample()
    report["illustration"] = make_examples_and_figure(args.output_dir)
    report["checks"] = checks
    report["status"] = "all configured checks passed"
    with (args.output_dir/"verification.json").open("w") as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({"status": report["status"], "output_directory": str(args.output_dir),
                      "balanced_boolean_functions": 12870,
                      "balanced_boolean_channel_cases": 4*12870,
                      "random_balanced_soft_inputs": 960,
                      "random_gauge_convexity_pairs": 5000,
                      "biased_counterexample_gap": report["biased_counterexample"]["strict_violation"]},
                     indent=2))


if __name__ == "__main__":
    main()
