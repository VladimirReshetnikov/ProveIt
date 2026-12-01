#!/usr/bin/env python3
"""Reproducible checks for the generic information-frontier research note.

The finite prime profile is NOT an exact numerical computation of optimal
generic information. It is the arithmetic staircase to which the theorem
uniformly approximates that optimum in L1. Monte Carlo is illustration only.

Dependencies: Python 3, numpy, matplotlib. Run from any directory:
  python3 explore_information_law.py --prime-limit 1000000 --samples 200000

Outputs default to ../data and ../figures relative to this script. Random seeds
are fixed. The exact small-group checks are sanity checks of the constructive
algorithm and linear-congruence lemma, not formal proofs of the main theorem.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import random
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def factor(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


class GenericOracle:
    """Opaque random labels for Z/N; algorithm uses only its methods."""

    def __init__(self, n: int, rng: random.Random):
        self.n = n
        self.__labels = list(range(n))
        rng.shuffle(self.__labels)
        self.__values = [0] * n
        for x, label in enumerate(self.__labels):
            self.__values[label] = x
        self.queries = 0
        self.zero = self.__labels[0]
        self.generator = self.__labels[1 % n]

    def challenge(self, x: int) -> int:
        return self.__labels[x % self.n]

    def add(self, a: int, b: int) -> int:
        self.queries += 1
        return self.__labels[(self.__values[a] + self.__values[b]) % self.n]

    def sub(self, a: int, b: int) -> int:
        self.queries += 1
        return self.__labels[(self.__values[a] - self.__values[b]) % self.n]


def power(oracle: GenericOracle, handle: int, exponent: int) -> int:
    if exponent < 0:
        handle = oracle.sub(oracle.zero, handle)
        exponent = -exponent
    answer = oracle.zero
    while exponent:
        if exponent & 1:
            answer = oracle.add(answer, handle)
        exponent >>= 1
        if exponent:
            handle = oracle.add(handle, handle)
    return answer


def recover_smooth_residue(oracle: GenericOracle, challenge: int,
                           factors: dict[int, int], cutoff: float) -> tuple[int, int]:
    """Returns x mod D and D; never accesses the oracle's label decoding."""
    n, g = oracle.n, oracle.generator
    residues: list[tuple[int, int]] = []
    for q, e in factors.items():
        if q > cutoff:
            continue
        u = power(oracle, g, n // q)
        m = math.isqrt(q)
        if m * m < q:
            m += 1
        table: dict[int, int] = {}
        cursor = oracle.zero
        for j in range(m):
            table[cursor] = j
            cursor = oracle.add(cursor, u)
        giant = oracle.sub(oracle.zero, cursor)
        xj = 0
        qj = 1
        for _ in range(e):
            correction = power(oracle, g, -xj)
            residual = oracle.add(challenge, correction)
            cursor = power(oracle, residual, n // (qj * q))
            digit = None
            for k in range(m + 1):
                if cursor in table:
                    candidate = k * m + table[cursor]
                    if candidate < q:
                        digit = candidate
                        break
                cursor = oracle.add(cursor, giant)
            if digit is None:
                raise AssertionError("baby-step giant-step failed")
            xj += digit * qj
            qj *= q
        residues.append((xj, qj))
    result, modulus = 0, 1
    for value, part in residues:
        coefficient = ((value - result) * pow(modulus, -1, part)) % part
        result += coefficient * modulus
        modulus *= part
    return result, modulus


def exact_checks() -> dict:
    rng = random.Random(20261201)
    cases = 0
    largest_ratio = 0.0
    # Exhaustive secrets for small composite groups, plus repeated-prime cases.
    groups = list(range(2, 81)) + [128, 243, 256, 360, 625, 840, 1024]
    for n in groups:
        factors = factor(n)
        cutoffs = sorted({1, max(factors), 2, 3, 5, 7})
        xs = range(n) if n <= 80 else [0, 1, n - 1] + [rng.randrange(n) for _ in range(12)]
        for x in xs:
            for cutoff in cutoffs:
                oracle = GenericOracle(n, rng)
                recovered, modulus = recover_smooth_residue(
                    oracle, oracle.challenge(x), factors, cutoff)
                wanted_modulus = math.prod(q ** e for q, e in factors.items() if q <= cutoff)
                assert modulus == wanted_modulus
                assert recovered == x % modulus
                ell = math.ceil(math.log2(n))
                bound = ell * (6 * ell + 5 + 2 * math.sqrt(cutoff))
                assert oracle.queries <= bound, (n, x, cutoff, oracle.queries, bound)
                largest_ratio = max(largest_ratio, oracle.queries / bound)
                cases += 1
    # Exact root-count check underlying the collision upper bound.
    congruence_cases = 0
    for b in range(2, 61):
        r = min(factor(b))
        for c in range(b):
            for d in range(b):
                if c == d == 0:
                    continue
                roots = sum((c * x + d) % b == 0 for x in range(b))
                assert roots * r <= b
                congruence_cases += 1
    return {"pohlig_hellman_cases": cases,
            "max_observed_query_count_over_proved_bound": largest_ratio,
            "linear_congruence_cases": congruence_cases,
            "status": "passed"}


def spf_sieve(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    if limit >= 1:
        spf[1] = 1
    for p in range(2, math.isqrt(limit) + 1):
        if spf[p] == p:
            for n in range(p * p, limit + 1, p):
                if spf[n] == n:
                    spf[n] = p
    return spf


def arithmetic_profiles(limit: int, grid: list[float]) -> tuple[list[dict], list[dict]]:
    spf = spf_sieve(limit)
    values = [[] for _ in grid]
    distribution = []
    for p in range(3, limit + 1):
        if spf[p] != p:
            continue
        n = p - 1
        den = math.log(n)
        masses = []
        while n > 1:
            q = spf[n]
            masses.append(math.log(q) / den)
            n //= q
        for j, t in enumerate(grid):
            mass = math.fsum(v for v in masses if v <= 2 * t)
            values[j].append(mass)
        if p >= max(3, limit // 2):
            distribution.append({"p": p,
                                 "profile_at_one_third": math.fsum(v for v in masses if v <= 2 / 3)})
    summary = []
    for t, sample in zip(grid, values):
        mean = math.fsum(sample) / len(sample)
        variance = math.fsum((x - mean) ** 2 for x in sample) / len(sample)
        summary.append({"t": t, "prime_count": len(sample), "mean": mean,
                        "variance": variance, "limiting_mean": 2 * t,
                        "limiting_variance": 2 * t * t - max(4 * t - 1, 0) ** 2 / 2})
    return summary, distribution


def pd_checks(samples: int, grid: list[float]) -> tuple[list[dict], dict, list[float], list[list[float]]]:
    rng = random.Random(2026120101)
    accum = [0.0] * len(grid)
    squares = [0.0] * len(grid)
    cross = [[0.0] * len(grid) for _ in grid]
    full_one_third = 0
    one_third_values = []
    example_partitions = []
    areas = []
    residual_max = 0.0
    for _ in range(samples):
        residual = 1.0
        residual_hi = 1.0
        parts = []
        while residual_hi > 1e-14:
            u = rng.random()
            part = residual * u
            residual *= 1 - u
            # Outward rounding certifies an upper bound for the unbroken
            # residual of these exact dyadic pseudorandom draws. It does not
            # certify the floating-point moments or the distribution itself.
            residual_hi = math.nextafter(residual_hi * (1 - u), math.inf)
            parts.append(part)
        residual_max = max(residual_max, residual_hi)
        if len(example_partitions) < 6:
            example_partitions.append(sorted(parts + [residual], reverse=True))
        # Residual pieces are all smaller than the smallest positive threshold.
        curve = [math.fsum(v for v in parts if v <= 2 * t) + residual for t in grid]
        full_one_third += max(parts) <= 2 / 3
        one_third_values.append(math.fsum(v for v in parts if v <= 2 / 3) + residual)
        # Exact breakpoint integral for the approximating mass partition. The
        # unobserved residual contributes an area uncertainty <=residual^2/2.
        concentration = math.fsum(v * v for v in parts) + residual * residual
        areas.append((1 - concentration) / 2)
        for i, value in enumerate(curve):
            accum[i] += value
            squares[i] += value * value
            for j, other in enumerate(curve):
                cross[i][j] += value * other
    summary = []
    for i, t in enumerate(grid):
        mean = accum[i] / samples
        variance = squares[i] / samples - mean * mean
        summary.append({"t": t, "samples": samples, "mean": mean,
                        "variance": variance, "theoretical_mean": 2 * t,
                        "theoretical_variance": 2 * t * t - max(4 * t - 1, 0) ** 2 / 2})
    covariances = []
    for i, s in enumerate(grid):
        for j, t in enumerate(grid):
            covariances.append({"s": s, "t": t,
                                "empirical": cross[i][j] / samples - accum[i] * accum[j] / samples ** 2,
                                "theoretical": 2 * min(s, t) ** 2 - max(2 * s + 2 * t - 1, 0) ** 2 / 2})
    recovered_area_mean = math.fsum(areas) / samples
    recovered_area_variance = math.fsum((area - recovered_area_mean) ** 2 for area in areas) / samples
    return summary, {"samples": samples,
                     "full_atom_at_t_one_third_empirical": full_one_third / samples,
                     "full_atom_at_t_one_third_exact": 1 + math.log(2 / 3),
                     "covariances": covariances,
                     "residual_mass_bound_per_sample": 1e-14,
                     "observed_max_residual_mass": residual_max,
                     "recovered_information_area": {
                         "empirical_mean": recovered_area_mean,
                         "theoretical_mean": 0.25,
                         "empirical_variance": recovered_area_variance,
                         "theoretical_variance": 1 / 96,
                         "identity": "integral_0^(1/2) F(t) dt = (1-sum(V_j^2))/2"},
                     "unrecovered_information_area": {
                         "empirical_mean": 0.5 - recovered_area_mean,
                         "theoretical_mean": 0.25,
                         "empirical_variance": recovered_area_variance,
                         "theoretical_variance": 1 / 96,
                         "identity": "integral_0^(1/2) (1-F(t)) dt = sum(V_j^2)/2"},
                     "area_residual_truncation_error_bound_in_exact_arithmetic": 5e-29,
                     "numerical_note": "The residual upper bound uses outward rounding for the sampled dyadic breaks; the area bound concerns residual truncation only, excluding floating-point rounding errors in computed moments.",
                     "note": "Monte Carlo illustration, not a proof or prime-law convergence-rate estimate."}, one_third_values, example_partitions


def save_figure(fig, root: Path, name: str) -> None:
    for extension in ("pdf", "svg", "png"):
        fig.savefig(root / f"{name}.{extension}", dpi=200,
                    bbox_inches="tight", facecolor="white")
    plt.close(fig)


def make_figures(root: Path, one_third_values: list[float],
                 example_partitions: list[list[float]], prime_summary: list[dict],
                 prime_limit: int) -> None:
    root.mkdir(parents=True, exist_ok=True)
    navy, teal, orange, light = "#19354A", "#087F8C", "#D68B38", "#E9EFF2"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "axes.labelcolor": navy, "text.color": navy,
                         "axes.edgecolor": "#9AACB5", "xtick.color": navy,
                         "ytick.color": navy, "axes.spines.top": False,
                         "axes.spines.right": False, "grid.color": "#D8E1E6",
                         "grid.linewidth": 0.6, "pdf.fonttype": 42,
                         "svg.fonttype": "none"})

    sample = np.asarray(one_third_values)
    fig, axes = plt.subplots(1, 2, figsize=(9.2, 3.4), gridspec_kw={"width_ratios": [1, 1.45]})
    continuous = sample[sample < 0.999999]
    bins = np.linspace(0, 1 / 3, 32)
    hist, edges = np.histogram(continuous, bins=bins)
    widths = np.diff(edges)
    axes[0].bar(edges[:-1], hist / (len(sample) * widths), width=widths,
                align="edge", color=teal, alpha=0.32, edgecolor="none", label="GEM simulation")
    r = np.linspace(0, 1 / 3, 400)
    axes[0].plot(r, 1 / (1 - r), color=navy, linewidth=2, label=r"Exact density $1/(1-r)$")
    axes[0].set(xlabel="Information fraction r", ylabel="Unconditional density",
                xlim=(0, 1 / 3), ylim=(0, 1.75))
    axes[0].set_title("Continuous component", loc="left", fontweight="bold")
    axes[0].legend(fontsize=8, frameon=False, loc="upper left")
    axes[0].grid(axis="y", alpha=0.6)

    r = np.linspace(0, 1, 1501)
    cdf = np.where(r < 1 / 3, -np.log1p(-np.minimum(r, 1 / 3)), -math.log(2 / 3))
    cdf[-1] = 1
    sorted_values = np.sort(sample)
    empirical = np.searchsorted(sorted_values, r, side="right") / len(sample)
    # Numerically sum-to-one can differ by ulps; close the exact atom endpoint.
    empirical[-1] = 1
    axes[1].axvspan(1 / 3, 1, color=light, zorder=0)
    axes[1].plot(r, cdf, color=navy, linewidth=2.2, label="Exact limiting CDF")
    axes[1].plot(r, empirical, color=teal, linestyle="--", linewidth=1.5,
                 label=f"{len(sample):,} GEM samples")
    axes[1].vlines(1, -math.log(2 / 3), 1, color=orange, linewidth=2.4)
    axes[1].scatter([1], [1], color=orange, s=24, zorder=5)
    axes[1].text(0.69, 0.2, "No probability\nin this interval", ha="center", fontsize=9)
    axes[1].text(0.68, 0.80, "Atom at r = 1\n59.453489%", ha="center", color=orange, fontsize=10)
    axes[1].set(xlabel="Information fraction r", ylabel="Cumulative probability",
                xlim=(0, 1.025), ylim=(0, 1.035))
    axes[1].set_title(r"Full law at query exponent $t=1/3$", loc="left", fontweight="bold")
    axes[1].legend(fontsize=8, frameon=False, loc="upper left")
    axes[1].grid(axis="y", alpha=0.6)
    fig.tight_layout(w_pad=2)
    save_figure(fig, root, "gap_distribution")

    fig, ax = plt.subplots(figsize=(8.1, 4.2))
    colors = ["#7296AB", "#669A87", "#B29F72", "#A7B4B9", "#9B859B", "#73B1B5"]
    for i, (parts, color) in enumerate(zip(example_partitions, colors)):
        parts = sorted(parts)
        jump_times = [0.0] + [v / 2 for v in parts] + [0.5]
        masses = [0.0] + list(np.cumsum(parts)) + [1.0]
        ax.step(jump_times, masses, where="post", color=color, alpha=0.9, linewidth=1.2,
                label="Six sampled recovery curves" if i == 0 else None)
    t = np.linspace(0, 0.5, 301)
    ax.plot(t, 2 * t, color=navy, linewidth=2.5, label=r"Exact mean $\mathbb{E}F(t)=2t$")
    ax.set(xlabel="Generic query exponent t", ylabel="Optimal information fraction in the limit",
           xlim=(0, 0.5), ylim=(0, 1.025))
    ax.set_title("A random staircase, with a linear mean", loc="left", fontweight="bold")
    ax.grid(alpha=0.6)
    ax.legend(frameon=False, fontsize=9, loc="upper left")
    fig.tight_layout()
    save_figure(fig, root, "information_profiles")

    fig, ax = plt.subplots(figsize=(7.5, 3.7))
    ts = np.array([row["t"] for row in prime_summary])
    vals = np.array([row["mean"] for row in prime_summary])
    ax.plot(ts, 2 * ts, color=navy, linewidth=2, label="Limiting arithmetic mean 2t")
    ax.plot(ts, vals, color=teal, marker="o", linewidth=1.6,
            label=f"Prime predecessors, p ≤ {prime_limit:,}")
    ax.fill_between(ts, 2 * ts, vals, color=teal, alpha=0.10)
    ax.set(xlabel="Threshold parameter t", ylabel="Mean smooth-factor logarithmic mass",
           xlim=(0.08, 0.47), ylim=(0.12, 1))
    ax.set_title("Finite arithmetic sample", loc="left", fontweight="bold")
    ax.text(0.03, 0.95, "Arithmetic profiles only; not computed optimal information.\nNo prime-limit convergence rate is asserted.",
            transform=ax.transAxes, va="top", fontsize=8.5,
            bbox={"boxstyle": "round,pad=0.4", "facecolor": "white", "edgecolor": "none", "alpha": 0.94})
    ax.grid(alpha=0.6)
    ax.legend(frameon=False, fontsize=8.5, loc="lower right")
    fig.tight_layout()
    save_figure(fig, root, "finite_prime_profiles")


def write_csv(path: Path, rows: list[dict]) -> None:
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main() -> None:
    parser = argparse.ArgumentParser()
    deliverable_root = Path(__file__).resolve().parent.parent
    parser.add_argument("--output", type=Path, default=deliverable_root / "data")
    parser.add_argument("--figures", type=Path, default=deliverable_root / "figures")
    parser.add_argument("--prime-limit", type=int, default=1000000)
    parser.add_argument("--samples", type=int, default=200000)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    grid = [0.10, 0.20, 0.25, 1 / 3, 0.40, 0.45]
    checks = exact_checks()
    prime_summary, prime_distribution = arithmetic_profiles(args.prime_limit, grid)
    pd_summary, pd_details, one_third_values, examples = pd_checks(args.samples, grid)
    write_csv(args.output / "prime_profiles.csv", prime_summary)
    write_csv(args.output / "prime_gap_samples.csv", prime_distribution)
    write_csv(args.output / "pd_moments.csv", pd_summary)
    write_csv(args.output / "pd_covariances.csv", pd_details["covariances"])
    make_figures(args.figures, one_third_values, examples, prime_summary, args.prime_limit)
    record = {"exact_checks": checks, "prime_limit": args.prime_limit,
              "pd_checks": pd_details,
              "model_note": "Prime profiles are arithmetic staircases, not computed optimal information values."}
    (args.output / "validation.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"exact_checks": checks, "prime_profiles": prime_summary,
                      "pd_moments": pd_summary,
                      "atom_at_one_third": pd_details["full_atom_at_t_one_third_empirical"]}, indent=2))


if __name__ == "__main__":
    main()
