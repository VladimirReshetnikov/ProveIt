#!/usr/bin/env python3
"""Reproduce the paper's three figures and the numeric data behind them."""
from __future__ import annotations

import csv
import json
from math import log
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.stats import norm
from verify import ROOT, binary_logs, crossover

FIG = ROOT / "figures"
DATA = ROOT / "data"
FIG.mkdir(parents=True, exist_ok=True)
DATA.mkdir(parents=True, exist_ok=True)
plt.rcParams.update({"font.size": 10, "axes.spines.top": False,
                     "axes.spines.right": False, "font.family": "DejaVu Sans",
                     "savefig.bbox": "tight", "pdf.fonttype": 42})


def write_csv(name, rows):
    with (DATA / name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def save(fig, name):
    fig.savefig(FIG / (name + ".pdf"))
    fig.savefig(FIG / (name + ".png"), dpi=180)
    plt.close(fig)


def central_collapse():
    p = 0.9
    x1, x2 = -log(p), -log(1 - p)
    H = p * x1 + (1 - p) * x2
    V = p * (x1 - H) ** 2 + (1 - p) * (x2 - H) ** 2
    fig, ax = plt.subplots(figsize=(7.0, 4.5))
    rows = []
    statistics = []
    colors = ["#82b0d2", "#3178a3", "#124559"]
    for power, color in zip((16, 64, 256), colors):
        n = 2 ** power
        L = log(n)
        center = L / H
        width = np.sqrt(V * L / H ** 3)
        times = np.arange(max(1, int(np.floor(center - 3 * width))),
                          int(np.ceil(center + 3 * width)) + 1)
        xs, ys, errs = [], [], []
        for t in times:
            z = (t - center) / width
            eta = np.exp(binary_logs(n, p, int(t))[0])
            gaussian = norm.cdf(-z)
            rows.append({"log2_n": power, "p": p, "t": int(t), "z": z,
                         "eta": eta, "normal_profile": gaussian,
                         "absolute_error": abs(eta - gaussian)})
            xs.append(z); ys.append(eta); errs.append(abs(eta - gaussian))
        ax.plot(xs, ys, color=color, lw=1.8, label=rf"$n=2^{{{power}}}$")
        statistics.append({"log2_n": power, "maximum_error_on_plotted_grid": max(errs)})
    z = np.linspace(-3.2, 3.2, 500)
    ax.plot(z, norm.cdf(-z), color="#b54a3c", lw=1.7, ls="--", label=r"$\Phi(-z)$")
    ax.set(xlim=(-3.15, 3.15), ylim=(-0.02, 1.02),
           xlabel=r"$z=(t-\log n/H)/\sqrt{V\log n/H^3}$",
           ylabel="Sharp entropy contraction ratio",
           title="Biased donors: the normal transition profile")
    ax.grid(alpha=0.18)
    ax.legend(frameon=False)
    fig.tight_layout()
    save(fig, "central_collapse")
    write_csv("central_collapse.csv", rows)
    return statistics


def binary_rate(a, p):
    x1, x2 = -log(p), -log(1 - p)
    r = (a - x1) / (x2 - x1)
    r = min(1.0, max(0.0, r))
    answer = 0.0
    if r:
        answer += r * log(r / (1 - p))
    if r < 1:
        answer += (1 - r) * log((1 - r) / p)
    return answer


def five_regimes():
    p, n = 0.9, 2 ** 256
    L = log(n)
    x1, x2 = -log(p), -log(1 - p)
    H = p * x1 + (1 - p) * x2
    A = (x1 + x2) / 2
    r2 = p * p + (1 - p) ** 2
    H2 = -log(r2)
    B = (p * p * x1 + (1 - p) ** 2 * x2) / r2
    cA, cH, cB = 1 / A, 1 / H, 1 / B
    times = np.unique(np.round(np.linspace(0.15 * L, 10.2 * L, 650)).astype(int))
    rows = []
    early_x, early_y, early_theory = [], [], []
    late_x, late_y, late_theory = [], [], []
    for t in times:
        c, a = t / L, L / t
        leta, lgap = binary_logs(n, p, int(t))
        if a > H:
            rate = -lgap / L
            theory = (a - log(2)) / a if a >= A else binary_rate(a, p) / a
            phase = "support saturation" if a >= A else "early large deviation"
            early_x.append(c); early_y.append(rate); early_theory.append(theory)
        else:
            rate = -leta / L
            theory = (H2 - a) / a if a <= B else binary_rate(a, p) / a
            phase = "collision saturation" if a <= B else "late large deviation"
            late_x.append(c); late_y.append(rate); late_theory.append(theory)
        rows.append({"p": p, "log2_n": 256, "t": int(t), "t_over_log_n": c,
                     "phase": phase, "log_eta": leta, "log_one_minus_eta": lgap,
                     "observed_rate_over_log_n": rate, "limiting_rate_over_log_n": theory})
    fig, ax = plt.subplots(figsize=(8.1, 4.5))
    ax.axvspan(0, cA, color="#dbe9ef", alpha=0.6)
    ax.axvspan(cB, 10.3, color="#f5e6dd", alpha=0.6)
    ax.plot(early_x, early_y, color="#246b88", lw=2, label=r"$-\log(1-\eta)/\log n$")
    ax.plot(late_x, late_y, color="#a45232", lw=2, label=r"$-\log\eta/\log n$")
    ax.plot(early_x, early_theory, color="#1e2633", lw=1.1, ls="--", label="Limiting rate")
    ax.plot(late_x, late_theory, color="#1e2633", lw=1.1, ls="--")
    for c, label in ((cA, r"$1/A$"), (cH, r"$1/H$"), (cB, r"$1/B$")):
        ax.axvline(c, color="#777777", lw=0.8, ls=":")
        ax.text(c, 0.985, label, transform=ax.get_xaxis_transform(),
                ha="center", va="top", fontsize=9,
                bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.75, "pad": 1})
    ax.text(cA / 2, 0.82, "Support", rotation=90, ha="center", color="#29475a")
    ax.text((cA + cH) / 2, 0.58, "Early large\ndeviation", ha="center", color="#29475a")
    ax.text((cH + cB) / 2, 0.58, "Late large\ndeviation", ha="center", color="#77412c")
    ax.text((cB + 10.2) / 2, 0.55, "Collisions", ha="center", color="#77412c")
    ax.annotate("Central transition", xy=(cH, 0.012), xytext=(cH + 0.9, 0.20),
                arrowprops={"arrowstyle": "->", "color": "#555555"}, fontsize=9)
    ax.set(xlim=(0.15, 10.2), ylim=(-0.025, 1.05),
           xlabel=r"$t/\log n$", ylabel="Logarithmic decay rate",
           title=r"Five regimes for $p=(0.9,0.1)$ and $n=2^{256}$")
    ax.legend(frameon=False, loc="upper center", ncol=3, fontsize=9,
              bbox_to_anchor=(0.53, 0.93))
    ax.grid(alpha=0.15)
    fig.tight_layout()
    save(fig, "five_regimes")
    write_csv("five_regimes.csv", rows)
    return {"A": A, "H": H, "B": B, "H2": H2,
            "support_threshold_t_over_log_n": cA,
            "entropy_threshold_t_over_log_n": cH,
            "collision_threshold_t_over_log_n": cB}


def near_uniform():
    fig, ax = plt.subplots(figsize=(7.0, 4.5))
    rows = []
    aa = np.linspace(-8, 5, 300)
    for v, color in zip((0.0, 1.0, 4.0), ("#315b75", "#a78332", "#b54a3c")):
        yy = [crossover(float(a), v) for a in aa]
        ax.plot(aa, yy, lw=2, color=color, label=rf"$v={v:g}$")
        rows += [{"a": a, "v": v, "profile": y} for a, y in zip(aa, yy)]
    ax.set(xlim=(-8, 5), ylim=(-0.02, 1.02), xlabel=r"$a=\log n-t\log m$",
           ylabel="Limiting entropy contraction ratio",
           title="Near-uniform donors: a continuous crossover")
    ax.text(-7.6, 0.83, r"$F(a,v)=\mathbb{E}\,f(e^{a+v/2+\sqrt{v}Z})$", fontsize=11)
    ax.text(-7.6, 0.74, "Greater bias variance delays decorrelation.", fontsize=9, color="#555555")
    ax.legend(frameon=False, loc="lower right")
    ax.grid(alpha=0.18)
    fig.tight_layout()
    save(fig, "near_uniform_crossover")
    write_csv("near_uniform_crossover.csv", rows)


def main():
    report = {"central_collapse": central_collapse(), "phase_parameters": five_regimes()}
    near_uniform()
    (DATA / "figure_summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
