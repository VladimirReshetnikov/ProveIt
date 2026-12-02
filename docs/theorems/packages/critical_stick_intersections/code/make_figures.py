#!/usr/bin/env python3
"""Generate standalone vector/raster scientific figures from recorded data."""

import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
FIGURES = ROOT / "figures"
DATA = ROOT / "data"

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "axes.titlesize": 11, "axes.labelsize": 10,
    "xtick.labelsize": 9, "ytick.labelsize": 9,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.edgecolor": "#526174", "axes.labelcolor": "#172637",
    "text.color": "#172637", "xtick.color": "#344456", "ytick.color": "#344456",
    "grid.color": "#dce3eb", "grid.linewidth": 0.65,
    "pdf.fonttype": 42, "ps.fonttype": 42,
    "savefig.facecolor": "white", "figure.facecolor": "white",
})


def save_figure(figure, name):
    FIGURES.mkdir(parents=True, exist_ok=True)
    for extension in ("pdf", "png"):
        figure.savefig(FIGURES / f"{name}.{extension}",
                       dpi=240, bbox_inches="tight", pad_inches=0.12)
    plt.close(figure)


def phase_dimension():
    colors = {2: "#007f86", 3: "#5354a4", 4: "#b04f20"}
    figure, axis = plt.subplots(figsize=(7.3, 4.3))
    figure.subplots_adjust(left=0.105, right=0.985, top=0.82, bottom=0.24)
    axis.set_axisbelow(True)
    axis.grid(axis="y")
    axis.axhline(0, color="#526174", linewidth=1.0)
    for k in (2, 3, 4):
        theta_c = (k - 1) / (k * math.log(2))
        x = np.linspace(theta_c, 1.5, 501)
        dimension = np.maximum(0.0, k * np.minimum(1.0, x * math.log(2)) - k + 1)
        axis.plot(x, dimension, color=colors[k], linewidth=2.3,
                  label=fr"$k={k}$,  $\theta_c={theta_c:.4f}$")
        axis.scatter([theta_c], [0], s=45, color=colors[k], zorder=5,
                     edgecolor="white", linewidth=0.8)
    saturation = 1 / math.log(2)
    axis.axvline(saturation, color="#8896a8", linestyle=(0, (3, 3)), linewidth=0.8)
    axis.text(saturation - 0.012, 0.47, r"$\theta=1/\log 2$",
              rotation=90, ha="right", va="center", color="#667489", fontsize=9)
    axis.set(xlim=(0.4, 1.5), ylim=(-0.055, 1.045),
             xlabel=r"Common stick parameter $\theta$",
             ylabel="Hausdorff dimension of the intersection")
    axis.set_yticks(np.linspace(0, 1, 6))
    axis.legend(loc="upper left", frameon=False, fontsize=9.5, handlelength=2.5)
    figure.text(0.105, 0.96, "The exact critical boundary", fontsize=15, weight="bold")
    figure.text(0.105, 0.895,
                r"Binary alphabet $A=\{0,1\}$; $k$ independent sets with equal parameters",
                fontsize=10, color="#526174")
    figure.text(0.105, 0.025,
                "Filled circles mark criticality: the intersection still consists only of {0, 1}.\n"
                "The curves show positive dimension above the corresponding critical parameter.",
                fontsize=8.6, color="#526174", linespacing=1.45)
    save_figure(figure, "phase_dimension")


def ewens_experiment():
    record = json.loads((DATA / "ewens_verification.json").read_text())
    experiment = record["experiment"]
    rows = experiment["rows"]
    n = np.asarray([row["n"] for row in rows], dtype=float)
    probability = np.asarray([row["empirical_probability"] for row in rows])
    error = 1.96 * np.asarray([row["binomial_standard_error"] for row in rows])
    scale = np.sqrt(np.log(n))
    figure, axes = plt.subplots(1, 2, figsize=(8.0, 3.9))
    figure.subplots_adjust(left=0.085, right=0.985, top=0.77, bottom=0.23, wspace=0.33)
    panels = [
        (axes[0], probability, error, "#007f86", "A   Common-size probability",
         r"Estimated probability $\widehat p_n$"),
        (axes[1], probability * scale, error * scale, "#5354a4", "B   Rescaled probability",
         r"$\widehat p_n\sqrt{\log n}$"),
    ]
    for axis, values, errors, color, title, ylabel in panels:
        axis.errorbar(n, values, yerr=errors, fmt="o-", markersize=4.6,
                      color=color, linewidth=1.25, elinewidth=1.0,
                      capsize=3.0, capthick=1.0)
        axis.set_xscale("log")
        axis.set_xticks(n)
        axis.set_xticklabels([fr"$10^{int(round(math.log10(x)))}$" for x in n])
        axis.minorticks_off()
        axis.set_xlabel("Permutation size n")
        axis.set_ylabel(ylabel)
        axis.set_title(title, loc="left", pad=11, fontsize=10.5, weight="bold")
        axis.grid(axis="y")
        axis.set_axisbelow(True)
        axis.margins(x=0.06)
    axes[0].set_ylim(0.16, 0.415)
    axes[1].set_ylim(0.66, 0.89)
    figure.text(0.085, 0.96, "Critical Ewens permutations: a finite experiment",
                fontsize=14, weight="bold")
    figure.text(0.085, 0.885,
                r"Two samples; $\theta=1/(2\log 2)$; common sizes in $[0.1n,0.9n]$; "
                f"{rows[0]['trials']:,} trials at each size",
                fontsize=9.5, color="#526174")
    figure.text(0.085, 0.045,
                "Monte Carlo illustration. Error bars: approximate 95% binomial intervals.\n"
                "Connecting segments guide the eye; no asymptotic constant or lower bound is fitted or claimed.",
                fontsize=8.5, color="#526174", linespacing=1.45)
    save_figure(figure, "ewens_critical_experiment")


if __name__ == "__main__":
    phase_dimension()
    ewens_experiment()
    print(json.dumps({"figures": [str(FIGURES / f"{name}.{ext}")
                                 for name in ("phase_dimension", "ewens_critical_experiment")
                                 for ext in ("pdf", "png")]}, indent=2))
