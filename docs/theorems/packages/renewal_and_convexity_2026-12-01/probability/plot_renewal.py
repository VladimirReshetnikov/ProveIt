#!/usr/bin/env python3
"""Plot analytic formulas from the manuscript; no empirical F values are used."""

from pathlib import Path
import argparse
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def save(fig, directory, name):
    for extension in ("pdf", "png"):
        fig.savefig(directory / f"{name}.{extension}", dpi=180, bbox_inches="tight")
    plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).resolve().parent / "figures")
    directory = parser.parse_args().output
    directory.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({"font.size": 11, "axes.spines.top": False,
                         "axes.spines.right": False, "figure.facecolor": "white"})
    laws = [(0.5, "Two-divisor relation: a = 1/2", "#245b8a"),
            (0.375, "Four-divisor relation: a = 3/8", "#ad5136")]
    q_values = [4 * j / 400 for j in range(401)]
    fig, ax = plt.subplots(figsize=(7.2, 4.5))
    for a, label, color in laws:
        ax.plot(q_values, [1 - a ** q for q in q_values], color=color, lw=2.4, label=label)
    ax.set(xlabel=r"Positive moment order $q$", ylabel=r"Decay exponent $1-a^q$",
           title="Exact positive-moment spectrum", xlim=(0, 4), ylim=(0, 1.02))
    ax.grid(alpha=0.2)
    ax.legend(frameon=False, loc="lower right")
    fig.text(0.125, -0.025, r"Analytic curves: $-\lim_{t\to\infty}t^{-1}\log\mathbb{E}[F(t)^q]=1-a^q$. No simulation.", fontsize=9)
    save(fig, directory, "moment_spectrum")

    fig, ax = plt.subplots(figsize=(7.2, 4.5))
    for a, label, color in laws:
        h = -math.log(a)
        x_values = [h * (0.001 + 0.999 * j / 400) for j in range(401)]
        rates = [1 - x / h + (x / h) * math.log(x / h) for x in x_values]
        ax.plot(x_values, rates, color=color, lw=2.4, label=label)
        ax.plot([h], [0], marker="o", color=color, ms=5)
    ax.set(xlabel=r"Mass decay rate $x$, with $0<x<h$", ylabel=r"Large-mass rate $I(x/h)$",
           title="Large deviations toward larger conditional masses", xlim=(0, 1), ylim=(0, 1.02))
    ax.grid(alpha=0.2)
    ax.legend(frameon=False, loc="upper right")
    fig.text(0.125, -0.025, r"Analytic curves: $-\lim_{t\to\infty}t^{-1}\log\mathbb{P}(F(t)\geq e^{-xt})=1-x/h+(x/h)\log(x/h)$.", fontsize=9)
    save(fig, directory, "large_mass_rate")
    print(f"Saved four analytic figure files in {directory}")


if __name__ == "__main__":
    main()
