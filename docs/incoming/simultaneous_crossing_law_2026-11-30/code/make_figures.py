"""Generate the exact weighted-exponent curves appearing in paper.tex.

Requires numpy and matplotlib. No simulation data are used.
"""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]


def profile(theta, a, b):
    theta = np.asarray(theta)
    large, small = max(a, b), min(a, b)
    if large == 0:
        return np.zeros_like(theta, dtype=float)
    imbalance = np.abs(2 * theta - 1)
    curved = np.sqrt(2 * (a * a + b * b) *
                     (theta * theta + (1 - theta) ** 2))
    return np.where(imbalance <= small / large,
                    curved, large + small * imbalance)


def main():
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 10,
        "axes.spines.top": False, "axes.spines.right": False,
        "axes.labelcolor": "#18324A", "text.color": "#18324A",
        "axes.edgecolor": "#8999A5", "xtick.color": "#4A5963",
        "ytick.color": "#4A5963", "pdf.fonttype": 42,
    })
    theta = np.linspace(0, 1, 801)
    fig, axes = plt.subplots(1, 2, figsize=(10, 3.55), layout="constrained")
    specs = [(1, 1, "Equal alphabets", (1.3, 2.08)),
             (2, 1, "Unequal alphabets", (2.1, 3.08))]
    for ax, (a, b, title, ylim) in zip(axes, specs):
        ax.plot(theta, profile(theta, a, b), color="#007C83", lw=2.6)
        ax.set(xlim=(0, 1), ylim=ylim, xlabel=r"Rank weight $\theta$",
               ylabel=r"Exponent $L_\theta(a,b)$",
               title=title + rf"  ($a={a},\ b={b}$)")
        ax.grid(axis="y", alpha=0.20)
        ax.set_xticks([0, .25, .5, .75, 1])
        center = np.sqrt(a * a + b * b)
        ax.scatter([.5], [center], s=28, color="#18324A", zorder=3)
        ax.annotate(rf"$\sqrt{{{a*a+b*b}}}$", (.5, center),
                    xytext=(0, 13), textcoords="offset points",
                    ha="center", fontsize=11)
        if a != b:
            lo, hi = (a - b) / (2*a), (a + b) / (2*a)
            for boundary in [lo, hi]:
                ax.axvline(boundary, lw=1, color="#8999A5", ls="--")
            ax.text(.08, 2.98, "linear", fontsize=9, ha="center")
            ax.text(.5, 2.88, "curved", fontsize=9, ha="center")
            ax.text(.92, 2.98, "linear", fontsize=9, ha="center")
    out = ROOT / "figures"
    out.mkdir(exist_ok=True)
    fig.savefig(out / "weighted_profile.pdf", metadata={
        "Title": "Exact weighted crossing exponent", "Author": "Research synthesis"})
    fig.savefig(out / "weighted_profile.png", dpi=200)
    plt.close(fig)
    print("Generated figures/weighted_profile.pdf and .png")


if __name__ == "__main__":
    main()
