"""Render the equal-length asymptotic tradeoffs in the paper with Matplotlib."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import MultipleLocator


def main():
    fig, ax = plt.subplots(figsize=(6.48, 1.95))
    small = 437 / 18437
    broad = 43 / 543
    end = 0.085

    def curve(right, slope, **style):
        ax.plot([0, right], [2, 2 - slope * right], **style)

    # The fixed-alphabet CPM curve coincides with the classical construction
    # throughout the latter's range. Its continuation is shown with dots.
    curve(end, 0.5, color="#8c5432", linewidth=1.6, linestyle="--",
          label="CPM, arbitrary alphabet")
    curve(end, 1, color="#62707c", linewidth=1.5, linestyle=":",
          label="CPM, constant alphabet")
    curve(broad, 1, color="#477fab", linewidth=1.85,
          label="Classical construction, arbitrary")
    curve(small, 500 / 437, color="#005b5f", linewidth=2.5,
          label="Compressed prefixes, arbitrary")
    for right, slope, color in ((broad, 1, "#477fab"), (small, 500 / 437, "#005b5f")):
        ax.scatter([right], [2 - slope * right], color=color, s=17, zorder=4)

    ax.set_xlim(-0.001, 0.086)
    ax.set_ylim(1.913, 2.003)
    ax.xaxis.set_major_locator(MultipleLocator(0.02))
    ax.yaxis.set_major_locator(MultipleLocator(0.02))
    ax.set_xlabel(r"Query exponent $\eta$ in $x=n^\eta$", fontsize=8)
    ax.set_ylabel("Build exponent", fontsize=8)
    ax.tick_params(labelsize=7, color="#71808a", length=2.5)
    for spine in ("top", "right"):
        ax.spines[spine].set_visible(False)
    for spine in ("bottom", "left"):
        ax.spines[spine].set_color("#71808a")
    ax.grid(axis="y", color="#dfe5e8", linewidth=0.6)
    ax.legend(loc="center left", bbox_to_anchor=(1.025, 0.50),
              handlelength=1.7, labelspacing=0.95, frameon=False, fontsize=7.4)
    fig.subplots_adjust(left=0.105, bottom=0.23, right=0.62, top=0.95)
    fig.savefig(Path(__file__).with_name("tradeoff.pdf"),
                metadata={"Title": "Substring Hamming oracle exponent comparison",
                          "Creator": "plot_tradeoff.py", "CreationDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
