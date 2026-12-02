#!/usr/bin/env python3
"""Draw the exact two-U-turn routing schematic in the accompanying paper.

Requires matplotlib. Run from any directory with Python 3. The PDF and PNG
are written to ../figures relative to this file. This is a schematic of one
local routing state, not a numerical experiment or a runtime benchmark.
"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyArrowPatch
from matplotlib.lines import Line2D


INK = "#193D5B"
BLUE = "#176BA0"
GOLD = "#E8B765"
PALE_GOLD = "#FFF0D4"
GRAY = "#8996A3"
LIGHT = "#E4E9ED"


def node(ax, position, label, protected=False):
    ax.add_patch(Circle(position, 0.13, facecolor=PALE_GOLD if protected else "white",
                        edgecolor=GOLD if protected else INK, linewidth=1.65, zorder=5))
    ax.text(*position, label, ha="center", va="center", fontsize=12,
            color=INK, zorder=6)


def directed(ax, start, end, rad, label, label_position):
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle="-|>", mutation_scale=12,
                                connectionstyle=f"arc3,rad={rad}", shrinkA=10,
                                shrinkB=10, linewidth=1.65, color=BLUE, zorder=3))
    ax.text(*label_position, label, color=BLUE, ha="center", va="center", fontsize=10)


def loop(ax, x, label):
    # The two blue stubs meet the same retained core vertex. The curved arc
    # therefore records a return pairing, rather than a link to the other end.
    ax.add_patch(FancyArrowPatch((x - 0.105, 0.07), (x + 0.105, 0.07),
                                arrowstyle="-|>", mutation_scale=12,
                                connectionstyle="arc3,rad=-3.4", shrinkA=0,
                                shrinkB=0, linewidth=1.8, color=BLUE, zorder=3))
    ax.text(x, 0.70, label, ha="center", va="center", fontsize=10.5, color=BLUE)


def main():
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                         "pdf.fonttype": 42, "ps.fonttype": 42,
                         "mathtext.fontset": "dejavusans"})
    fig = plt.figure(figsize=(10.2, 4.6), facecolor="white")
    fig.text(0.055, 0.935, "Corridor compression must preserve routing",
             fontsize=17, fontweight="bold", color=INK)
    fig.text(0.055, 0.875,
             "One local state: two blue returns, with no blue cycle wholly inside the piece",
             fontsize=10.7, color="#4F6475")

    ax1 = fig.add_axes([0.055, 0.30, 0.405, 0.49])
    ax2 = fig.add_axes([0.565, 0.30, 0.38, 0.49])
    for ax in (ax1, ax2):
        ax.set_xlim(-0.3, 3.3)
        ax.set_ylim(-0.92, 1.02)
        ax.set_aspect("equal")
        ax.axis("off")
    ax1.text(-0.25, 0.93, "A  Original corridor", color=INK, fontsize=11.5,
             fontweight="bold", ha="left")
    ax2.text(-0.25, 0.93, "B  Retained routing state", color=INK, fontsize=11.5,
             fontweight="bold", ha="left")

    a, x, y, b = (0, 0), (1, 0), (2, 0), (3, 0)
    ax1.plot([1.13, 1.87], [0, 0], linestyle=(0, (3, 3)), color=GRAY, linewidth=1.6)
    ax1.text(1.5, 0.17, "unused", ha="center", color=GRAY, fontsize=9)
    directed(ax1, a, x, -0.40, r"$S_{ax}$", (0.5, 0.36))
    directed(ax1, x, a, -0.40, r"$S_{xa}$", (0.5, -0.36))
    directed(ax1, y, b, -0.40, r"$S_{yb}$", (2.5, 0.36))
    directed(ax1, b, y, -0.40, r"$S_{by}$", (2.5, -0.36))
    for pos, label, retained in [(a, "$a$", True), (x, "$x$", False),
                                  (y, "$y$", False), (b, "$b$", True)]:
        node(ax1, pos, label, retained)
    ax1.text(1.5, -0.70, r"Eliminate $x,y$; retain both boundary pairings.",
             ha="center", color="#4F6475", fontsize=9.7)

    # Two loops encode distinct return pairings; an ordinary edge cannot
    # express this state. Each core closure contributes its own minus sign.
    node(ax2, (0.55, 0), "$a$", True)
    node(ax2, (2.45, 0), "$b$", True)
    loop(ax2, 0.55, r"$a\longrightarrow a$")
    loop(ax2, 2.45, r"$b\longrightarrow b$")
    ax2.text(1.5, -0.42, r"$w=S_{ax}S_{xa}S_{yb}S_{by}$",
             color=INK, ha="center", fontsize=12)
    ax2.text(1.5, -0.70, r"After core closure: $(-1)^2 w=+w$.",
             color="#4F6475", ha="center", fontsize=9.7)

    bridge = fig.add_axes([0.475, 0.42, 0.065, 0.18])
    bridge.axis("off")
    bridge.annotate("", xy=(0.94, 0.5), xytext=(0.02, 0.5),
                    arrowprops={"arrowstyle": "-|>", "mutation_scale": 15,
                                "lw": 1.4, "color": GRAY})

    fig.lines.append(Line2D([0.055, 0.945], [0.235, 0.235], transform=fig.transFigure,
                            color=LIGHT, linewidth=1))
    legend = [Line2D([], [], marker="o", markersize=7, linestyle="none",
                     markerfacecolor=PALE_GOLD, markeredgecolor=GOLD,
                     label="retained core endpoint"),
              Line2D([], [], marker="o", markersize=7, linestyle="none",
                     markerfacecolor="white", markeredgecolor=INK,
                     label="eliminated internal vertex"),
              Line2D([], [], color=BLUE, linewidth=1.8, label="selected directed blue arc")]
    fig.legend(handles=legend, loc="lower left", bbox_to_anchor=(0.052, 0.135),
               frameon=False, ncol=3, columnspacing=2.0, handletextpad=0.6,
               fontsize=9.3, labelcolor="#4F6475")
    fig.text(0.055, 0.082,
             "The endpoints shown are not the distinguished red root. Vertex weights are applied when the states are glued.",
             fontsize=9.1, color="#4F6475")
    fig.text(0.055, 0.042,
             "Exact schematic of a local routing state; no runtime or numerical approximation is depicted.",
             fontsize=8.8, color=GRAY)

    output = Path(__file__).resolve().parent.parent / "figures"
    output.mkdir(parents=True, exist_ok=True)
    pdf = output / "routing_kernel.pdf"
    png = output / "routing_kernel.png"
    fig.savefig(pdf, bbox_inches="tight", pad_inches=0.06,
                metadata={"Title": "Corridor compression preserves blue return pairings",
                          "Author": "AI-assisted research for Vladimir Reshetnikov"})
    fig.savefig(png, dpi=220, bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)
    print(pdf)
    print(png)


if __name__ == "__main__":
    main()
