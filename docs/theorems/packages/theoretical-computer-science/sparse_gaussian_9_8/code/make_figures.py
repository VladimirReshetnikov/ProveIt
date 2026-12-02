#!/usr/bin/env python3
"""Recreate the exact small construction figure, without generated imagery."""
from pathlib import Path
import math

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
import numpy as np

from networks import build_network


def main():
    dest = Path(__file__).resolve().parents[1] / "figures"
    dest.mkdir(parents=True, exist_ok=True)
    net = build_network(2)
    base = {("A", 0): np.array([-1.75, 0.55]), ("A", 1): np.array([-1.75, -1.05]),
            ("B", 0): np.array([-0.78, 2.10]), ("B", 1): np.array([0.78, 2.10]),
            ("C", 0): np.array([1.75, 0.55]), ("C", 1): np.array([1.75, -1.05])}
    centers = {a: (base[a, 0] + base[a, 1]) / 2 for a in "ABC"}
    colors = {"AB": "#2876ad", "BC": "#c78a21", "CA": "#a44c7c", "tree": "#64717d"}
    fig, axes = plt.subplots(1, 2, figsize=(10.8, 5.25), gridspec_kw={"width_ratios": [0.85, 1.15]})
    fig.patch.set_facecolor("white")
    for ax in axes:
        ax.set_aspect("equal")
        ax.axis("off")
        ax.set_xlim(-2.55, 2.55)
        ax.set_ylim(-1.72, 2.75)

    ax = axes[0]
    for a, b, role in (("A", "B", "AB"), ("B", "C", "BC"), ("C", "A", "CA")):
        for i in range(2):
            for j in range(2):
                u, v = base[a, i], base[b, j]
                ax.plot([u[0], v[0]], [u[1], v[1]], color=colors[role], lw=1.3, alpha=0.68, zorder=1)
    for (a, i), xy in base.items():
        ax.scatter(*xy, s=380, color="#203f58", edgecolor="white", lw=1.4, zorder=3)
        ax.text(*xy, f"${a}_{{{i+1}}}$", ha="center", va="center", fontsize=11, color="white", zorder=4)
    ax.set_title("Complete tripartite base", fontsize=13, color="#203f58", pad=16)
    ax.text(0, -1.58, "6 vertices  •  12 edges  •  degree 4", ha="center", fontsize=10, color="#46545e")

    pos = {}
    for idx, label in enumerate(net["nodes"]):
        if label[0] == "hub":
            _, a, i = label
            pos[idx] = base[a, i]
        else:
            _, a, i, b, prefix = label
            origin = base[a, i]
            direction = centers[b] - origin
            direction = direction / np.linalg.norm(direction)
            perpendicular = np.array([-direction[1], direction[0]])
            if prefix == "":
                pos[idx] = origin + 0.28 * direction
            else:
                sign = -1 if prefix == "0" else 1
                pos[idx] = origin + 0.56 * direction + sign * 0.14 * perpendicular
    ax = axes[1]
    for u, v, role, _, _ in net["edges"]:
        p, q = pos[u], pos[v]
        ax.plot([p[0], q[0]], [p[1], q[1]], color=colors[role],
                lw=1.35 if role == "tree" else 0.85,
                alpha=0.95 if role == "tree" else 0.62, zorder=1 if role != "tree" else 2)
    for idx, xy in pos.items():
        is_hub = net["nodes"][idx][0] == "hub"
        ax.scatter(*xy, s=58 if is_hub else 17,
                   color="#203f58" if is_hub else "white", edgecolor="#64717d", lw=0.9, zorder=4)
    for (a, i), root in net["roots"].items():
        xy = pos[root]
        away = xy - np.array([0, 0.6])
        away = away / np.linalg.norm(away)
        xy = xy + 0.22 * away
        ax.text(*xy, f"${a}_{{{i+1}}}$", ha="center", va="center", fontsize=10, color="#203f58")
    ax.set_title("Incidence-tree graph $J_2$", fontsize=13, color="#203f58", pad=16)
    ax.text(0, -1.58, "42 vertices  •  48 edges  •  maximum degree 3", ha="center", fontsize=10, color="#46545e")
    handles = [Line2D([0], [0], color=colors[r], lw=2, label=label)
               for r, label in (("AB", "$AB$: matrix $X$"), ("BC", "$BC$: matrix $Y$"),
                                ("CA", "$AC$: probes $Z$"), ("tree", "Incidence trees"))]
    fig.legend(handles=handles, loc="lower center", ncol=4, frameon=False, fontsize=9, bbox_to_anchor=(0.5, 0.01))
    fig.subplots_adjust(left=0.015, right=0.985, top=0.9, bottom=0.12, wspace=0.08)
    fig.savefig(dest / "construction.pdf", bbox_inches="tight")
    fig.savefig(dest / "construction.png", dpi=180, bbox_inches="tight")
    plt.close(fig)
    print(dest / "construction.pdf")


if __name__ == "__main__":
    main()
