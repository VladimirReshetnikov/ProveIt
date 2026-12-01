#!/usr/bin/env python3
"""Draw exact numerical-range geometry; no sampled range approximation."""
from pathlib import Path
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
matplotlib.rcParams["pdf.fonttype"] = 42
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Ellipse

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
OUT.mkdir(exist_ok=True)
blue, teal, gray = "#234D74", "#168D91", "#8B95A3"
fig, ax = plt.subplots(figsize=(8.1, 5.2), constrained_layout=True)
ax.add_patch(Circle((1, 0), 1.6, fill=False, linewidth=1.6,
                    linestyle=(0, (5, 4)), edgecolor=gray,
                    label=r"Norm disk: $|z-1|\leq 1.6$"))
a = np.sqrt(.65)
ax.add_patch(Ellipse((1, 0), 2*a, 1.6, facecolor="#D5F0EC",
                     edgecolor=teal, linewidth=2.2,
                     label=r"$K=W(B)$: exact ellipse"))
ax.add_patch(Circle((1, 0), .8, fill=False, edgecolor=blue,
                    linewidth=1.6, linestyle=(0, (2, 2)),
                    label=r"$W(A)$: radius $0.8$"))
ax.axhline(0, color="#C9CFD6", linewidth=.7, zorder=0)
ax.axvline(0, color="#C9CFD6", linewidth=.7, zorder=0)
ax.scatter([0], [0], marker="x", s=70, color="#B94D45", zorder=5)
ax.annotate("0: logarithmic singularity", (0, 0), xytext=(-.48, -.55),
            fontsize=10, color="#903E39",
            arrowprops={"arrowstyle": "-", "color": "#903E39"})
ax.scatter([.9, 1.1], [0, 0], s=22, color=teal, zorder=5)
ax.scatter([1], [0], s=26, marker="D", color=blue, zorder=6)
ax.annotate(r"$1\pm0.1$: eigenvalues of $B$", (1.1, 0),
            xytext=(1.26, .33), fontsize=9, color=teal,
            arrowprops={"arrowstyle": "-", "color": teal})
ax.set(xlim=(-.85, 2.85), ylim=(-1.77, 1.77),
       xlabel=r"$\mathrm{Re}\,z$", ylabel=r"$\mathrm{Im}\,z$")
ax.set_aspect("equal", adjustable="box")
ax.spines[["top", "right"]].set_visible(False)
ax.spines[["left", "bottom"]].set_color("#A9B1BB")
ax.tick_params(labelsize=9, colors="#4C5865")
ax.legend(loc="upper center", bbox_to_anchor=(.5, 1.15), ncol=1,
          frameon=False, fontsize=9)
fig.savefig(OUT / "numerical_range_geometry.pdf", bbox_inches="tight")
fig.savefig(OUT / "numerical_range_geometry.png", dpi=180, bbox_inches="tight")
plt.close(fig)
(OUT / "geometry.json").write_text(json.dumps({
    "A": [[1.0, 1.6], [0.0, 1.0]],
    "E": [[0.1, 0.0], [0.0, -0.1]],
    "W_A": {"type": "disk", "center": [1.0, 0.0], "radius": 0.8},
    "W_B": {"type": "ellipse", "center": [1.0, 0.0],
            "horizontal_semiaxis_exact": "sqrt(65)/10",
            "vertical_semiaxis_exact": "4/5"},
    "minimum_real_part_of_hull": float(1-a),
    "comparison_norm_disk_radius": 1.6,
    "calculation": "Exact 2 by 2 numerical-range formulas; plotted boundaries are parametrized analytic curves."
}, indent=2)+"\n", encoding="utf-8")
print(OUT / "numerical_range_geometry.pdf")
