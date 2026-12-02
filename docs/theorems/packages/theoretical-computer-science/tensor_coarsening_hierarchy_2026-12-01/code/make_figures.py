#!/usr/bin/env python3
"""Generate exact geometric illustrations; optional dependency: matplotlib."""
from pathlib import Path
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
from verify import Grid, construct_matching, grouped_isomorphism, incidence

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "figures"
EXAMPLES = ROOT / "examples"
FIG.mkdir(exist_ok=True)
EXAMPLES.mkdir(exist_ok=True)
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 10,
    "pdf.fonttype": 42, "ps.fonttype": 42,
})

grid = Grid(4, 2)
colors = tuple(int(v[0] >= 2) for v in grid.vertices)
short = construct_matching(grid, colors)
sigma = grouped_isomorphism(grid, short, colors)
xy = [((v[0] + .5)/4, (v[1] + .5)/4) for v in grid.vertices]
fig, axes = plt.subplots(1, 3, figsize=(10.6, 3.6),
                         gridspec_kw={"width_ratios": [1, 1, .95]})
for ax, matching, title, edgecolor in [
    (axes[0], grid.target, "Antipodal target", "#9e3c43"),
    (axes[1], short, "One short source block", "#146c67"),
]:
    ax.axvspan(0, .5, color="#3a67a5", alpha=.065)
    ax.axvspan(.5, 1, color="#b47532", alpha=.065)
    ax.axvline(.5, color="#9aa2ae", linestyle="--", linewidth=.8)
    for u, v in matching:
        ax.plot([xy[u][0], xy[v][0]], [xy[u][1], xy[v][1]],
                color=edgecolor, linewidth=1.5, alpha=.78, zorder=2)
    for color, dotcolor in [(0, "#32669e"), (1, "#b77935")]:
        pts = [xy[u] for u in range(grid.n) if colors[u] == color]
        ax.scatter([p[0] for p in pts], [p[1] for p in pts], s=29,
                   color=dotcolor, edgecolor="white", linewidth=.5, zorder=3)
    ax.set(xlim=(0,1), ylim=(0,1), aspect="equal")
    ax.set_xticks([]); ax.set_yticks([])
    for spine in ax.spines.values(): spine.set_visible(False)
    ax.set_title(title, fontweight="bold", pad=27)
    ax.text(.25, 1.035, "Group A", ha="center", color="#32669e", fontsize=9)
    ax.text(.75, 1.035, "Group B", ha="center", color="#986126", fontsize=9)
    ax.text(.5, -.08, f"Mean length: {grid.mean_length(matching):.4f}",
            ha="center", fontsize=10)

ax=axes[2]
ax.set(xlim=(0,1), ylim=(0,1)); ax.axis("off")
ax.set_title("After grouping", fontweight="bold", pad=27)
ax.plot([.21,.79],[.57,.57], color="#444b55", linewidth=3, zorder=1)
for pos,label,color in [(.2,"A","#32669e"),(.8,"B","#b77935")]:
    ax.add_patch(Circle((pos,.57),.095,facecolor=color,edgecolor="white",lw=1.3,zorder=2))
    ax.text(pos,.57,label,ha="center",va="center",color="white",fontweight="bold",fontsize=13)
ax.text(.5,.76,"8 independent wires",ha="center",fontsize=11)
ax.text(.5,.37,r"$E_{AB}(q)^{\otimes 8}$",ha="center",fontsize=15)
ax.text(.5,.15,"Equal pair counts give an exact\nlocal factor permutation.",ha="center",
        fontsize=10,linespacing=1.45)
fig.subplots_adjust(wspace=.28, top=.80, bottom=.18, left=.025, right=.985)
fig.savefig(FIG/"grouping_example.pdf",bbox_inches="tight")
fig.savefig(FIG/"grouping_example.png",dpi=190,bbox_inches="tight")
plt.close(fig)

certificate = {
    "description": "Exact grouped factor permutation on a 4 by 4 grid, two groups.",
    "k": grid.k, "d": grid.d,
    "coordinate_convention": "Index tuple i denotes (i+1/2)/k coordinatewise.",
    "vertices": grid.vertices, "colors": colors,
    "target_matching": grid.target, "source_matching": short,
    "source_to_target_factor_permutation": sigma,
    "color_pair_counts": [
        {"colors": list(ab), "multiplicity": m}
        for ab,m in sorted(incidence(grid.target,colors).items())
    ],
    "source_mean_length": grid.mean_length(short),
    "target_mean_length": grid.mean_length(grid.target),
    "scope": "Illustration of grouped isomorphism, not a d>=32 separation instance.",
}
(EXAMPLES/"grouping_certificate.json").write_text(
    json.dumps(certificate,indent=2)+"\n")
print("Generated figures/grouping_example.pdf and .png; examples/grouping_certificate.json")
