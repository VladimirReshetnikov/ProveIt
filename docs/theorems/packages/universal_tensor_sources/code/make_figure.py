#!/usr/bin/env python3
"""Reproduce the finite matching illustration using the verified construction.

Run from any working directory:
    python3 code/make_figure.py

Requires matplotlib. The matching algorithm, integral assignment certificates,
and grouped factor permutation are imported from verify.py. The example is a
finite illustration only; it is not evidence of an asymptotic conversion gap.
"""

from __future__ import annotations

import itertools
import json
import math
from collections import Counter
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import FancyArrowPatch

from verify import (
    canon_matching,
    grouped_factor_permutation,
    quotient_types,
    squared_distance,
    verify_instance,
)


def build_example():
    d, k, r = 2, 4, 3
    vertices = list(itertools.product(range(k), repeat=d))
    index = {v: i for i, v in enumerate(vertices)}
    colors = tuple(sum(v) % r for v in vertices)
    reflection = {
        i: index[tuple(k - 1 - x for x in v)]
        for i, v in enumerate(vertices)
    }
    target = canon_matching(
        (i, j) for i, j in reflection.items() if i < j
    )
    source = verify_instance(d, k, r, colors, target)
    permutation = grouped_factor_permutation(source, target, colors)
    profile = quotient_types(source, colors)
    assert profile == quotient_types(target, colors)

    def matching_data(edges):
        squared = Counter(
            squared_distance(vertices[a], vertices[b]) for a, b in edges
        )
        mean = sum(math.sqrt(s) * count / k for s, count in squared.items()) / len(edges)
        return {
            "edges": [list(e) for e in edges],
            "squared_integer_distance_counts": dict(sorted(squared.items())),
            "mean_physical_length": mean,
            "total_physical_length": mean * len(edges),
        }

    data = {
        "dimension": d,
        "side_count": k,
        "number_of_vertices": len(vertices),
        "number_of_groups": r,
        "color_rule": "sigma(i,j)=(i+j) mod 3",
        "coordinate_rule": "physical coordinate=(integer coordinate+1/2)/4",
        "integer_vertices": [list(v) for v in vertices],
        "colors": list(colors),
        "source_representative": matching_data(source),
        "antipodal_target": matching_data(target),
        "quotient_edge_counts": {
            f"{a}-{b}": profile[a, b]
            for a in range(r) for b in range(a, r)
        },
        "within_group_factor_permutation": {
            str(a): b for a, b in sorted(permutation.items())
        },
        "scope": (
            "Finite illustration of the exact grouped factor permutation. "
            "No asymptotic conversion gap is asserted for this small example."
        ),
    }
    return vertices, colors, source, target, data


def main():
    vertices, colors, source, target, data = build_example()
    out = Path(__file__).resolve().parents[1] / "figures"
    out.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.titlesize": 11,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "savefig.facecolor": "white",
    })
    palette = ["#277DA8", "#C47812", "#4D8D60"]
    markers = ["o", "s", "^"]
    group_names = ["A", "B", "C"]
    positions = [tuple((x + 0.5) / 4 for x in v) for v in vertices]
    fig = plt.figure(figsize=(8.6, 5.7), facecolor="white")
    fig.text(0.5, 0.961, "Exact agreement after grouping", ha="center",
             va="top", fontsize=15.5, weight="bold", color="#193B50")
    fig.text(0.5, 0.913, "16 sites on a square grid; three groups shown by color and shape",
             ha="center", va="top", fontsize=10.2, color="#495866")
    axes = [fig.add_axes([0.075, 0.345, 0.37, 0.505]),
            fig.add_axes([0.555, 0.345, 0.37, 0.505])]
    panel_data = [
        (source, "A  Short representative", data["source_representative"]),
        (target, "B  Antipodal target", data["antipodal_target"]),
    ]
    for ax, (edges, title, summary) in zip(axes, panel_data):
        for z in (0.125, 0.375, 0.625, 0.875):
            ax.plot([0.125, 0.875], [z, z], color="#DCE4E8", lw=0.7, zorder=0)
            ax.plot([z, z], [0.125, 0.875], color="#DCE4E8", lw=0.7, zorder=0)
        for edge_index, (a, b) in enumerate(edges):
            # Curvature separates coincident projections and avoids suggesting
            # that passing through another site joins two independent wires.
            radius = (0.055 + 0.022 * (edge_index % 3)) * (-1 if edge_index % 2 else 1)
            ax.add_patch(FancyArrowPatch(
                positions[a], positions[b], arrowstyle="-",
                connectionstyle=f"arc3,rad={radius}", shrinkA=0, shrinkB=0,
                color="#536C80", linewidth=1.55, alpha=0.82, zorder=1))
        for color in range(3):
            points = [positions[i] for i, c in enumerate(colors) if c == color]
            ax.scatter([p[0] for p in points], [p[1] for p in points],
                       s=79 if color != 2 else 90, c=palette[color],
                       marker=markers[color], edgecolors="white", linewidths=1.05,
                       zorder=3)
        ax.set_aspect("equal")
        ax.set_xlim(0.035, 0.965)
        ax.set_ylim(0.035, 0.965)
        ax.axis("off")
        ax.set_title(title, loc="left", color="#193B50", pad=3, weight="bold")
        ax.text(0.5, -0.025,
                f"Mean wire length  {summary['mean_physical_length']:.4f}",
                ha="center", va="top", transform=ax.transAxes, fontsize=10.2,
                color="#364B59")

    legend = [Line2D([], [], marker=markers[i], linestyle="", color=palette[i],
                     markersize=7.5, label=f"Group {group_names[i]}")
              for i in range(3)]
    fig.legend(handles=legend, loc="center", bbox_to_anchor=(0.5, 0.292),
               ncol=3, frameon=False, columnspacing=2.6, handletextpad=0.55)

    fig.text(0.5, 0.238, "Wire counts after grouping: identical in both panels",
             ha="center", fontsize=10.3, weight="bold", color="#193B50")
    table_ax = fig.add_axes([0.14, 0.104, 0.72, 0.112])
    table_ax.axis("off")
    labels = ["A-A", "A-B", "A-C", "B-B", "B-C", "C-C"]
    counts = list(data["quotient_edge_counts"].values())
    table = table_ax.table(cellText=[labels, counts], cellLoc="center", loc="center")
    table.auto_set_font_size(False)
    table.set_fontsize(10.3)
    for (row, _), cell in table.get_celld().items():
        cell.set_height(0.43)
        cell.set_linewidth(0.55)
        cell.set_edgecolor("#D4DEE4")
        cell.set_facecolor("#EEF3F6" if row == 0 else "white")
        cell.set_text_props(color="#233F51", weight="bold" if row == 0 else "normal")
    fig.text(0.5, 0.043,
             "Curves distinguish wires; lengths are Euclidean endpoint distances. This finite example asserts no asymptotic gap.",
             ha="center", fontsize=8.5, color="#596975")
    fig.savefig(out / "matching_example.pdf", dpi=300)
    fig.savefig(out / "matching_example.png", dpi=220)
    plt.close(fig)
    (out / "matching_example.json").write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({
        "figure_pdf": str(out / "matching_example.pdf"),
        "figure_png": str(out / "matching_example.png"),
        "data_json": str(out / "matching_example.json"),
        "source_mean": data["source_representative"]["mean_physical_length"],
        "target_mean": data["antipodal_target"]["mean_physical_length"],
        "quotient_counts": data["quotient_edge_counts"],
    }, indent=2))


if __name__ == "__main__":
    main()

