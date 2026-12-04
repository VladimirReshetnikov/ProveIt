"""Regenerate publication figure and LaTeX table from measured CSV records."""
import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]


def main():
    with (ROOT / "results/scaling.csv").open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    families = {}
    for row in rows:
        families.setdefault(row["family"], []).append(row)
    fig, axes = plt.subplots(1, 2, figsize=(11.3, 4.0), constrained_layout=True)
    plt.rcParams.update({"font.size": 10, "font.family": "DejaVu Sans"})
    palette = {"subtree_scale": "#087f8c", "deep_light_edit": "#ae542b",
               "global_scale": "#8b9ba4"}
    labels = {"subtree_scale": "One category scaling",
              "deep_light_edit": "One deep leaf edit",
              "global_scale": "Global scaling"}
    ax = axes[0]
    for family in ("subtree_scale", "deep_light_edit", "global_scale"):
        rr = sorted(families[family], key=lambda r: int(r["n"]))
        ax.plot([int(r["n"]) for r in rr],
                [int(r["query_total_visits"]) for r in rr],
                "o-", color=palette[family], label=labels[family],
                linewidth=2, markersize=4)
    rr = sorted(families["subtree_scale"], key=lambda r: int(r["n"]))
    ax.plot([int(r["n"]) for r in rr], [int(r["dense_scan_edges"]) for r in rr],
            "--", color="#17384d", label="Dense scan edge terms", linewidth=1.8)
    ax.set(xscale="log", yscale="log", xlabel="Tree vertices n",
           ylabel="Counted visits / edge terms", title="One edit on a complete binary tree")
    ax.legend(fontsize=8.5, loc="upper left", frameon=False)

    ax = axes[1]
    rr = sorted([r for r in rows if r["family"] == "sibling_branches"],
                key=lambda r: int(r["k_total"]))
    if not rr:
        rr = sorted([r for r in rows if "sibling" in r["family"]],
                    key=lambda r: int(r["k_total"]))
    ax.plot([int(r["k_total"]) for r in rr],
            [int(r["query_total_visits"]) for r in rr],
            "o-", color="#087f8c", linewidth=2, markersize=5,
            label="CanopyBridge visits")
    ax.axhline(int(rr[0]["dense_scan_edges"]), linestyle="--", color="#17384d",
               linewidth=1.8, label="Dense scan edge terms")
    ax.set(xscale="log", yscale="log", xlabel="Total edits on both branches k",
           ylabel="Counted visits / edge terms",
           title="Sibling versions, n = 16,383")
    ax.legend(fontsize=8.5, loc="lower right", frameon=False)
    for ax in axes:
        ax.grid(True, which="major", color="#dbe3e8", linewidth=0.7)
        ax.spines["top"].set_visible(False)
        ax.spines["right"].set_visible(False)
        ax.tick_params(labelsize=9)
    (ROOT / "figures").mkdir(exist_ok=True)
    fig.savefig(ROOT / "figures/structural_scaling.pdf")
    fig.savefig(ROOT / "figures/structural_scaling.png", dpi=180)
    plt.close(fig)

    a = {int(r["n"]): r for r in families["subtree_scale"]}
    b = {int(r["n"]): r for r in families["deep_light_edit"]}
    lines = [
        r"\begin{table}[ht]",
        r"\centering\small",
        r"\caption{Measured structural counts. Query visits include paired-core",
        r"calls and shared-core integration calls. Allocation counts include",
        r"both primary and local-weight cores.}\label{tab:experiment}",
        r"\begin{tabular}{@{}rrrrrr@{}}\toprule",
        r"& Dense scan & \multicolumn{2}{c}{Subtree scaling} &",
        r"\multicolumn{2}{c}{Deep leaf edit}\\",
        r"$n$ & edges & visits & new cores & visits & new cores\\\midrule",
    ]
    for n in sorted(a):
        x, y = a[n], b[n]
        values = [n, n-1, int(x["query_total_visits"]),
                  int(x["total_core_allocations"]), int(y["query_total_visits"]),
                  int(y["total_core_allocations"])]
        lines.append(" & ".join(f"{v:,}" for v in values) + r"\\")
    lines.extend([r"\bottomrule\end{tabular}", r"\end{table}", ""])
    (ROOT / "paper/experiment_table.tex").write_text("\n".join(lines))
    print("Generated figures/structural_scaling.pdf and paper/experiment_table.tex")


if __name__ == "__main__":
    main()
