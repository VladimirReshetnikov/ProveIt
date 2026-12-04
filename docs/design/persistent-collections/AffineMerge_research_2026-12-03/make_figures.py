"""Regenerate the paper's table and figure from recorded work counters."""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter

ROOT = Path(__file__).resolve().parent
data = json.loads((ROOT / "artifacts/benchmark.json").read_text())
rows = [r for r in data["merge_rows"] if r["case"] == "n_dense_affine"]
assert all(r["verified"] for r in rows)
rows.sort(key=lambda r: r["n"])

header = r"""\begin{table}[ht]
\centering\small
\begin{tabular}{rrrrrr}
\toprule
$n$ & \shortstack{Minimum plain\\affine regions} &
\shortstack{Output\\value keys} & \shortstack{Occurrence\\queries} &
\shortstack{Anchor search\\comparisons} & \shortstack{New value-\\tree nodes}\\
\midrule
"""
body = ""
for r in rows:
    values = [r["n"], r["ordinary_affine_runs_min"], r["output_exception_entries"],
              r["occurrence_queries"], r["anchor_comparisons"], r["nodes_created"]]
    body += " & ".join(str(x) for x in values) + " \\\\\n"
footer = r"""\bottomrule
\end{tabular}
\caption{Measured merges on the separation family. Every row visits one
common region and two candidate values, returns one result region, and has
$n/2$ exact conflicts. Candidate value one is absent from the anchor and is
discarded. The plain-region column is the proved minimum, not a measured
timing of another implementation.}
\label{tab:measurements}
\end{table}
"""
(ROOT / "artifacts/benchmark_table.tex").write_text(header + body + footer)

plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 8.5,
    "axes.titlesize": 10, "axes.labelsize": 9,
    "legend.fontsize": 8, "axes.spines.top": False,
    "axes.spines.right": False, "pdf.fonttype": 42,
})
fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.25), constrained_layout=True)
n = [r["n"] for r in rows]
blue, orange = "#135b82", "#b85f22"
axes[0].plot(n, [r["ordinary_affine_runs_min"] for r in rows],
             "o-", color=orange, lw=1.8, ms=4, label="Plain affine regions (minimum)")
axes[0].plot(n, [r["output_regions"] for r in rows],
             "s-", color=blue, lw=1.8, ms=4, label="AffineMerge regions (measured)")
axes[0].set_xscale("log", base=2)
axes[0].set_yscale("log", base=2)
axes[0].set_ylim(0.65, 2**19)
axes[0].set_yticks([1, 2**4, 2**8, 2**12, 2**16])
axes[0].set_ylabel("Number of positional regions")
axes[0].set_title("Compact output after merging")
axes[0].legend(loc="upper left", frameon=False)
axes[1].plot(n, [r["anchor_comparisons"] for r in rows],
             "o-", color=blue, lw=1.8, ms=4)
axes[1].set_xscale("log", base=2)
axes[1].set_ylim(0, 80)
axes[1].set_ylabel("Binary-search comparisons")
axes[1].set_title("Logarithmic occurrence-index work")
axes[1].text(0.04, 0.06, "1 region; 2 candidate values\n2 occurrence queries at every n",
             transform=axes[1].transAxes, fontsize=8, va="bottom", color="#333333")
for ax in axes:
    ax.set_xticks(n[::2] + [n[-1]])
    ax.xaxis.set_major_formatter(FuncFormatter(lambda x, pos: rf"$2^{{{int(x).bit_length()-1}}}$"))
    ax.set_xlabel("Array length n")
    ax.grid(True, which="major", color="#dddddd", linewidth=0.6)
    ax.set_axisbelow(True)
(ROOT / "figures").mkdir(exist_ok=True)
fig.savefig(ROOT / "figures/work_scaling.pdf", bbox_inches="tight")
fig.savefig(ROOT / "figures/work_scaling.png", dpi=180, bbox_inches="tight")
print("Generated artifacts/benchmark_table.tex and figures/work_scaling.{pdf,png}")
