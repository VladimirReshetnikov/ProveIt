#!/usr/bin/env python3
"""Build the paper's exact-count tables and plot from supplied result files.

Matplotlib is needed only for this optional regeneration step.
"""
from pathlib import Path
import csv
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter, FixedLocator

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
FIGURES = ROOT / "figures"
FIGURES.mkdir(exist_ok=True)
summary = json.loads((RESULTS / "test_summary.json").read_text())
combined = json.loads((RESULTS / "combined_tests.json").read_text())
experiments = json.loads((RESULTS / "experiment_summary.json").read_text())
assert summary["successful"] and combined["successful"]
assert experiments["all_oracle_checks_passed"]
coverage = summary["coverage_counts"]
rows = [
    ("Passing test methods (both suites)", combined["tests_run"]),
    ("Exhaustive tiny transactions", coverage["exhaustive_transactions"]),
    ("Randomized branching transactions", coverage["random_branch_transactions"]),
    ("Historical-version preservation checks",
     coverage["historical_preservation_checks"]),
    ("Complete exact version checks", coverage["full_exact_version_checks"]),
    ("Verified exchanges", coverage["verified_exchanges"]),
    ("Forced dense-rebuild cases", coverage["dense_fallback_cases"]),
    ("Random dense-mode transactions", coverage["dense_fallback_random_transactions"]),
    ("Adversarial keys with identical integer hashes",
     coverage["adversarial_colliding_keys"]),
    ("Validated counted-work experiment cases", experiments["cases"]),
]
validation = [
    r"\begin{table}[htbp]", r"\centering\small",
    r"\begin{tabular}{@{}lr@{}}", r"\toprule",
    r"Validation category & Count\\", r"\midrule",
]
validation += [label + " & " + f"{value:,}" + r"\\" for label, value in rows]
validation += [
    r"\bottomrule", r"\end{tabular}",
    r"\caption{Recorded finite validation, Python " + combined["python"]
    + r". All tests and experiment-oracle checks passed.}",
    r"\label{tab:validation}", r"\end{table}", ""
]
(RESULTS / "validation_table.tex").write_text("\n".join(validation))
with (RESULTS / "operation_counts.csv").open(newline="") as f:
    records = [{k: (v if k == "scenario" else int(v)) for k, v in row.items()}
               for row in csv.DictReader(f)]
index = {(r["n"], r["scenario"]): r for r in records}
sizes = sorted({r["n"] for r in records})
table = [
    r"\begin{table}[htbp]", r"\centering\small",
    r"\begin{tabular}{@{}rrrrrr@{}}", r"\toprule",
    r"$n$ & Affected & \multicolumn{2}{c}{$d=0$} & \multicolumn{2}{c}{$d=4$}\\",
    r"\cmidrule(lr){3-4}\cmidrule(lr){5-6}",
    r" & records & Visited & Allocated & Visited & Allocated\\", r"\midrule",
]
for n in sizes:
    zero = index[n, "half_universe_no_turnover"]
    four = index[n, "half_universe_four_changes"]
    values = [n, n // 2, zero["node_visits"], zero["allocated_nodes"],
              four["node_visits"], four["allocated_nodes"]]
    table.append(" & ".join(f"{v:,}" for v in values) + r"\\")
table += [
    r"\bottomrule", r"\end{tabular}",
    r"\caption{Two half-universe actions with different final turnovers. "
    r"Counts are structural events, not timing ratios.}",
    r"\label{tab:counts}", r"\end{table}", ""
]
(RESULTS / "counts_table.tex").write_text("\n".join(table))
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.grid": True, "grid.alpha": 0.18,
    "pdf.fonttype": 42, "ps.fonttype": 42,
})
fig, ax = plt.subplots(1, 2, figsize=(9.2, 3.3), constrained_layout=True)
series = [
    ("global_affine", "Common global action; d = 0", "#365c86", "s"),
    ("half_universe_no_turnover", "Half-universe action; d = 0", "#147d73", "o"),
    ("half_universe_four_changes", "Half-universe action; d = 4", "#b15338", "^"),
]
for scenario, label, color, marker in series:
    ax[0].plot(sizes, [index[n, scenario]["allocated_nodes"] for n in sizes],
               label=label, marker=marker, color=color, lw=1.8)
ax[0].set_yscale("log", base=2)
ax[0].set_title("Structural work")
ax[0].set_ylabel("Allocated tree nodes")
ax[0].legend(frameon=False, fontsize=7.5, loc="lower left",
             bbox_to_anchor=(0.02, 0.07))
ax[1].plot(sizes, [n // 2 for n in sizes], color="#666666", marker="o", lw=1.8)
ax[1].set_yscale("log", base=2)
ax[1].set_ylabel("Records affected by the interval")
ax[1].set_title("Update width")
for panel in ax:
    panel.set_xscale("log", base=2)
    panel.set_xlabel("Population n")
    panel.xaxis.set_major_locator(FixedLocator(sizes))
    panel.xaxis.set_major_formatter(FuncFormatter(
        lambda x, pos: f"{int(x):,}" if x in sizes else ""))
    panel.tick_params(axis="x", labelsize=7.5)
fig.savefig(FIGURES / "operation_counts.pdf")
fig.savefig(FIGURES / "operation_counts.png", dpi=180)
plt.close(fig)
print("Generated two tables and the operation-count plot from validated results.")
