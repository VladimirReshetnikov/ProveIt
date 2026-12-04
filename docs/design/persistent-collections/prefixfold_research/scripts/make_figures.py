#!/usr/bin/env python3
"""Generate publication figures and exact tables from committed experiment data."""
from __future__ import annotations

import csv
import json
from pathlib import Path
import re
import shutil
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results"
OUT.mkdir(exist_ok=True)
source = ROOT / "cpp" / "operation-counts.csv"
shutil.copyfile(source, OUT / "operation_counts.csv")
rows = list(csv.DictReader(source.open()))
for row in rows:
    for key in row:
        if key not in ("experiment", "operation"):
            row[key] = int(row[key])
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42, "ps.fonttype": 42})
blue, orange, grey = "#145c89", "#ba4d29", "#56646b"

fig, axes = plt.subplots(1, 2, figsize=(10, 3.8), layout="constrained")
selection = [r for r in rows if r["experiment"] == "cardinality_scaling" and r["operation"] == "round"]
axes[0].plot([r["n_before"] for r in selection], [r["profile_visits"] for r in selection], "o-", color=blue, label="PrefixFold: profile visits")
axes[0].plot([r["n_before"] for r in selection], [r["n_before"] for r in selection], "s--", color=orange, label="Eager map: keys scanned")
axes[0].set(xscale="log", yscale="log", xlabel="Input cardinality n", ylabel="Recorded operation count", title="Coarsening to n/2 distinct keys")
axes[0].legend(frameon=False, fontsize=9)
axes[0].grid(alpha=.2, which="both")
selection = [r for r in rows if r["experiment"] == "profile_scaling" and r["operation"] == "round"]
axes[1].plot([r["populated_depths"] for r in selection], [r["profile_visits"] for r in selection], "o-", color=blue, label="Profile visits")
axes[1].plot([r["populated_depths"] for r in selection], [r["profile_nodes_created"] for r in selection], "^-", color=grey, label="New profile nodes")
axes[1].set(xscale="log", xlabel="Populated branch depths D", ylabel="Recorded operation count", title="Cutoff on a Patricia comb")
axes[1].grid(alpha=.2)
axes[1].legend(frameon=False, fontsize=9)
fig.savefig(OUT / "operation_counts.pdf")
fig.savefig(OUT / "operation_counts.png", dpi=180)
plt.close(fig)

keys = [17, 19, 44, 160, 161, 240]
hist = {}
for a, b in zip(keys, keys[1:]):
    depth = 8 - (a ^ b).bit_length()
    hist[depth] = hist.get(depth, 0) + 1
curve = [len({x >> (8-d) for x in keys}) for d in range(9)]
fig, axes = plt.subplots(1, 2, figsize=(10, 3.3), layout="constrained")
axes[0].bar(list(hist), list(hist.values()), color=[blue if d < 4 else orange for d in hist], width=.7)
axes[0].axvline(3.5, color=grey, linestyle="--", linewidth=1)
axes[0].set(xlabel="Branch bit position j (MSB first)", ylabel="Multiplicity H[j]", xticks=range(8), yticks=[0,1], ylim=(0,1.5), title="Keep exactly the branches j < 4")
axes[1].step(range(9), curve, where="post", color=blue, linewidth=2)
axes[1].plot(range(9), curve, "o", color=blue, markersize=4)
axes[1].plot([4], [4], "o", color=orange, markersize=9)
axes[1].annotate("4 surviving keys", (4,4), (4.5,2.2), arrowprops={"arrowstyle":"->", "color":orange}, color=orange)
axes[1].set(xlabel="Retained prefix length d", ylabel="Distinct prefixes C(d)", xticks=range(9), yticks=range(1,7), ylim=(.7,6.4), title="One + cumulative branch count")
axes[1].grid(alpha=.2)
fig.savefig(OUT / "prefix_spectrum.pdf")
fig.savefig(OUT / "prefix_spectrum.png", dpi=180)
plt.close(fig)

selection = [r for r in rows if r["experiment"] == "cardinality_scaling" and r["operation"] == "round"]
lines = [r"\begin{tabular}{rrrrrr}", r"\toprule", r"Input $n$ & Output $n'$ & $D$ & Profile visits & New profile nodes & Trie visits \\", r"\midrule"]
for r in selection:
    values = [r[k] for k in ("n_before", "n_after", "populated_depths", "profile_visits", "profile_nodes_created", "trie_visits")]
    lines.append(" & ".join(f"{v:,}" for v in values) + r" \\")
lines += [r"\bottomrule", r"\end{tabular}"]
(OUT / "experiment_table.tex").write_text("\n".join(lines) + "\n")
report = json.loads((OUT / "python_tests.json").read_text())
cpp_log = (ROOT / "cpp" / "test-results.txt").read_text()
cpp_checks = int(re.search(r"PASS: (\d+) model/invariant checks", cpp_log).group(1))
summary = {"cpp_model_invariant_checks": cpp_checks, "python": report,
           "independent_review": json.loads((ROOT / "review" / "independent_python_audit.json").read_text()),
           "benchmark_rows": len(rows), "compiler": "g++ 14.2.0", "cpp_language": "C++20",
           "python_version": sys.version.split()[0],
           "notes": ["Operation counts are not elapsed-time speedups.",
                     "C++ AddressSanitizer and UndefinedBehaviorSanitizer passed with leak detection disabled; LeakSanitizer is unavailable under this environment's ptrace configuration."]}
(OUT / "validation_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
(OUT / "validation_numbers.tex").write_text(
    f"\\newcommand{{\\CppChecks}}{{{cpp_checks:,}}}\n"
    f"\\newcommand{{\\PyChecks}}{{{report['cases']['version_oracle_checks']:,}}}\n"
    f"\\newcommand{{\\PyHistoryOps}}{{{report['cases']['random_history_operations']:,}}}\n")
print(json.dumps({"figures": 4, "benchmark_rows": len(rows), "cpp_checks": cpp_checks, "python_oracle_checks": report['cases']['version_oracle_checks']}))
