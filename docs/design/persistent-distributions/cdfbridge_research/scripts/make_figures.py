"""Regenerate paper figures and its validation insert from recorded exact data."""
from __future__ import annotations

import csv
import json
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "figures"
OUT.mkdir(exist_ok=True)
TEAL, RUST, INK = "#087F8C", "#B45D35", "#183D4E"
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9,
    "axes.spines.top": False, "axes.spines.right": False,
    "axes.labelcolor": INK, "text.color": INK,
    "axes.titleweight": "bold", "pdf.fonttype": 42,
})

def nums(values):
    return [float(Fraction(x)) for x in values]

data = json.loads((ROOT / "experiments" / "example.json").read_text())
x, p, q = data["coordinates"], nums(data["p"]), nums(data["q"])
fig, axes = plt.subplots(3, 1, figsize=(6.6, 5.1), sharex=True,
                         gridspec_kw={"height_ratios": [1.0, 1.0, 0.9]})
axes[0].bar([i - .17 for i in x], p, width=.33, color=TEAL, label="Original P")
axes[0].bar([i + .17 for i in x], q, width=.33, color=RUST, label="Range-scaled Q")
axes[0].axvspan(1.6, 5.4, color=RUST, alpha=.08)
axes[0].set_ylabel("Probability")
axes[0].set_title("One edit changes every normalized mass", loc="left", fontsize=10)
axes[0].legend(frameon=False, loc="upper left", ncol=2, fontsize=8)
d = nums(data["cdf_gap"])
axes[1].step(x, d, where="post", color=INK, lw=1.6)
for i in range(len(x) - 1):
    axes[1].fill_between([x[i], x[i + 1]], [d[i], d[i]], 0,
                         color=TEAL if d[i] >= 0 else RUST, alpha=.22)
axes[1].axhline(0, color="#77828a", lw=.65)
axes[1].set_ylabel("CDF gap D")
axes[1].set_title(r"Absolute area = $W_1=10/27$", loc="left", fontsize=10)
axes[2].plot(x, nums(data["potential"]), color=TEAL, lw=2, marker="o", ms=3)
axes[2].set_ylabel(r"Potential $\phi$")
axes[2].set_xlabel("Support coordinate")
axes[2].set_title(r"Two affine pieces certify the exact optimum", loc="left", fontsize=10)
axes[2].set_xticks(x)
for ax in axes:
    ax.grid(axis="y", alpha=.15)
    ax.set_xlim(-.5, 7.5)
fig.tight_layout(h_pad=1.1)
fig.savefig(OUT / "worked_example.pdf", bbox_inches="tight")
fig.savefig(OUT / "worked_example.png", dpi=180, bbox_inches="tight")
plt.close(fig)

rows = list(csv.DictReader((ROOT / "experiments" / "operation_counts.csv").open()))
single = [r for r in rows if r["workload"] == "single_interval"]
ns, visits = [int(r["n"]) for r in single], [int(r["compare_visits"]) for r in single]
fig, axes = plt.subplots(1, 2, figsize=(6.6, 2.65))
axes[0].plot(ns, visits, "o-", color=TEAL, label="CDFBridge node visits", ms=3)
axes[0].plot(ns, ns, "--", color=RUST, label="n dense bin readings")
axes[0].set_xscale("log", base=2)
axes[0].set_yscale("log", base=10)
axes[0].set_xlabel("Support size n")
axes[0].set_ylabel("Structural count")
axes[0].set_xticks([256, 4096, 65536], ["256", "4,096", "65,536"])
axes[0].set_title("One interval scaling", loc="left", fontsize=10)
axes[0].legend(frameon=False, fontsize=7, loc="upper left")
for name, label, color in [("clustered_points", "Clustered edits", TEAL),
                           ("dispersed_points", "Dispersed edits", RUST)]:
    group = [r for r in rows if r["workload"] == name and int(r["n"]) == max(ns)]
    axes[1].plot([int(r["k"]) for r in group],
                 [int(r["compare_visits"]) for r in group], "o-",
                 color=color, label=label, ms=3)
axes[1].set_xscale("log", base=2)
axes[1].set_xticks([4, 16, 64], ["4", "16", "64"])
axes[1].set_xlabel("Combined point edits k")
axes[1].set_ylabel("Comparison node visits")
axes[1].set_title("Two branches; n = 65,536", loc="left", fontsize=10)
axes[1].legend(frameon=False, fontsize=7, loc="upper left")
for ax in axes:
    ax.grid(alpha=.17)
fig.tight_layout(w_pad=1.8)
fig.savefig(OUT / "operation_counts.pdf", bbox_inches="tight")
fig.savefig(OUT / "operation_counts.png", dpi=180, bbox_inches="tight")
plt.close(fig)

v = json.loads((ROOT / "experiments" / "validation.json").read_text())
assert v["passed"] and v["failures"] == v["errors"] == 0
def latexint(n):
    return f"{n:,}".replace(",", "{,}")
table = "\n".join(
    f"${latexint(int(r['n']))}$ & ${r['compare_visits']}$ & ${r['retained_blocks']}$ \\\\"
    for r in single
)
validation = rf"""
\subsection{{Correctness checks}}
All {v['test_methods']} test methods passed, with no failures or errors. They
include exhaustive comparisons of all nonzero binary-weight laws for support
sizes one through five, and random rational branching histories with seed
\code{{{v['random_seed']}}}. The recorded suite checked
${latexint(v['checked_pairs'])}$ complete exact pair comparisons,
${latexint(v['checked_gap_intervals'])}$ individual spatial gaps,
${latexint(v['branching_updates'])}$ branching updates, and
${latexint(v['historical_versions_rechecked'])}$ historical-version
materializations. An additional 100 certificate-reuse cases compare exact
potential expectations and verify their lower bounds on independently built
versions.

Dedicated cases cover long both-zero gaps carrying nonzero flow, internal
zero crossings and plateaus, irregular rational coordinates, non-power-of-two
universes, singleton support, zero-total containers and later revival,
global rescaling, invalid inputs, the direction of each stochastic-order
test, and potential continuity. Every checked pair also satisfies exact
primal--dual equality and every adjacent potential difference obeys the
Lipschitz constraint. Independently built equal roots exercise the expected
linear traversal, avoiding an incorrect semantic-equality complexity claim.

\subsection{{Structural measurements}}
The operation-count script produces {len(rows)} workload rows on support
sizes from 256 to $65{{,}}536$. Base weights are the deterministic positive
pattern $w_i=1+(i\bmod17)$, with $x_i=i$. The single-interval workload doubles
$[\lfloor n/3\rfloor,\lfloor2n/3\rfloor)$ and compares the result with its
ancestor. All of its normalized coordinates change.

\begin{{table}}[ht]
\centering\small
\caption{{Measured comparison visits after one interval multiplication.
The dense sweep reads $n$ bins; the CDFBridge column counts visited tree
nodes. These are different primitives, so the table is a growth comparison,
not a measured runtime speedup.}}
\label{{tab:measurements}}
\begin{{tabular}}{{@{{}}rrr@{{}}}}
\toprule
Support size $n$ & CDFBridge visits & Retained potential pieces\\
\midrule
{table}
\bottomrule
\end{{tabular}}
\end{{table}}

At $n=65{{,}}536$, 64 global rescalings still compare in one node visit,
and one point assignment requires 33 visits. For two branches with 4, 16,
and 64 dispersed point edits in total, the counts are 119, 427, and 1,407;
the corresponding clustered workloads use 51, 139, and 495 visits. Their
different path overlap is visible without changing the asymptotic theorem.
The largest single-interval case allocates 30 update cores, visits 87 nodes
for comparison, and retains two potential pieces. Integrating that potential
against the base version uses 31 node visits.

\begin{{figure}}[ht]
\centering\includegraphics[width=\linewidth]{{../figures/operation_counts.pdf}}
\caption{{Reproducible structural measurements. Left: logarithmic comparison
growth after one interval edit, alongside the linear dense-sweep input count.
Right: shared paths reduce work for clustered edits. No wall-clock speedup is
inferred from these plots.}}
\label{{fig:operations}}
\end{{figure}}
"""
(ROOT / "paper" / "validation.tex").write_text(validation)
print("Generated two PDF/PNG figures and paper/validation.tex")
