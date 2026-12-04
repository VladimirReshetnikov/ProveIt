"""Make publication figures and the data-driven validation section."""
from __future__ import annotations
from fractions import Fraction
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
FIG = ROOT / "figures"
INK, TEAL, WARM, LIGHT = "#17394d", "#087e8b", "#bc5a30", "#d8e9ed"
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10,
                     "axes.labelcolor": INK, "text.color": INK,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "pdf.fonttype": 42, "ps.fonttype": 42,
                     "savefig.bbox": "tight"})


def save(fig, name):
    fig.savefig(FIG / (name + ".pdf"))
    fig.savefig(FIG / (name + ".png"), dpi=180)
    plt.close(fig)


def main():
    FIG.mkdir(exist_ok=True)
    p = np.arange(1, 9, dtype=float) / 36
    q = np.arange(1, 9, dtype=float)
    q[2:6] *= 2
    q /= 54
    x = np.arange(8)
    fig, axes = plt.subplots(2, 1, figsize=(7.2, 4.4), sharex=True,
                             gridspec_kw={"height_ratios": [1.1, 1]}, constrained_layout=True)
    for ax in axes:
        ax.axvspan(1.5, 5.5, color=LIGHT, alpha=.55, linewidth=0)
        ax.set_xlim(-.6, 7.6)
        ax.set_ylabel("Probability mass")
        ax.grid(axis="y", alpha=.18)
        ax.set_axisbelow(True)
    axes[0].bar(x-.18, p, .35, color=INK, label="Old law P")
    axes[0].bar(x+.18, q, .35, color=TEAL, label="After one interval scaling Q")
    axes[0].legend(loc="upper left", frameon=False, fontsize=9)
    axes[0].set_title("All probabilities change; only three likelihood-ratio runs remain", loc="left", fontsize=11)
    common = np.minimum(p, q)
    axes[1].bar(x, common, .64, color=TEAL, label="Common mass")
    axes[1].bar(x, np.maximum(p-q, 0), .64, bottom=common, color=INK,
                label="Excess under P")
    axes[1].bar(x, np.maximum(q-p, 0), .64, bottom=common, color=WARM,
                label="Excess under Q")
    axes[1].legend(loc="upper left", frameon=False, fontsize=9)
    axes[1].set_xlabel("Coordinate (the shaded interval was doubled)")
    axes[1].set_xticks(x)
    axes[1].set_ylim(0, .29)
    axes[1].text(.98, .94, r"Overlap $=5/6$; minimum change probability $=1/6$",
                  transform=axes[1].transAxes, ha="right", va="top", fontsize=9)
    save(fig, "example")

    data = json.loads((ROOT / "results/experiments.json").read_text())
    verified = json.loads((ROOT / "results/verification.json").read_text())
    assert verified["passed"]
    rows = data["rows"]
    one = [row for row in rows if row["workload"] == "one_interval"]
    points = [row for row in rows if row["workload"] == "point_history"]
    ranges = [row for row in rows if row["workload"] == "range_history"]
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 3.0), constrained_layout=True)
    ax = axes[0]
    ax.loglog([z["n"] for z in one], [z["dense_coordinates"] for z in one],
              "s--", color=WARM, label="Dense coordinates scanned", base=2)
    ax.loglog([z["n"] for z in one], [z["compare_visits"] for z in one],
              "o-", color=TEAL, label="Synchronized node pairs", base=2)
    ax.set_xlabel("Number of coordinates n")
    ax.set_ylabel("Count per new pair")
    ax.set_title("One interval edit; three retained runs", fontsize=10)
    ax.legend(frameon=False, fontsize=8)
    ax.grid(alpha=.2)
    ax = axes[1]
    ax.loglog([z["k"] for z in points], [z["compare_visits"] for z in points],
              "o-", color=INK, label="Point edits: visited pairs", base=2)
    ax.loglog([z["k"] for z in ranges], [z["compare_visits"] for z in ranges],
              "s-", color=TEAL, label="Range edits: visited pairs", base=2)
    ax.loglog([z["k"] for z in points], [z["history_envelope"] for z in points],
              "--", color=WARM, label=r"$1+k\log_2(1+n/k)$", base=2)
    ax.set_xlabel("Combined history edits k")
    ax.set_ylabel("Synchronized node pairs")
    ax.set_title(f"Fixed universe n = {points[0]['n']:,}", fontsize=10)
    ax.legend(frameon=False, fontsize=8)
    ax.grid(alpha=.2)
    save(fig, "scaling")

    c = verified["counters"]
    largest = data["one_interval_largest"]
    rare = data["rare_residual"]
    unshared = data["unshared_equal"]
    tabrows = "\n".join(
        f"{z['n']:,} & {z['compare_visits']} & {z['runs']} & {z['new_cores']} & {z['dense_coordinates']:,} \\\\" for z in one)
    section = r"""\subsection{Exact functional and distribution verification}
The delivered run passed \textbf{TESTS standard-library unit tests}.
These include UPDATES branching updates checked against retained exact list
models, SCALARS scalar assertions against full-coordinate formulas, and
BOUNDS explicit frontier/history bounds. Edge cases include zero masses,
revived zero leaves, non-dyadic intervals, full-range actions, unrelated equal
roots, padding, threshold ties, and invalid inputs.

The strongest sampling check replaces the public Bernoulli primitive with an
exact branching oracle. It enumerates every positive-probability decision path
on a finite test case, multiplies the rational branch probabilities, and sums
the resulting output masses. A sentinel rejects any hidden randomness that
bypasses the primitive. This checks the actual program's complete probability
mass function against independently computed formulas, rather than relying on
empirical frequencies. The suite checked \textbf{PMFS complete sampling laws}
in PATHS decision executions, including PAIRS exhaustive three-atom maximal
coupling laws, TRANSFERS fixed-source refresh kernels, RESIDUALS threshold
residual laws, OVERLAPS threshold overlap laws, and MIXTURES mixture-coupling
laws. Checked and certified refresh paths are both covered. These finite
checks complement the proofs; they are not a formal verification of the
implementation for all inputs.

\subsection{Operation-count experiments}
The experiment scales one non-dyadic interval in a positive-weight baseline,
with weights $1+(13i\bmod17)$. The interval is
$[\lfloor n/3\rfloor,\lfloor2n/3\rfloor+1)$ and its factor is $2$.
Every normalized coordinate changes. Table~\ref{tab:measured} records actual
structural counters and the dense baseline's number of coordinates.
Initial marginal construction is excluded from pair preparation.

\begin{table}[ht]
\centering\small
\caption{Measured structural work for one interval edit. A visited node pair
is one execution of the synchronization routine. This is an operation-count
comparison, not a claim that a node visit and a dense coordinate have identical
wall-clock costs.}
\label{tab:measured}
\begin{tabular}{@{}rrrrr@{}}
\toprule
$n$ & Visited pairs $F$ & Retained runs & New update cores & Dense coordinates\\
\midrule
TABLE_ROWS
\bottomrule
\end{tabular}
\end{table}

At the largest tested size, $n=BIG_N$, pair construction visits BIG_F aligned
node pairs and retains three runs. The dense baseline enumerates BIG_N
coordinates. The tests also vary the number of point and range edits on both
branches; Figure~\ref{fig:scaling} reports the results. Every measured TV is
checked against an exact full-coordinate calculation.

\begin{figure}[ht]
\centering\includegraphics[width=\linewidth]{../figures/scaling.pdf}
\caption{Structural scaling. Left: a single range update. Right: different
combined histories, compared with the theorem's scale without fitting a
constant. The dashed curve is a reference shape, not a pointwise upper bound
with constant one.}
\label{fig:scaling}
\end{figure}

Two controls clarify the parameter. Global rescaling gives one comparison and
one run. Separately built identical laws on UNSHARED_N coordinates require
UNSHARED_F visits but coalesce to one run, confirming that the extraction cost
is structural. For uniform $P$ on RARE_N coordinates and $Q$ obtained by
doubling only coordinate zero,
\[
 \delta=\frac{n-1}{n(n+1)}.
\]
The conditional black-box residual rejection count has mean $1/\delta$,
approximately $n$. Direct residual sampling in the measured implementation
takes RARE_STEPS tree nodes per draw. This is a conditional-residual comparison,
not a claimed improvement over the generic coupler's constant unconditional
expected number of marginal calls.

\subsection{Reproduction records}
Verification receipts and their readable transcript are in
\path{results/verification.json} and \path{results/verification.txt}.
Measurements are in \path{results/measurements.csv} and
\path{results/experiments.json}. Verification receipts record SHA-256 hashes
of the implementation and tests. The experiment
JSON records platform and Python metadata and secondary wall-clock timings;
the conclusions above use exact correctness checks and structural counters.
No timing claim is made for the other Durable7 languages or for a production
implementation.
"""
    replacements = {
        "TESTS": verified["tests_run"], "UPDATES": c["branching_updates"],
        "SCALARS": c["atom_scan_scalar_comparisons"], "BOUNDS": c["frontier_history_bounds"],
        "PMFS": c["complete_sampling_pmfs"], "PATHS": c["enumerated_decision_executions"],
        "PAIRS": c["exhaustive_coupling_pairs"], "TRANSFERS": c["fixed_sample_transfer_kernels"],
        "RESIDUALS": c["threshold_residual_laws"], "OVERLAPS": c["threshold_overlap_laws"],
        "MIXTURES": c["mixture_coupling_laws"], "BIG_N": largest["n"],
        "BIG_F": largest["compare_visits"], "UNSHARED_N": unshared["n"],
        "UNSHARED_F": unshared["compare_visits"], "RARE_N": rare["n"],
        "RARE_STEPS": int(rare["steps_per_direct_sample"]),
    }
    for name, value in replacements.items():
        section = section.replace(name, f"{value:,}")
    section = section.replace("TABLE_ROWS", tabrows)
    (ROOT / "paper/validation.tex").write_text(section)
    print("Generated example and scaling figures, and paper/validation.tex")


if __name__ == "__main__":
    main()
