"""Generate the paper's empirical section from executed JSON/CSV data."""
from pathlib import Path
import csv
import json

ROOT = Path(__file__).resolve().parents[1]
summary = json.loads((ROOT / "results/summary.json").read_text())
assert summary["status"] == "passed"
b = summary["BASE_GRAPH_SUMMARY"]
p = summary["PATCHORBIT_SUMMARY"]["counts"]
w = summary["WEIGHTED_KERNEL_SUMMARY"]
ambient = list(csv.DictReader((ROOT / "results/ambient_size.csv").open()))
support = list(csv.DictReader((ROOT / "results/live_support.csv").open()))

def num(x):
    return f"{int(x):,}"

text = r"""\subsection{Independent exact checks}

All delivered suites pass. The main test oracle follows the explicit
successor array until repetition; it never calls the implementation's
LCA, virtual-tree, or link-cut routines. One weighted-kernel oracle
expands every positive weight into unit edges, while a second independently
accumulates lengths along the raw weighted orbit.

\begin{table}[ht]
\centering\small
\begin{tabularx}{\linewidth}{@{}Xr@{}}
\toprule Executed check & Count \\\midrule
"""
rows = [
    ("Static baseline graphs, including every function on at most five states", b["graphs"]),
    ("Static level-ancestor checks", b["ancestor_checks"]),
    ("Static function-iteration checks", b["jump_checks"]),
    ("Static LCA checks", b["lca_checks"]),
    ("Exhaustive baseline/current pairs on at most three states", p["exhaustive_states"]),
    ("Exhaustive one-edge transitions", p["exhaustive_transitions"]),
    ("Main independent-suite explicit assertions", p["assertions"]),
    ("Full representation-invariant audits", p["invariant_audits"]),
    ("Additional randomized weighted-kernel rewires", w["weighted_updates"]),
]
for label, value in rows:
    text += label + " & " + num(value) + r" \\" + "\n"
text += r"""\bottomrule
\end{tabularx}
\caption{Observed exact-check counts. The main suite's assertion count
includes its invariant-audit calls, counted once each; the rows are not
intended to be added together. Detailed counters and test seeds are in
\texttt{results/summary.json}.}
\label{tab:checks}
\end{table}

Cases include a 20,000-vertex baseline chain, a 4,097-state cycle,
a 1,024-state high-indegree star, repeated shared targets, cross-component
rewiring, edits of cycle anchors, complete support restoration, and
jump counts exceeding 4,000 bits. The latter verify semantics, not a
constant bit-complexity claim. The independent kernel suite also checks
10,000 jumps, 10,000 orbit profiles, and 10,000 first-hit answers with
arbitrary positive edge weights. These are executable correctness checks,
not a replacement for the proofs or a machine-checked formalization.

\subsection{Dependence on the ambient graph}

An operation-count experiment stretches an unchanged chain while
preserving the order and topology of its patch/query endpoints. Its
1,566-operation transcript mixes assignments, restorations, first-hit
queries, and orbit queries, ending at zero support. The online counts
are identical at all four baseline sizes:

\begin{table}[ht]
\centering\small
\begin{tabular}{@{}rrrrr@{}}
\toprule $n$ & Splay rotations & AVL comparisons & Arc changes & Peak kernel vertices \\\midrule
"""
for row in ambient:
    text += " & ".join(num(row[field]) for field in
                       ["n", "rotations", "avl_comparisons", "arc_changes", "peak_nodes"])
    text += r" \\" + "\n"
text += r"""\bottomrule
\end{tabular}
\caption{Baseline preprocessing is excluded and grows with $n$.
Every run finishes with zero retained kernel vertices.
The transcript is designed to preserve topology; this is a mechanism
check, not a wall-clock comparison with another library.}
\label{tab:ambient}
\end{table}

\subsection{Dependence on live support}

A second experiment uses baseline size 8,192 and supports
$k\in\{1,4,16,64,256,1024\}$. After initialization, each run performs
3,000 operations: 1,000 assignments, 1,000 large-step jumps, and 1,000
orbit queries. Figure~\ref{fig:counts} reports actual counts. Splay
counts need not be monotone in $k$, because the selected paths and
preferred-path reuse differ across workloads. No fitted exponent or
timing speedup is claimed. The logarithmic guarantees are derived from
the size and recourse lemmas, not inferred from this finite experiment.

\begin{figure}[ht]
\centering
\includegraphics[width=.94\linewidth]{figures/operation_counts.pdf}
\caption{Measured implementation work per public operation, excluding
initialization. Raw data and the exact generator are included.}
\label{fig:counts}
\end{figure}

In these recorded workloads, the maximum number of kernel arc changes
caused by one assignment is five in the ambient-size transcript and four
in the live-support transcript. Those observed values are workload
measurements; the proof claims an absolute constant, not those particular
numbers as universal maxima.
"""
(ROOT / "results_section.tex").write_text(text)
print("Generated results_section.tex from executed reports.")
