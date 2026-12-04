"""Create publication figures and LaTeX result tables from recorded counts."""
from pathlib import Path
import csv
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter

ROOT = Path(__file__).resolve().parents[1]


def main():
    art = ROOT / "artifacts"
    report = json.loads((art / "validation_summary.json").read_text())
    moments = json.loads((art / "graded_moments_results.json").read_text())
    counts = json.loads((art / "complexity_summary.json").read_text())
    if not report["all_passed"] or not counts["successful"] or moments["status"] != "passed":
        raise SystemExit("Refusing to render failed validation as a successful result.")
    rows = list(csv.DictReader((art / "complexity.csv").open(newline="")))
    def selected(op):
        return [row for row in rows if row["operation"] == op]
    whole = selected("whole_gauge")
    interval = selected("interval_gauge")
    split = selected("split_reconcat")
    point = selected("point_query_after_gauge")
    ranged = selected("range_query_after_gauge")
    n = [int(row["n"]) for row in whole]
    navy, teal, coral, gray = "#18324A", "#087F8C", "#B75D42", "#526271"
    plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9,
                         "axes.labelcolor": navy, "text.color": navy,
                         "axes.edgecolor": "#A2AEB8", "axes.titleweight": "bold",
                         "pdf.fonttype": 42, "ps.fonttype": 42})
    fig, ax = plt.subplots(1, 2, figsize=(10.4, 3.6), constrained_layout=True)
    eager = [int(row["eager_matrix_multiplications"]) for row in whole]
    measured = [i for i, row in enumerate(whole) if row["eager_execution"] == "measured"]
    ax[0].plot(n, eager, "--", color=coral, linewidth=1.3, alpha=.65)
    ax[0].plot([n[i] for i in measured], [eager[i] for i in measured],
               "o-", color=coral, label="Explicit factor update (executed)")
    analytic = [i for i in range(len(n)) if i not in measured]
    ax[0].scatter([n[i] for i in analytic], [eager[i] for i in analytic],
                  facecolor="white", edgecolor=coral, marker="s", zorder=5,
                  label="Explicit count (analytic)")
    ax[0].plot(n, [int(row["matrix_multiplications"]) for row in whole],
               "o-", color=teal, label="GaugeChain")
    ax[0].set_yscale("log", base=2)
    ax[0].set_title("Whole-sequence action", loc="left", pad=10)
    ax[0].set_ylabel("Dense matrix multiplications")
    ax[0].legend(loc="upper left", fontsize=7.6, frameon=False)
    ax[1].plot(n, [int(row["allocations"]) for row in interval],
               "o-", color=navy, label="Interval action")
    ax[1].plot(n, [int(row["allocations"]) for row in split],
               "s-", color=teal, label="Split and rejoin")
    ax[1].plot(n, [int(row["allocations"]) for row in whole],
               "^-", color=coral, label="Whole action")
    ax[1].set_title("Fresh rope nodes", loc="left", pad=10)
    ax[1].set_ylabel("Allocations per operation")
    ax[1].legend(loc="upper left", fontsize=8, frameon=False)
    for a in ax:
        a.set_xscale("log", base=2)
        a.set_xticks(n)
        a.set_xticklabels([f"{v:,}" for v in n], rotation=30, ha="right")
        a.set_xlabel("Sequence length n")
        a.grid(axis="y", color="#DDE4E8", linewidth=.6)
        a.spines[["top", "right"]].set_visible(False)
        a.tick_params(labelsize=8, colors=gray)
    figdir = ROOT / "paper" / "figures"
    figdir.mkdir(exist_ok=True)
    fig.savefig(figdir / "operation_counts.pdf")
    fig.savefig(figdir / "operation_counts.png", dpi=180)
    plt.close(fig)

    v = report["independent_validation"]
    table_rows = []
    for a,b,c,d in zip(whole, interval, point, ranged):
        table_rows.append(" & ".join([f"{int(a['n']):,}", a["allocations"],
                         a["matrix_multiplications"], b["allocations"],
                         c["node_visits"], d["node_visits"]]) + r" \\")
    text = r"""\subsection{Observed validation results}

The final recorded core suite passed all \textbf{%d} test groups, including
%s independent algebra cases, %s newly produced randomized versions,
%s retained-version checks, and %s independent range-product checks.
It also checked %s successive whole actions with bounded tag storage and
a self-concatenated sequence of $2^{20}$ factors. The validation runner
passed both executable examples after the core suite.

The separate extension experiment passed %s scenarios over %s parameter
configurations, checking %s equalities and %s scalar moment comparisons.
It covers $m=2,3,4$, $r=0,1,2$, $K=0,1,2$, the integers, and residue
rings modulo $1,2,5,8,12,97$. It checks the direct and two-stage moment
formulas, origin shifts, composition, inversion, and the reverse-and-adjoint
identity. These are finite deterministic checks, not a formal proof assistant.

\subsection{Structural complexity probes}

The probes use $m=3,r=1$ over $\mathbb Z/1{,}000{,}003\mathbb Z$,
deterministic dense factors, and sizes from $32$ through $32{,}768$.
Some factors have repeated rows. Interval actions use
$[\lfloor n/3\rfloor,\lfloor2n/3\rfloor+1)$ on an already tagged source.
The measured counts are in Table~\ref{tab:counts}; the full CSV includes
tag composition, shifting, evaluation, inversion, and polynomial-operation
counters as well.

\begin{table}[ht]
\centering\small
\begin{tabular}{@{}rrrrrr@{}}
\toprule
$n$ & Whole & Whole & Interval & Point & Range \\
    & nodes & matrix products & nodes & visits & visits \\
\midrule
%s
\bottomrule
\end{tabular}
\caption{Actual structural counts. Whole actions allocate one node and
use two dense matrix products at every tested size. Point and range queries
allocate zero rope nodes. Visits count recursive calls, not scalar operations.}
\label{tab:counts}
\end{table}

At each size, a second action on an already tagged root still allocates
one node and uses two dense matrix products; it additionally composes one
bounded tag. One hundred distinct sibling actions from the same retained
tagged source allocate exactly one hundred nodes and use two hundred dense
matrix products, at every tested size. There are no acted-leaf allocations
for these whole-root actions. The seven variable coefficient slots never
become a history list. The implementation also stores three fixed diagonal
units, so its generic coefficient-capacity diagnostic is ten.

After measurement, the probe checks exact values and retained versions and
applies conservative logarithmic regression guards. The eager comparator
is executed through $n=8192$. Larger eager counts and the eager sibling
comparator are explicitly marked analytical in the CSV. Finite measurements
and regression guards do not establish asymptotic optimality.

\clearpage
\begin{figure}[ht]
\centering
\includegraphics[width=\linewidth]{figures/operation_counts.pdf}
\caption{Operation counts, not timing ratios. Left: only the dense
matrix-multiplication counter for a whole action. The eager factor-by-factor
baseline is executed through $n=8192$; its final hollow point is the
analytical count $2n$. Tag arithmetic is separately recorded in the CSV.
Right: fresh rope nodes for interval action, split/rejoin, and whole action.
All GaugeChain points are measured.}
\label{fig:counts}
\end{figure}

""" % (v["tests_run"], f"{v['algebra_cases']:,}", f"{v['randomized_mutations']:,}",
          f"{v['retained_version_checks']:,}", f"{v['independent_range_checks']:,}",
          f"{v['long_history_actions']:,}", f"{moments['scenarios']:,}",
          f"{moments['parameter_configurations']:,}",
          f"{moments['checked_equalities']:,}",
          f"{moments['moment_scalar_comparisons']:,}", "\n".join(table_rows))
    (ROOT / "paper" / "results.tex").write_text(text)
    print("Rendered paper/figures/operation_counts.pdf and paper/results.tex")


if __name__ == "__main__":
    main()
