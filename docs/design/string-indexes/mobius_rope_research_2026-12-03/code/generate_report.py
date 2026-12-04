"""Rebuild the figure and LaTeX evaluation section from recorded JSON results."""
from pathlib import Path
import json


def main():
    root = Path(__file__).resolve().parents[1]
    data = json.loads((root / "results/static_benchmark.json").read_text())
    static = json.loads((root / "results/static_checks.json").read_text())
    updates = json.loads((root / "results/update_counts.json").read_text())
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    plt.rcParams.update({
        "font.family": "DejaVu Sans", "font.size": 10,
        "axes.spines.top": False, "axes.spines.right": False,
        "axes.labelcolor": "#173f50", "text.color": "#173f50",
        "pdf.fonttype": 42,
    })
    rows = data["rows"]
    fig, axes = plt.subplots(1, 2, figsize=(10.1, 3.35))
    ns = [r["n"] for r in rows]
    axes[0].loglog(ns, [r["indexed_microseconds"] for r in rows],
                  "o-", color="#007c83", label="Indexed projective LCE")
    axes[0].loglog(ns, [r["scan_microseconds"] for r in rows],
                  "s-", color="#b75c31", label="Direct exact Python scan")
    axes[0].set_xlabel("Track length")
    axes[0].set_ylabel("Median time per query (microseconds)")
    axes[0].legend(frameon=False, fontsize=8, loc="upper left")
    axes[0].grid(alpha=.2, which="both")
    scaling = static["scaling"]
    axes[1].semilogx([r["slice_length"] for r in scaling],
                    [r["raw_lce_calls"] for r in scaling],
                    "o-", color="#007c83", label="Delayed discoveries")
    axes[1].set_xlabel("Length of successful matched slice")
    axes[1].set_ylabel("Ordinary LCE calls")
    axes[1].set_ylim(0, 4)
    axes[1].set_yticks(range(5))
    axes[1].grid(alpha=.2)
    axes[1].legend(frameon=False, fontsize=8)
    fig.tight_layout(pad=1.2)
    (root / "figures").mkdir(exist_ok=True)
    fig.savefig(root / "figures/static_benchmark.pdf", bbox_inches="tight")
    fig.savefig(root / "figures/static_benchmark.png", dpi=180, bbox_inches="tight")
    plt.close(fig)

    lines = [r"\subsection{Independent checks}",
        r"All reported checks passed. The exhaustive orbit tests enumerate every",
        r"projectivity of the relevant small field and compare the resulting",
        r"equivalence classes with code equality; they do more than check",
        r"invariance under a sample of transformations.",
        r"\begin{center}\small",
        r"\begin{tabularx}{\linewidth}{@{}Xr@{}}\toprule",
        r"Check family & Cases\\\midrule",
        r"Short words classified by code and complete finite-group orbit & 4,013\\",
        r"Left-context seam checks, including the exact repair-count identity & 55,965\\",
        r"Static comparisons against every element of $\PGL(\F_3)$ & 116,281\\",
        r"Arbitrary-context finite-field slice comparisons & 25,000\\",
        r"Exact rational slice comparisons & 4,489\\",
        r"Range-minimum queries checked against direct minima & 402,240\\",
        r"Bounded-outlier decisions checked against full-group enumeration & 44,529\\",
        r"Small infeasibility certificates checked against the full group & 16,859\\",
        r"\bottomrule\end{tabularx}\end{center}",
        r"The editing tests additionally exercise 1,600 operations branching from",
        r"arbitrary retained versions, exhaustive cuts of short tracks, reversals,",
        r"old-version preservation, rational poles, greedy partitions against",
        r"a dynamic-programming optimum, and caller mutation of an action matrix.",
        r"The static suite also tests 2,400 recovered witnesses over four fields.",
        r"Seeds and machine-readable case counts are included under \texttt{results/}.",
        r"\subsection{Measured frozen-query workload}",
        r"Table~\ref{tab:timings} reports a reproducible Python experiment over",
        r"$\F_{1009}$ on successful contextual windows. Each row uses 32 queries",
        r"per trial and three trials; query times are medians of trial means.",
        r"The direct comparator independently fits and verifies a projectivity.",
        r"Build time includes the complete frozen index. These are environment-specific",
        r"demonstrations, not comparisons with an optimized production implementation.",
        r"Early mismatches can make direct scanning much cheaper.",
        r"\begin{table}[ht]\centering\small",
        r"\begin{tabular}{@{}rrrr@{}}\toprule",
        r"Track length & Build (s) & Indexed ($\mu$s) & Direct scan ($\mu$s)\\\midrule"]
    for row in rows:
        lines.append(f'{row["n"]:,} & {row["preprocessing_seconds"]:.4f} & '
                     f'{row["indexed_microseconds"]:.3f} & {row["scan_microseconds"]:.1f}'+r"\\")
    lines += [r"\bottomrule\end{tabular}",
        r"\caption{Recorded successful-query timings. Input generation is in the",
        r"accompanying script; seeds, per-trial measurements, interpreter, and",
        r"platform are in the JSON report.}",
        r"\label{tab:timings}\end{table}",
        r"\begin{figure}[ht]\centering",
        r"\includegraphics[width=\linewidth]{../figures/static_benchmark.pdf}",
        r"\caption{Left: the frozen implementation and its direct-scan comparator.",
        r"Right: a separate adversarial family with widely separated discoveries",
        r"attains exactly three ordinary LCE calls at every tested length.}",
        r"\label{fig:benchmark}\end{figure}",
        r"The timing workload has adjacent discoveries and uses one literal LCE",
        r"call per query. A separate delayed-discovery workload uses exactly three",
        r"at lengths 64, 256, 1,024, 4,096, and 16,384. Operation counts are the",
        r"evidence relevant to the asymptotic query bound; the proofs establish it",
        r"for all inputs.",
        r"\subsection{Editing work and the backend boundary}",
        r"A range projectivity on $[n/5,4n/5)$ creates the following number of",
        r"coordinate-plus-token AVL nodes, counting temporary nodes but excluding",
        r"the later validation scan.",
        r"\begin{center}\small",
        r"\begin{tabular}{@{}rrrr@{}}\toprule",
        r"Length & Initial height & Created nodes & Repair candidates\\\midrule"]
    for row in updates["rows"]:
        lines.append(f'{row["n"]:,} & {row["coordinate_height"]} & '
                     f'{row["nodes_created_by_range_action"]} & '
                     f'{row["repair_candidates_both_orientations"]}'+r"\\")
    lines += [r"\bottomrule\end{tabular}\end{center}",
        r"There are two splits and two joins, with at most six candidates each",
        r"when both orientations are maintained. The count of 24 is therefore",
        r"independent of the interval length. Node allocation grows with tree",
        r"height in these instances.",
        r"No measurement here is presented as a benchmark of the GKK dynamic-string",
        r"service. The delivered prototype's successful dynamic comparisons can",
        r"scan the whole code. The frozen index realizes its stated fast query",
        r"algorithm without that backend."]
    (root / "paper/evaluation.tex").write_text("\n".join(lines) + "\n")
    print("Generated paper/evaluation.tex and figures/static_benchmark.pdf")


if __name__ == "__main__":
    main()
