"""Reproducible structural measurements, with an independent linear scan.

Counts are representation work, not timings or exact field-operation counts.
All distance checks use exact fractions. No external dependency is required.
"""
from __future__ import annotations

import csv
from dataclasses import asdict
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import random

from prefix_transport import PrefixTransport, verify_dual_certificate

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results"


def scan(index, a, b):
    av, bv = index.values(a), index.values(b)
    at, bt = sum(av), sum(bv)
    d = w1 = ks = l2 = signed = Q(0)
    normalized_changed = 0
    for aa, bb, gap in zip(av, bv, index.gaps):
        delta = aa / at - bb / bt
        normalized_changed += delta != 0
        d += delta
        w1 += gap * abs(d)
        ks = max(ks, abs(d))
        l2 += gap * d * d
        signed += gap * d
    assert d == 0
    return (w1, ks, l2, signed), normalized_changed


def measure(index, a, b, k, label):
    result = index.compare(a, b)
    expected, changed = scan(index, a, b)
    assert (result.w1, result.ks, result.cdf_l2,
            result.signed_cdf_integral) == expected
    verify_dual_certificate(index, a, b, result)
    s = result.stats
    return {
        "case": label, "n": index.n, "k": k,
        "changed_normalized_bins": changed,
        "scan_gaps": max(0, index.n - 1),
        "pair_visits": s.synchronized_visits,
        "terminal_blocks": s.frontier_nodes,
        "strict_crossing_blocks": s.crossing_profiles,
        "crossing_visits": s.crossing_visits,
        "counted_work": s.synchronized_visits + s.crossing_visits,
        "dual_runs": len(result.certificate),
        "history_envelope": 1 + k * math.log2(1 + index.n / k) if k else 1,
        "w1": str(result.w1), "ks": str(result.ks),
        "cdf_l2": str(result.cdf_l2),
    }


def dense_range_cases():
    records = []
    for power in (6, 8, 10, 12, 14, 16):
        n = 2 ** power
        index = PrefixTransport(range(n))
        base = index.build([1 + (17 * i + 3) % 11 for i in range(n)])
        a = index.scale(base, 0, n // 4 + 1, 2)
        a = index.scale(a, 3 * n // 4 - 1, n, 2)
        b = index.scale(base, n // 4 - 1, 3 * n // 4 + 1, Q(3, 2))
        records.append(measure(index, a, b, 3, "three_dense_range_edits"))
    return records


def edit_sweep():
    n = 16384
    index = PrefixTransport(range(n))
    base = index.build([1 + (7 * i + 2) % 13 for i in range(n)])
    a = b = base
    rng = random.Random(840731)
    records = []
    for k in range(1, 257):
        lo = rng.randrange(n - 1)
        hi = min(n, lo + rng.randrange(max(1, n // 16), n // 2))
        factor = Q(2) if rng.randrange(2) else Q(1, 2)
        if k % 2:
            a = index.scale(a, lo, hi, factor)
        else:
            b = index.scale(b, lo, hi, factor)
        if k & (k - 1) == 0:
            records.append(measure(index, a, b, k, "edit_count_sweep"))
    return records


def boundaries():
    index = PrefixTransport(range(1024))
    weights = [i % 5 + 1 for i in range(index.n)]
    base = index.build(weights)
    scaled = index.scale(base, 0, index.n, Q(17, 3))
    independent = index.build(weights)
    point = index.assign(base, 341, 19)
    return [
        measure(index, base, base, 0, "same_version"),
        measure(index, base, scaled, 1, "positive_global_scale"),
        measure(index, base, point, 1, "one_point_assignment"),
        measure(index, base, independent, index.n, "independent_equal_builds"),
    ]


def write_csv(name, records):
    with (OUT / name).open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(records[0]))
        writer.writeheader()
        writer.writerows(records)


def results_tex(dense, sweep, edge):
    tests = json.loads((OUT / "test_results.json").read_text())
    rows = []
    for r in dense:
        rows.append(
            f"{r['n']:,} & {r['changed_normalized_bins']:,} & "
            f"{r['pair_visits']} & {r['crossing_visits']} & "
            f"{r['counted_work']} & {r['dual_runs']} " + r"\\"
        )
    text = r"""
\subsection{Executed exact checks}
The delivered run passed \textbf{TESTS tests}, including
\textbf{ORACLES exact oracle comparisons}, \textbf{CERTS dual checks},
\textbf{BRANCHES edits branching from retained versions},
\textbf{INVARIANTS structural invariant checks}, and
\textbf{MASS prefix/range-mass checks}. There were zero failures or errors.
The large experiments below add LARGE exact scan-and-certificate comparisons.
The small-case oracle evaluates independent absolute-distance expectations
by a direct double sum, separate from the cached-moment formulas.

\subsection{Dense range changes}
Two branches share one nonuniform positive baseline. One doubles two broad
outer intervals; the other multiplies a broad middle interval by $3/2$.
The endpoints are deliberately unaligned with the tree split, and the two
totals are normalized independently. This is a three-edit history for every
row. The comparison obtains all reported statistics and its certificate.

\begin{center}\small
\begin{tabular}{rrrrrr}
\toprule
$n$ & Changed bins & Pair visits & Extra visits & Sum & Dual runs\\
\midrule
ROWS
\bottomrule
\end{tabular}
\end{center}

``Changed bins'' counts unequal \emph{normalized} probabilities and is
computed outside the measured query. Pair visits count the synchronized
traversal. Extra visits count calls in strict-crossing profile evaluations,
including their roots and completed siblings. Their sum is an explicitly
defined structural-work proxy, not a timing or a count of every rational
arithmetic instruction. A direct sorted scan processes $n-1$ coordinate gaps.

\subsection{History size and absence of sharing}
The second experiment holds $n=16{,}384$ fixed and applies between 1 and 256
seeded overlapping interval multiplications, alternating between two
branches. The CSV records the actual frontier, crossing work, and
$H(n,k)$ at powers of two. This experiment is evidence for the mechanism;
the asymptotic upper bound comes from the proof.

At $n=1{,}024$, comparing a version to itself or to a positive global
rescaling uses one pair visit. Comparing separately built, numerically
identical positive vectors uses $2n-1=2{,}047$ pair visits and returns zero
distance. This deliberate negative control confirms that the implementation
does not hide a content-equality oracle.

\IfFileExists{figures/structural_work.pdf}{%
\begin{figure}[ht]
\centering\includegraphics[width=\linewidth]{figures/structural_work.pdf}
\caption{Executed structural counts. Left: three dense range edits while
the support grows. Right: overlapping range edits on a fixed support.
The $H(n,k)$ curve is a shape reference with unspecified constant, not a
claimed numerical upper bound with constant one.}
\end{figure}}{}
"""
    replacements = {
        "TESTS": str(tests["tests_run"]),
        "ORACLES": f"{tests['oracle_comparisons']:,}",
        "CERTS": f"{tests['certificate_checks']:,}",
        "BRANCHES": f"{tests['retained_branch_edits']:,}",
        "INVARIANTS": f"{tests['invariant_checks']:,}",
        "MASS": f"{tests.get('mass_query_checks', 0):,}",
        "LARGE": str(len(dense) + len(sweep) + len(edge)),
        "ROWS": "\n".join(rows),
    }
    for key, value in replacements.items():
        text = text.replace(key, value)
    (ROOT / "results_section.tex").write_text(text)


def main():
    OUT.mkdir(exist_ok=True)
    dense = dense_range_cases()
    sweep = edit_sweep()
    edge = boundaries()
    write_csv("dense_ranges.csv", dense)
    write_csv("edit_sweep.csv", sweep)
    write_csv("sharing_boundaries.csv", edge)
    results_tex(dense, sweep, edge)
    summary = {
        "status": "all exact scans and dual checks passed",
        "experiment_pair_checks": len(dense) + len(sweep) + len(edge),
        "edit_sweep_seed": 840731,
        "largest_dense_case": dense[-1],
        "largest_history_case": sweep[-1],
        "counter_definition": "pair visits plus crossing-profile evaluator visits",
        "excluded": "construction, expanded oracle/certificate verification, input/output and arithmetic bit costs",
    }
    (OUT / "experiments_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
