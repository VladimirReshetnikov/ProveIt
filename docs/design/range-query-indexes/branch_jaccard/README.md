# BranchJaccard: Online Fully Persistent Range Set-Intersection & Jaccard Index

A purely combinatorial, deterministic, fully persistent data structure for
exact cross-version range set-algebra queries over branching histories of
fixed-length arrays A_v[0..n-1].

## Supported Operations (U = O(n) updates, m = Theta(n^{1/4}), B = T = Theta(n^{3/4}))
- get(v, i):                               O(1) worst-case
- update(v, i, x) -> v' (branching):       O(n^{3/4}) amortized (O(1) non-checkpoint)
- range_distinct(v, l, r):                 O(n^{3/4} log n) worst-case
- range_intersect(v1, l1, r1, v2, l2, r2): O(n^{3/4} log n) worst-case
- range_union / range_sym_diff:            O(n^{3/4} log n) worst-case
- range_jaccard / range_subset:            O(n^{3/4} log n) worst-case
- Static regime (U = 0, m = n^{1/3}):      O(n^{2/3} log n) query, O(n^{4/3}) build

## Contents
- `paper/branch_jaccard_paper.pdf`  — Compiled academic paper
- `paper/branch_jaccard_paper.tex`  — LaTeX source
- `paper/fig_bj_architecture.pdf`   — Vector architecture diagram
- `paper/fig_bj_benchmarks.pdf`     — Vector empirical scaling plots
- `src/branch_jaccard.py`           — Zero-dependency Python 3.10+ implementation
- `src/test_branch_jaccard.py`      — 1,300+ cross-version branching differential tests
- `src/benchmark_branch_jaccard.py` — Scaling benchmark suite & figure generator

## Running Tests & Benchmarks
```bash
cd src
python3 test_branch_jaccard.py
python3 benchmark_branch_jaccard.py   # requires matplotlib & numpy for figure regeneration
```

## Recompiling the Paper
```bash
cd paper
pdflatex branch_jaccard_paper.tex
pdflatex branch_jaccard_paper.tex
```
