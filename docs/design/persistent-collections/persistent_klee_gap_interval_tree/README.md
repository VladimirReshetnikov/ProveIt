# Persistent Klee-Gap Interval Tree (PKGIT)

A fully persistent, dynamic-coordinate interval aggregation and gap-search data
structure built on a path-copied elementary-segment AVL tree with
reference-counted endpoint coalescing and a shift-invariant minimum-coverage
gap monoid.

## Asymptotic Complexity (n = active intervals, arbitrary dynamic coordinates)
- insert(l, r, w) / delete(l, r, w):          O(log n) worst-case (tree size <= 2n - 1)
- klee_measure() / peak_overlap():            O(1) worst-case
- longest_internal_free_gap():                O(1) worst-case
- stab(x) (count & total weight):             O(log n) worst-case
- klee_measure_range(a, b):                   O(log n) worst-case
- peak_overlap_range(a, b):                   O(log n) worst-case
- longest_free_gap_range(a, b):               O(log n) worst-case
- earliest_free_slot(a, b, min_len):          O(log n) worst-case
- earliest_min_conflict_slot(a, b, min_len):  O(log n) worst-case

## Contents
- `paper/pkgit_paper.pdf`             — Compiled academic paper
- `paper/pkgit_paper.tex`             — LaTeX source
- `paper/fig_pkgit_architecture.pdf`  — Vector architecture diagram
- `paper/fig_pkgit_benchmarks.pdf`    — Vector empirical benchmark plots
- `src/pkgit.py`                      — Zero-dependency Python 3.10+ implementation
- `src/pkgit_baselines.py`            — Persistent max-high augmented interval tree baseline
- `src/test_pkgit.py`                 — 2,500-op branching-persistence differential test suite
- `src/benchmark_pkgit.py`            — Scaling benchmark suite & figure generator

## Running Tests & Benchmarks
```bash
cd src
python3 test_pkgit.py
python3 benchmark_pkgit.py   # requires matplotlib & numpy for figure regeneration
```

## Recompiling the Paper
```bash
cd paper
pdflatex pkgit_paper.tex
pdflatex pkgit_paper.tex
```
