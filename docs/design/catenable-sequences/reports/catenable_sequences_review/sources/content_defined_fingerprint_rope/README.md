# Content-Defined Fingerprint Rope (CDFR)

A fully persistent, branching-safe string/sequence rope combining content-defined
bounded-fanout B-tree chunking with dual Mersenne-prime forward/backward
polynomial fingerprints.

## Asymptotic Complexity (n = string length, d = edited regions)
- equals(R1, R2):                      O(1) w.c. (w.h.p. >= 1 - n * 2^-92)
- char_at / split / concat / delete:   O(log n) w.c. (even on periodic strings)
- insert(i, s):                        O(log n + |s|) w.c.
- substring_equals / is_palindrome:    O(log n) w.c. (O(1) heap allocation)
- lcp / compare / first_diff:          O(log n) expected / O(log^2 n) w.c.
- content_diff(R1, R2) (shift-inv.):   O(d log n) expected

## Contents
- `paper/cdfr_paper.pdf`              — Compiled academic paper
- `paper/cdfr_paper.tex`              — LaTeX source
- `paper/fig_cdfr_architecture.pdf`   — Vector architecture diagram
- `paper/fig_cdfr_benchmarks.pdf`     — Vector empirical benchmark plots
- `src/cdfr.py`                       — Zero-dependency Python 3.10+ implementation
- `src/cdfr_baselines.py`             — Standard persistent AVL rope baseline
- `src/test_cdfr.py`                  — 2,000-op branching-persistence differential test suite
- `src/benchmark_cdfr.py`             — Scaling benchmark suite & figure generator

## Running Tests & Benchmarks
```bash
cd src
python3 test_cdfr.py
python3 benchmark_cdfr.py   # requires matplotlib & numpy for figure regeneration
```

## Recompiling the Paper
```bash
cd paper
pdflatex cdfr_paper.tex
pdflatex cdfr_paper.tex
```
