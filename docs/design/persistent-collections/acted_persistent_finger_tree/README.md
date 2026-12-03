# Acted Persistent Finger Tree (APFT)

A novel fully persistent, branching-safe measured 2-3 finger tree supporting:
- O(1) worst-case peek_front, peek_back, measure_all, apply_all (even non-invertible), reverse
- O(1) amortized push_front, push_back, pop_front, pop_back (under arbitrary persistent branching)
- O(log min(|A|, |B|)) amortized concat
- O(log min(i, n - i)) amortized get (O(1) heap space), set, split_at
- O(log(min(l, n - l) + 1) + log(min(r - l, n - r) + 1)) <= O(log n) amortized apply_range & reverse_range
- O(log n) zero-allocation query_range (finger-localized near endpoints)

## Contents
- `paper/apft_paper.pdf`        — Compiled academic paper
- `paper/apft_paper.tex`        — LaTeX source
- `paper/fig_architecture.pdf`  — Vector architecture diagram (referenced by `apft_paper.tex`)
- `paper/fig_benchmarks.pdf`    — Vector empirical benchmark plots (referenced by `apft_paper.tex`)
- `src/apft.py`                 — Zero-dependency Python 3.10+ implementation + 4 concrete algebras
- `src/baselines.py`            — PersistentImplicitAVL & StandardFingerTreeBaseline
- `src/test_apft.py`            — 9,000-op branching-persistence differential test suite
- `src/benchmark_apft.py`       — Scaling benchmark suite & figure generator

## Running Tests & Benchmarks
```bash
cd src
python3 test_apft.py
python3 benchmark_apft.py   # requires matplotlib & numpy for figure regeneration
```

## Recompiling the Paper
```bash
cd paper
pdflatex apft_paper.tex
pdflatex apft_paper.tex
```
