# Persistent Monotone-Action Priority Search Queue (`MonotonePSQ`)

This archive contains the academic paper, figures, and zero-dependency Python 3 implementation of **MonotonePSQ**, a persistent key-ordered priority search queue supporting:

- **$O(1)$ worst-case global monotone priority transformations** (`transform_all`)
- **$O(\log n)$ worst-case key-range monotone priority transformations** (`transform_key_range`)
- **$O(r \log(n/r + 1) + 1)$ pruned join-based batch threshold eviction** (`extract_at_most`, `extract_range_at_most`)
- **$O(1)$ minimum queries**, **zero-allocation reads** (`lookup`, `range_min`, `at_most`), and **$O(\log n)$ persistent point updates** (`upsert`, `delete`, `adjust_priority`)

## Contents

- `paper/monotone_psq_paper.pdf` — Compiled PDF paper
- `paper/monotone_psq_paper.tex` — LaTeX source
- `paper/fig_mpsq_architecture.pdf` — Architecture diagram
- `paper/fig_mpsq_benchmarks.pdf` — Empirical scaling benchmark figure
- `src/monotone_psq.py` — Core `MonotonePSQ` and `AffineClampAction` implementation
- `src/mpsq_baselines.py` — Persistent `StandardPSQBaseline` for differential testing and benchmarking
- `src/test_monotone_psq.py` — 3,000-operation randomized branching-persistence differential test suite
- `src/benchmark_monotone_psq.py` — Reproducible scaling benchmark harness

## Quick Start

```bash
python3 src/test_monotone_psq.py
python3 src/benchmark_monotone_psq.py
```
