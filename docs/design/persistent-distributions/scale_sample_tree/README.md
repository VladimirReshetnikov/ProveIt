# ScaleSampleTree: Persistent Key-Ordered Weighted Sampling Tree

This archive contains the academic paper, figures, and zero-dependency Python 3 implementation of **ScaleSampleTree**, a fully persistent key-ordered AVL tree supporting:

- **$O(1)$ global weight scaling** (`scale_all`) and **$O(\log n)$ key-range weight scaling** (`scale_key_range`, including $c = 0$ namespace disabling)
- **Exact $O(r \log(n/r + 1) + 1)$ expected-time batch sampling with replacement** (`sample_batch(m)` — $O(n)$ independent of $m$ when $m \gg n$)
- **Zero-tree-allocation $O(\log n + r \log(n/r + 1))$ key-range batch & Poisson sampling** (`sample_range_batch`, `sample_range_poisson`)
- **Exact $O(r \log(n/r + 1) + 1)$ atomic Weighted Poisson sampling & removal** (`extract_poisson`)
- **$O(1)$ `total_weight`** and **$O(\log n)$ point operations** (`lookup`, `upsert`, `delete`, `range_weight`, `sample_one`) with zero overhead

## Contents

- `paper/scale_sample_tree_paper.pdf` — Compiled PDF paper
- `paper/scale_sample_tree_paper.tex` — LaTeX source
- `paper/fig_sst_architecture.pdf` — Architecture diagram
- `paper/fig_sst_benchmarks.pdf` — Empirical scaling benchmark figure
- `src/scale_sample_tree.py` — Core `ScaleSampleTree` + exact BTPE Binomial & Atkinson PA Poisson samplers
- `src/sst_baselines.py` — Persistent `StandardSumTreeBaseline` & Walker–Vose `AliasTableBaseline`
- `src/test_scale_sample_tree.py` — 3,000-op branching-persistence differential & Pearson chi-squared statistical test suite
- `src/benchmark_scale_sample_tree.py` — Reproducible scaling benchmark harness

## Quick Start

```bash
python3 src/test_scale_sample_tree.py
python3 src/benchmark_scale_sample_tree.py
```
