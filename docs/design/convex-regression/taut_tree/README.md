# TautTree: Fully Persistent Dynamic 1D Total Variation Denoising & Weighted Fused Lasso

This archive contains the paper, figures, and Python 3.11 reference implementation
for **TautTree**, a deterministic, fully persistent data structure for dynamic
weighted 1D Total Variation denoising / weighted 1D Fused Lasso.

## Contents

- `taut_tree.pdf` — Compiled paper (7 pages).
- `taut_tree.tex` — LaTeX source for the paper.
- `fig_hourglass.pdf`, `fig_taut_benchmark.pdf` — Vector figures referenced by `taut_tree.tex`.
- `taut_tree.py` — Pure-Python fully persistent implementation (supports both `float` and exact `fractions.Fraction`).
- `test_taut_tree.py` — Adversarial tests, 800-step exact-rational KKT + reference-solver fuzz tests, denoising accuracy tests, and scaling benchmarks against the classical O(n) Taut-String funnel solver.

## Quick Verification

```bash
python3 test_taut_tree.py
```

## Recompiling the Paper

```bash
pdflatex taut_tree.tex && pdflatex taut_tree.tex
```
