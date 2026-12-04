# MinorantTree: Fully Persistent Dynamic Isotonic Regression

This archive contains the paper, figures, and Python 3.11 reference implementation
for **MinorantTree**, a deterministic, fully persistent data structure for dynamic
weighted L2 (and universal Bregman-divergence) isotonic regression.

## Contents

- `minorant_tree.pdf` — Compiled paper (10 pages).
- `minorant_tree.tex` — LaTeX source for the paper.
- `fig_bridge.pdf`, `fig_benchmark.pdf` — Vector figures referenced by `minorant_tree.tex`.
- `minorant_tree.py` — Pure-Python fully persistent implementation (supports both `float` and exact `fractions.Fraction`).
- `test_minorant_tree.py` — Adversarial tests, 600-step exact-rational persistent fuzz tests, calibration accuracy tests, and scaling benchmarks against classical O(n) PAVA.

## Quick Verification

```bash
python3 test_minorant_tree.py
```

## Recompiling the Paper

```bash
pdflatex minorant_tree.tex && pdflatex minorant_tree.tex
```
