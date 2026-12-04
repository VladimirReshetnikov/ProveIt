# FusionSpineDeque: Persistent Catenable Deques with O(log n / log log n) Indexed Access

This archive contains the paper, figure, and Python 3.11 reference implementation
for **FusionSpineDeque**, a fully persistent Word-RAM catenable deque achieving:

- `index(i)` : O(log min(i, n - i) / log log n) worst-case (matching the
  Patrascu-Demaine cell-probe lower bound, strictly faster than O(log n))
- `push_left` / `push_right` / `pop_left` / `pop_right` : O(1) amortized
- `concat(D1, D2)` : O(log^(1/5) n) amortized (strictly sub-logarithmic)

## Contents

- `fusion_spine_deque.pdf` — Compiled paper (4 pages).
- `fusion_spine_deque.tex` — LaTeX source.
- `fig_fusion_scaling.pdf` — Vector height-scaling plot.
- `fusion_spine_deque.py` — Pure-Python implementation with exact 2-pass SWAR `FusionRouter`.
- `test_fusion_spine_deque.py` — 18,688-query 64-bit SWAR router verification, 2,400-step persistent fuzz tests, and height scaling benchmarks.

## Quick Verification

```bash
python3 test_fusion_spine_deque.py
```
