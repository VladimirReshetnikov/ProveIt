# SpineFingerTree: Persistent Measured Catenable Deques with O(log log n) Catenation

This archive contains the paper, figures, and Python 3.11 reference implementation
for **SpineFingerTree**, a purely functional measured catenable deque that
exponentially improves catenation over Hinze-Paterson Finger Trees from
O(log min(n1, n2)) to O(log log min(n1, n2)) amortized (and O(1) for equal-height
trees), while preserving O(1) amortized push/pop, O(1) monoidal measure and
reverse, and O(log min(i, n - i)) finger-search index and monoid-guided find_first.

## Contents

- `spine_finger_tree.pdf` — Compiled paper (6 pages).
- `spine_finger_tree.tex` — LaTeX source for the paper.
- `fig_spine_arch.pdf`, `fig_spine_benchmark.pdf` — Vector figures referenced by `spine_finger_tree.tex`.
- `spine_finger_tree.py` — Pure-Python implementation of `SpineFingerTree` and the reference Hinze-Paterson `BaseFT`.
- `test_spine_finger_tree.py` — 2,000-step persistent fuzz test and catenation scaling benchmarks up to size 2^512.

## Quick Verification

```bash
python3 test_spine_finger_tree.py
```

## Recompiling the Paper

```bash
pdflatex spine_finger_tree.tex && pdflatex spine_finger_tree.tex
```
