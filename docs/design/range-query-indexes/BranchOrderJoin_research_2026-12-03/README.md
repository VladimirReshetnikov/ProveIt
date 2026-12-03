# BranchOrderJoin

Research package — 3 December 2026.

A deterministic fully persistent fixed-length ordered-array index for exact range dominance joins, three-way comparison counts, subarray inversion counts, point assignments, and atomic bulk assignments. The signed-dominance compiler uses the identity `D(delta,new)+D(old,delta)` and bounds same-bucket work by the occupancy of the sparse changed side.

## Main asymptotic bounds

With `b = ceil(sqrt(n))` and `m = ceil(n/b)`, point assignments and general range queries cost soft-O(sqrt(n)) worst case; block-aligned queries cost O(log² n). For a transaction of `k = n^beta` distinct effective changes, the direct replay baseline costs soft-O(k sqrt(n)). Under the rectangular law explicitly stated in ProveIt, the improved exponent for beta > 5/8 is

    F(beta) = 1+beta - (beta+1/2 + sqrt((beta+1/2)^2-1/2))/4.

In particular, a dense commit (or initial build) costs O_epsilon(n^((13-sqrt(7))/8+epsilon)), approximately n^1.294281, with near-linear retained allocation. The square-only 9/4 result yields exponent 21/16; ordinary Strassen yields about 1.451839, unconditionally. The stronger exponent is conditional on the supplied catalog theorem; it is not an independently certified result. The strict comparison is to the explicit point-replay baseline and the square-only bucket compiler, not a claim of global best known complexity for every dynamic range index. Atomic bulk edits do not promise observable intermediate snapshots.

## Files

- `paper.tex`, `paper.pdf`: complete manuscript, proof, analysis, comparison and citations.
- `orderjoin.py`: persistent index, signed rectangular bucket compiler, optional exact Strassen-panel engine.
- `test_orderjoin.py`, `tests.txt`: deterministic tests and recorded results.
- `exponents.py`, `exponents.csv`, `exponent_checks.txt`: reproducible exponent evaluation.
- `SOURCES.md`: source review and precise dependency record.

## Run

Python 3.10+; no third-party dependencies.

```sh
python test_orderjoin.py
python exponents.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

```python
from orderjoin import BranchOrderJoin, strassen_panel

v0 = BranchOrderJoin.build([3, 1, 2, 4], b=2)
v1 = v0.batch_set([(0, 0)], t=1)
assert v0.inversions(0, 4) == 2
assert v1.inversions(0, 4) == 0
assert v0.compare(0, 2, 2, 4) == (1, 0, 3)
assert v1.compare(0, 2, 2, 4) == (0, 0, 4)
# A different child of v0, with a different update engine.
v2 = v0.batch_set([(1, 4), (2, 0)], method='point')
# Unconditional fast multiplication option (not a tuned implementation).
v3 = v0.batch_set([(0, 2), (3, 1)], mm=strassen_panel, t=1)
```

All intervals are half-open; all versions remain queryable. The reference code uses an immutable positional tree with fixed integer key bounds and two path-copied matrix range trees. It defaults to schoolbook multiplication and exposes Strassen as an optional engine; neither implements the catalogued 9/4 or exact rectangular routines. The current code materializes complete matrix factors (the paper proves a streamed square-panel variant). The Python default bucket cap is illustrative rather than the exponent-optimal dispatcher. No performance timings or machine-checked proof are claimed. No repository was changed.
