# BranchPath: real-time persistent exact distances

A research design study, 3 December 2026. The paper gives a fully persistent exact directed distance oracle for edge insertions and weight decreases, with negative-cycle rejection, arbitrary branching versions, and optional first-threshold-ancestor queries.

## Main result

Assuming the deterministic square min-plus algorithm of Liu, Theorem 1.1 (ProveIt Hexagon catalog C11), the worst-case bounds in the exact-real arithmetic model, up to polylogarithmic factors in the update time, are:

- Edit: O~(n^1.994418).
- Pair query: O(n^(2/3)) word accesses.
- Retained storage: O(n² + U n^(4/3)) words after U successful edits.

Under AF-F11 instead, the edit bound is O~(n^(2-7/18000)) for polynomially bounded integer weights. With the classical cubic kernel, the same schedule is unconditional but the edit exponent is 2. This is not a claim of unconditional subquadratic time or worldwide priority. The paper distinguishes the exact directed monotone-update model from fully dynamic or approximate shortest paths.

## Files

- `paper.tex`, `paper.pdf`: self-contained manuscript, proofs, complexity comparisons and references.
- `branchpath.py`: Python integer semantic prototype with a replaceable finite min-plus kernel; uses cubic multiplication, not the recent fast kernels.
- `test_branchpath.py`, `test_results.txt`: deterministic random differential testing, fork-storm scheduling tests, threshold history and negative-cycle tests.
- `SOURCE_NOTES.md`: repository and external source audit, including the imported hypotheses and scope.
- `tradeoffs.py`: computes the parameter choices and exponents using exact rational arithmetic.
- `tradeoffs.txt`: recorded output.

## Reproduce

Requires Python 3.10+ (standard library only); a standard TeX Live installation for rebuilding the paper.

```sh
python test_branchpath.py
python tradeoffs.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Example:

```python
from branchpath import BranchPath

g = BranchPath(4, [(0, 1, 5)], b=2)
a = g.add_arc(0, 1, 3, 4)
b = g.add_arc(0, 1, 3, 1)
assert g.distance(a, 0, 3) == 9
assert g.distance(b, 0, 3) == 6
assert g.distance(0, 0, 3) is None
assert g.first_at_most(b, 0, 3, 7) == b
```

The Python runtime does not realize theoretical worst-case allocator or word-RAM guarantees. The fast algorithms are not reimplemented or tested. There is no repository write, formal proof, or production Durable7 integration.
