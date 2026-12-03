# Persistent Mosaic Gram (PMG)

Research manuscript, December 3, 2026. The paper proposes immutable fixed-coordinate vectors derived from a fixed dictionary, with exact cross-version range products, range affine transformations, paints, and aligned copying.

## Files

- `paper.tex` and `paper.pdf`: self-contained 13-page paper and compiled PDF.
- `mosaic.py`: Python reference implementation of the persistence and query algorithms.
- `test_mosaic.py`: differential, exhaustive, and operation-count tests.
- `test_results.txt`: actual successful test run (691,200 differential/exhaustive assertions plus probes).
- `source_manifest.md`: source review and dependency ledger.
- `tradeoffs.csv`: exponent arithmetic for the comparison.
- `SHA256SUMS`: file integrity checks.

## Main results

Assuming ProveIt AF-F14, for `N >= D^18` and grid spacing `B`, static preprocessing and storage are `O(N D + N^2 ceil(D/B)/D^0.063)`. Arbitrary interval products of uniform affine dictionary fragments cost `O(1 + min(length, B + D^0.437))`. Proper range updates, including aligned copy, use worst-case `O(log D)` time and fresh words. At static space `O(N^2 D^0.5)`, the range-query exponent is 0.437 rather than 0.5 for the explicit sampled-prefix-plus-fringe scheme. This comparison is scoped to that scheme, not a universal lower bound. At static space `O(N^2/D^0.063)`, full inner products after branching point edits and whole affine actions cost `O(D^0.437 + k log D)` for `k` distinct touched coordinates.

The numerical exponents depend on the imported theorem. Arbitrarily fragmented versions may require linear query time. Adding independent dictionary rows requires rebuilding. Historical priority and practical speedups are not established.

## Reproduce

Python 3.10+, no dependencies:

```sh
python test_mosaic.py
```

`ExplicitGrid` and `ScanningGrid` are exact correctness substitutes, **not** implementations of the Alman--Vassilevska Williams fast algebraic oracle. Small tests deliberately do not impose the thinness threshold. A fast backend must supply `prefix(i,j,t)` at grid points using the oracle described in the paper. The structural and algebraic tests do not empirically validate the conditional exponents.

Compile with standard TeX Live packages:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

No repository was modified.
