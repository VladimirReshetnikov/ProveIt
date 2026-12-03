# A precision staircase for weak random determinants

Research extension, 2026-12-02. Start with `paper.pdf` (8 pages). `paper.tex` is the complete LaTeX source.

## Main contributions

For the rank-two diagonal random-update ensemble in ProveIt, write F for its expected determinant and h_v for a single inverse entry under determinant-biased sampling. The same weak weights satisfy w_ij <= 1/(16 n^2).

- F to relative error n^-3: O(n^2) rational arithmetic operations.
- F to relative error n^-4: O_gamma(n^(omega_Q+gamma)) field operations; omega_Q=9/4 under the stipulated web-catalog theorem. An elementary cubic reference implementation suffices without that input.
- One specified h_v to relative error n^-5: O(n^2) rational operations.
- The exact fourth coefficient of log Z has square matrix-multiplication exponent; its one-vertex deletion difference is computable in O(n^2). The first three coefficients have linear-input-size formulas.

The bounds compare algorithms, not lower bounds on approximation. The fourth-coefficient barrier is an exact arithmetic result. Arbitrarily fine precision outside the stated ranges can use the original approximation algorithm. No independent verification of the imported exponent theorem, global priority, fast multiplication implementation, or formal proof is claimed.

## Reproduce

Requires Python 3 (standard library only) and a standard pdfLaTeX installation for the paper.

```
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

`verification.json` records the exact rational test results. The matching-polynomial reference uses subset recursion and is intentionally small-instance only; the coefficient and approximation routines use the explicit formulas from the paper. The global fourth coefficient uses an ordinary cubic Gram product in this reference, not the imported fast algorithm.

`source_manifest.json` identifies the inspected repository files and source blob hashes. No changes have been made to the repository.
