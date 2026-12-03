# One entry of a rank-one Sylvester solution retains matrix-multiplication complexity

Research manuscript, 3 December 2026. Prepared from the ProveIt theorem collection, accepting its matrix-multiplication results as hypotheses.

## Contents

- `paper.tex`: self-contained LaTeX research manuscript, including proofs, algorithm, source references, and further questions.
- `paper.pdf`: compiled manuscript.
- `check.py`: exact-rational tests using SymPy, including the positive and signed mixed-cubic-jet identities, the signed cancellation spectrum, cyclic moment algorithm, dense solution, and approximation error.
- `check_results.txt`: actual output of the test run.
- `SOURCES.md`: repository provenance, related work, novelty boundary, and dependency audit.
- `requirements.txt`: Python package for reproducing the tests.
- `Makefile`: rebuild and check commands.

## Main statements

* A single fixed entry of the solution to `AX+XB=e_N e_M^T` has square matrix-multiplication exponent even with `B` fixed in advance as a known rational tridiagonal correlation matrix and `A` an arbitrarily well-conditioned correlation matrix. With the accepted input M this exponent is 9/4. The proof handles arbitrary bounded-arity C^3 scalar gates, comparisons, and nonempty relatively open domains.
* The mixed cubic differential of a weighted sum of shifted inverse entries contains a rectangular multiplication tensor with third dimension `min(c,m)` for `m` distinct poles with positive weights and a cyclic block of size `c`. For nonzero signed weights and `m>=c`, the entire attainable rank spectrum is `max(0,2c-m),...,c`; `2c` poles are necessary and sufficient to cancel this jet completely.
* For variable shifts with `m` at least linear in `N`, the sharp cost is `N^(9/4)+m` up to exponent slack and polylogarithms. A rectangular lower-bound curve is proved for sublinear pole counts, but a matching upper bound there remains open.
* A cyclic Krylov and univariate modular-polynomial algorithm supplies the matching upper bound, including nongeneric SPD matrices. Polynomial approximation has quadratic exponent for inverse-polynomial absolute accuracy on a uniform norm ball.

## Reproduction

```sh
python -m pip install -r requirements.txt
python check.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Or use `make check` and `make pdf`. LaTeX uses standard TeX Live packages (amsmath, amsthm, microtype, hyperref, TikZ, booktabs).

The numerical matrix-multiplication exponent and rectangular formula are imported from the requested repository; they are not reproved. The new transfer, rank classification, and algorithms have mathematical proofs in the manuscript. The finite tests are regression checks, not a formalization or proof of the general complexity theorem. The priority search was targeted rather than exhaustive; the work has not been independently peer-reviewed or verified in Lean.
