# One coefficient is as hard as the entire determinant series

Research package, December 2, 2026.

## Result

For a generic matrix series `M(t) = I + M_1 t + ... + M_d t^d`, one scalar `[t^d] det M(t)` has, for `n,d >= 3`, a lower bound `c d n^(9/4)` and an upper bound `O_(F,epsilon)(n^(9/4+epsilon) d^(1+epsilon))` in the formal division-free arithmetic circuit model over every field, assuming the catalogued matrix multiplication theorem. The first two orders have respective complexity `n-1` and `Theta(n^2)` (for n >= 2). For fixed rectangular growth rates `(a,b,c)` and `d ~ N^delta`, a three-block cyclic determinant coefficient has exact exponent `delta + Omega(a,b,c)`.

The proof also treats a flat prefix of any fixed fraction of the order, symmetric series in characteristic not two, reciprocal determinant coefficients, and log-determinant coefficients in characteristic zero.

## Files

- `paper.tex`: complete proof, statements, model, citations and further questions.
- `paper.pdf`: compiled paper.
- `verification/check.py`: standard-library-only exact finite-field tests of the algebraic reductions.
- `verification/results.txt`: recorded output of the tests (833 checks).
- `SOURCES.md`: provenance and verification scope.

## Reproduce

From this directory:

```sh
python3 verification/check.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Status

The reductions and matching exponent are conditional on the exact matrix-multiplication claims accepted by the requester. No independent verification of those claims, formal proof-assistant development, or exhaustive novelty survey is supplied. The tests only check finite algebraic instances. This is a candidate research theorem, not a certified publication-priority claim. No repository edits were made.
