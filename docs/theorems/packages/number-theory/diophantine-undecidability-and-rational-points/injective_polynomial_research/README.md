# Polynomial injections with undecidable images

Research note, 30 November 2026.

## Files

- `paper.tex`: complete LaTeX manuscript, theorem statements and proofs.
- `paper.pdf`: compiled manuscript.
- `verify.py`: standalone integer arithmetic reference implementation and regression tests for packing, decoding, scalar injections, and cubic embeddings.
- `verification.txt`: output of the tests in this environment.
- `sources.md`: source provenance and scope.

## Reproduction

```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
```

Python 3.9+ and a standard TeX Live distribution suffice. No numerical universal halting polynomial is included: the single-fold theorem from OpenAI/math is taken as a premise and gives existence, not numerical coefficients. The executable test residual is `(x*x-a, z-x-1)`, a single-fold system for the decidable set of square integers. The tests validate the elementary construction on that system and are not an independent verification of the imported theorem or a formal proof of the new results.

## Main claims

For every c.e. set S, a fixed injective integer polynomial on the entire natural lattice has square trace S, polynomial-time inversion and membership outside squares, and sparse range. For a universal halting set its inverse-height modulus eventually dominates every total computable function. The scalar trace statement is equivalent to single-fold Diophantine representability, and a cubic vector-valued variant retains the trace and efficient off-axis inversion.

Status: complete conditional mathematical deductions; no claim of independently established publication priority, numerical universal coefficients, or a checked Lean formalization of the new results.
