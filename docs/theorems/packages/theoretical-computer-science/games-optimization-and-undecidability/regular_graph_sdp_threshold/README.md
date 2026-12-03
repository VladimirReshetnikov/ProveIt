# A sharp semidefinite complexity threshold for regular-graph polytopes

Research note, 2 December 2026. Conditional on the two catalogued OpenAI manuscript results specified in SOURCES.md (as requested).

## Contents
- `paper.tex`: complete, self-contained exposition of the new reductions, parity-flow upper bound and corollaries (with explicit imported theorems).
- `paper.pdf`: compiled paper.
- `verify.py`: exact finite regression checks of all-degree background construction, shifted slack submatrix and parity repair.
- `verification.json`: actual result of running `python verify.py`.
- `SOURCES.md`: source ledger and limitations.

## Reproduce
Run `python3 verify.py` (Python 3.10+, standard library only), and run `pdflatex -halt-on-error paper.tex` twice to build the PDF.

## Scope
The lower bounds are conditional on the supplied exponential shifted matching theorem; the sampling conclusion also uses the supplied exact sampling theorem. The new reductions are mathematical proofs, not formally checked Lean results. The novelty claim is for the combined degree-uniform robust phase transition and the compressed upper bound, not an independent proof of the assumed matching lower bound. Priority is not established exhaustively. The threshold is for fixed additive error, not a statement uniform as the error approaches 1. No files on GitHub were changed.
