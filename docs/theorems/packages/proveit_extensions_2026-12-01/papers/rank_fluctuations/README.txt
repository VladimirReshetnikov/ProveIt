ELLIPTIC RANK FLUCTUATIONS WITH TWO LIMITING LAWS AND ONE MOMENT SEQUENCE
December 1, 2026

Read paper.pdf. Editable source: paper.tex.

Main contribution relative to the pinned ProveIt collection:
  * Explicit total-variation coupling of the initial random subfield-rank
    flag to a signed birth--death chain, for nondegenerate quadratic patterns.
  * Two parity-dependent rank-deficit laws with identical moments.
  * Exact limiting half-degree-rank frequencies, total-variation separation,
    complete moment formulas, and a parity-blind correlation function.

Arithmetic status:
  The existence of elliptic curves and multiquadratic extensions realizing
  the stated patterns uses the repository rank-pattern universality theorem,
  accepted as correct as requested. The new finite-field and probability
  arguments are self-contained. Classical alternating-matrix and Reed--Muller
  laws are credited. This is not a claim of a new unconditional BSD proof,
  worldwide priority, or a kernel-checked Lean formalization.

Verification (Python 3.10+ standard library):
  python3 code/verify.py
  Output: results/verification.json

Optional figure regeneration (matplotlib and numpy):
  python3 code/plot_laws.py
  Outputs: figures/two_laws.pdf, figures/two_laws.png

Normal PDF rebuild with a complete TeX Live installation:
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex
  pdflatex -interaction=nonstopmode -halt-on-error paper.tex

The verification script exhaustively checks all 33,867 Boolean quadratics
of dimensions zero through five. Exact rational formulas and the chain are
compared through dimension forty. Exhaustive restrictions of fixed ambient
forms check the coupling bound in ambient dimensions four, six, and eight.
Finite computations are auxiliary checks, not substitutes for the proofs.

source_manifest.json pins the repository and web-catalog dependencies.
