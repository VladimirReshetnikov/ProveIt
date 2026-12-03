# Sharp canonical equal-GCD Ramsey thresholds

Research note, December 2, 2026.

## Contents
- `paper.tex`: complete LaTeX manuscript and proofs.
- `paper.pdf`: compiled eight-page manuscript.
- `verify.py`: standard-library Python finite regression and exact small-instance enumeration.
- `verification.txt`: recorded successful execution of the script.
- `SHA256SUMS`: integrity checks for the above and this README.

## Main contribution
The ProveIt package `sparse_canonical_ramsey` bounds the normalized logarithmic exponent for canonical equal-GCD avoidance between log(b_r) and 2 log(b_r). This note closes the gap, proving equality with log(b_r), and extends it to a sublinear-in-log(N)/log(log(N)) number of simultaneous colorings. It also proves the exact off-diagonal exponent, a mixed decorated-sunflower capacity transfer, and the sharp logarithmic-scale transition in terms of word capacity. The only imported nonclassical hypothesis is OpenAI family 379.7's fixed-base sunflower theorem, taken as true at the user's request. No external priority or independent verification of that theorem is claimed. The capacity constants are characterized but not evaluated numerically; the critical window is not resolved at full-density scale.

## Reproduce
Run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice (standard TeX Live with AMS packages, lmodern, microtype, geometry, hyperref, booktabs, xcolor). Run `python3 verify.py` to reproduce the finite checks. The computation is illustrative, not an ingredient in the asymptotic proofs. No Lean formalization is supplied.

## Sources
The three primary files were checked at ProveIt commit `3af0b576f4d838641be80a09f365a4b76f50120c`. Their exact Git blob SHAs are:

- `docs/theorems/packages/combinatorics/sparse_canonical_ramsey/sparse_canonical_ramsey.tex`: `8faa5c398a2a0b7ace8ce06250f70c7274af1841`
- `docs/theorems/packages/theoretical-computer-science/ai_theorem_consequences_2026-12-01/equal_gcd/paper.tex`: `2d5f5612b8cc92c2679347cdaf19cf576e8866e1`
- `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.7-an-exponential-bound-for-sunflowers.md`: `dd3226132a3897117a99959861d0229c2a4f79be`

The manuscript includes clickable pinned source links. GitHub was read only; no repository changes were made.
