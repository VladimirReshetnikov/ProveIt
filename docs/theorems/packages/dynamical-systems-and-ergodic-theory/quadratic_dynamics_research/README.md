# Diophantine universality in reversible quadratic dynamics

Research note, 1 December 2026. The paper proves a transfer from single-fold Diophantine representation (assumed correct as requested) and ProveIt's smooth quartic constructions to one-translation families of reversible quadratic automorphisms. The maps and their inverses are quadratic; all real periodic points are fixed. It gives a smooth fixed-scheme volume-preserving construction and a separate symplectic construction, with the nonreduced scheme limitation explicitly identified. Bounded lattice-orbit existence and finiteness have the stated arithmetic-hierarchy completeness properties.

## Contents
- `paper.tex` — complete human-readable theorem statements, proofs, references, scope and further research questions.
- `paper.pdf` — compiled manuscript.
- `verify.py` — exact circuit compiler and map evaluator, symbolic toy checks and arithmetic fixture tests.
- `verification.txt` — recorded successful execution of the tests.
- `requirements.txt` — Python dependency.

## Reproduce

`python verify.py` (Python 3, SymPy 1.14.0). The script checks determinant and symplectic identities on a toy system; inverse, reversibility, translation, exact drift and local fixed-point identities on signed and nonnegative fixtures; and exact critical-value certificates for three unsigned sample fibers. The sample polynomials are decidable stand-ins, not a numerical universal single-fold polynomial. The general proof does not rely on the tests.

Compile the manuscript with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` (repeat until references stabilize). No new Lean or Rocq formalization is claimed. The upstream theorem supplies existential constants, so a numerical universal map and explicit dimension bound are not claimed. The repository indexes and relevant source manuscripts were read through GitHub, not exhaustively audited; publication priority has not been established. The manuscript distinguishes signed and nonnegative lattices, rational and integral points, real point sets and scheme-theoretic fixed loci.
