# Effective universality of rational and integral points

Research note, 1 December 2026.

## Contents
- `paper.tex`, `paper.pdf`: complete mathematical arguments and scope statements.
- `compiler.py`: explicit implementations of the degree-eight hypersurface and smooth integral-model compilers. Includes deterministic exact checks.
- `example_quadrics.json`: an example fixed-parameter family (source equation z^2 = e), compiled to equations of degree at most two and coefficients +/-1.
- `verification.json`: results from the example tests, including reduced singularity ideal checks, the characteristic-two localization, Jacobian minor, and local lifts modulo 16 test moduli.
- `SOURCES.md`: source paths and relevant blob hashes.

## Reproduce
```
python -m pip install sympy
python compiler.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
Tested with SymPy 1.14.0. LaTeX requires the standard AMS, Latin Modern, microtype, geometry, hyperref, enumitem and booktabs packages.

The mathematical transformations preserve point sets over each subring of Q containing Z. The undecidability of rational points relies on the assumed OpenAI H10(Q) theorem; the fixed-family finite-count theorem uses its single-fold Diophantine result. No independent Lean verification or universal-polynomial extraction is claimed. The finite example tests are not substitutes for the proofs. The two modern inputs and their precise limitations are stated in the paper.

The expression "everywhere good reduction" refers only to the displayed smooth affine Z-model with geometrically integral fibers, not to a smooth proper model. Novelty has not been certified by an exhaustive literature review.
