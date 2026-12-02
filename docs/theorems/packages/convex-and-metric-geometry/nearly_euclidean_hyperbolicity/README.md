# Nearly Euclidean hyperbolicity cones without semidefinite lifts

Research note, 1 December 2026. This package is a conditional extension of OpenAI family 095.1 from the ProveIt web theorem catalog, under the requested assumption that its claim is correct.

## Contents

- `paper.tex` — complete LaTeX research note, theorem statements, proofs, references and further questions.
- `paper.pdf` — compiled research note.
- `verify.py` — exact symbolic and rational regression checks of the transfer formulas; uses Python 3 and SymPy.
- `verification.json` — output of the verification script.
- `sources.md` — provenance, exact adopted input and scope.
- `Makefile` — build and verify commands.

## Main contribution

From a nonliftable degree-d hyperbolicity cone in n variables, construct a nonliftable degree-4d cone in n+1 variables whose unit-height sections are centrally symmetric, uniformly convex and arbitrarily close to a Euclidean ball. A displaced symmetrization preserves the seed as the tangent cone at a distinguished point. The transfer is two-way, with explicit SDP lift-size overheads, even for liftable seeds. The polar is also nonliftable and has C^{1,1} boundary. Every fixed PSD matrix size fails at sufficiently high Hausdorff accuracy, with finite slack-matrix witnesses.

The paper proves the transfer using elementary hyperbolicity identities, convex analysis, strict-feasibility SDP duality and a fixed-size factorization compactness argument. It does not independently establish the seed theorem, assert historical priority, claim a quantitative approximation rate, or include a machine-formalized proof. The included tests use a small liftable seed solely to check the algebraic construction. The source polynomial need not have known explicit coefficients, and the theorem is stated for every nonliftable seed.

## Reproduction

```
make pdf
make verify
```

Requires `pdflatex` with common AMS, Latin Modern, and hyperref packages, Python 3, and SymPy. No network is required for the build or regression tests.
