# The exact Hadamard rank-budget frontier

**Research note, 1 December 2026**

This package develops a conditional-budget strengthening of the simultaneous crossing and Euclidean tensor-price results in the supplied repositories. It resolves the cut-count hierarchy for all dyadic wire counts and gives the full asymmetric exponent region on every subset of the Sylvester–Hadamard cuts. All results concern fixed wire counts as the dimensions grow. The two source theorems EP and SC are assumed correct; the new deductions are proved in `paper.tex` and `paper.pdf`.

## Contents

- `paper.pdf` — compiled 11-page mathematical manuscript, including proofs, examples, limitations and further research questions.
- `paper.tex` — complete compilable LaTeX source.
- `code/verify.py` — standalone Python 3 exact-rational checks of the budget selection, signed Gram certificates, and grouping and quadratic-profile identities.
- `verification/checks.json` and `verification/run.txt` — recorded successful run and detailed counts.
- `sources.md` — pinned upstream provenance, dependency map and novelty comparison.
- `proof_audit.md` — key proof obligations and scope of validation.
- `Makefile` — rebuild and test commands.
- `SHA256SUMS` — integrity hashes for the delivered files.

## Main results

For `k = 2^h` equal wires of dimension `N`, any nonempty subset `C` of the Sylvester–Hadamard cut family admits an exponent profile `(a_s)` if and only if `sum(a_s^2 for s in C) >= k^2`. The best common exponent using at most `M` transversal cut types is `k / sqrt(min(M,k))`. Both results hold for exact sums over any fixed field and for geometric algebraic border sums. The new conditional-mean budget argument chooses the cut only after simultaneous crossing pieces are available; negative internal leaf budgets allow prohibited cuts to be excluded entirely.

The paper also gives universal weighted lower bounds and equality rigidity, a weighted grouped frontier, quantitative bounds and additional exact cases for non-dyadic sizes, a general synchronized-schedule allocation theorem, and an exact quadratic allocation criterion (including a four-budget region for three unequal wires).

## Reproduction

The verifier uses only the Python standard library. Compilation requires a standard TeX Live installation with pdfLaTeX, Latin Modern, AMS packages, booktabs, enumitem, geometry, microtype, xcolor, and hyperref.

```sh
sha256sum -c SHA256SUMS  # check the original package before rebuilding
python3 code/verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Or use `make verify` and `make pdf`. The supplied PDF is already compiled. The verifier tests the new exponent-level combinatorics in finite instances; it does not implement the exponentially large coefficient tensors or independently verify the accepted upstream theorems. It is not a Lean proof. See `proof_audit.md` and Section 6 of the manuscript. Global historical priority and external peer review are not asserted.
