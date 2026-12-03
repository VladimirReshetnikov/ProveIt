# Symmetry is the only obstruction at the critical size

Research note for ProveIt, 2 December 2026.

**Result (assuming the tensor-field classification, OpenAI Math family 172):** on a two-independent-phase orbit in R^4 with positive algebraic weights, every sample of at most 18 points is Euclidean Ramsey; exactly 19 points are Ramsey if and only if their integer indices are not centrally symmetric; no sample of 20 or more points is Ramsey. Both 19- and 20-point inclusion-minimal non-Ramsey sets occur. This resolves the size-20 and arbitrary size-19 questions left in the preceding independent-rotation paper.

## Contents
- `paper.tex`: full proof, including the imported theorem, local-ring reduction, coalescence argument, and exact finite certificate.
- `paper.pdf`: compiled 10-page manuscript.
- `verify.py`: stand-alone exact arithmetic verifier (Python 3.8+, standard library only).
- `verification.txt`: output from the actual verifier run.
- `SOURCES.md`: reviewed source locations and dependency status.

## Reproduce

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The finite check verifies a 27-column minor and the nine augmented-rank obstructions modulo 101; the manuscript explains why these certify nonvanishing over the rationals and hence the complex numbers. It does not check the entire mathematical proof in a proof assistant. The theorem is conditional on the imported classification, as requested. Novelty relative to the inspected catalog is supported, but publication priority and independent peer review are not established. No changes were made to the GitHub repository.
