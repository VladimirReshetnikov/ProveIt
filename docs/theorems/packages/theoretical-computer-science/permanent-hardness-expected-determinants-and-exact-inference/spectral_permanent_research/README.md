# Permanent hardness on fixed spectral orbits

Research note dated 2026-12-01. Read `paper.pdf` for the complete statements, proofs, source citations, assumptions, and research questions. `paper.tex` is self-contained LaTeX source.

## Contents

- `paper.tex`, `paper.pdf`: manuscript (10 pages).
- `verify.py`, `verification.txt`: exact local gadget identities and a symbolic 4×4 example; high-precision small end-to-end tests.
- `rational_demo.py`, `rational_verification.txt`: small rational-oracle reduction demonstrations, with exact orthogonality and integer recovery checks. The simulated oracle uses exponential Ryser evaluation, not a claimed efficient permanent algorithm.

## Build and reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python verify.py
python rational_demo.py
```

The Python scripts require Python 3, SymPy and mpmath (tested with SymPy 1.14.0 and mpmath 1.3.0). The finite checks supplement the mathematical proofs; they do not establish asymptotic bounds by themselves.

## Assumptions and novelty

The arithmetic results assume the claimed exact and Laurent-border permanent circuit lower bound in Anthropic's `vp-vnp/Statement.lean`, as requested. The rational #P-hardness reduction is independent of that assumption. The OpenAI, ProveIt and AxiomMath repositories were inspected through their catalogues/readmes; only the Anthropic theorem is a logical dependency. Some subsequent detailed ProveIt file requests returned 404. No comprehensive priority review or completed Lean formalization is claimed. Grier–Schaeffer's earlier hardness result for generic orthogonal permanents is acknowledged. The stronger fixed-spectrum claims are candidate research contributions, not certified historical firsts.
