# Counting distinct observations of optimal submodular flows

Research note, 2 December 2026. The central recent premise is OpenAI result 114.1 (binary-capacity common integer polymatroid bases). It is assumed correct as requested. The geometric elimination theorem and reductions are proved in the paper; a worldwide novelty claim is not made.

## Contents

- `paper.tex` — complete self-contained LaTeX source (uses standard TeX Live packages).
- `paper.pdf` — compiled 11-page paper.
- `verify.py` — exact finite enumeration checks; standard Python 3 only.
- `verification.txt` — output of the executed tests.
- `sources.md` — source scope and dependency ledger.

## Reproduce

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 verify.py
```

The script checks the projection rank, binary-capacity port representation, exposed-face optimum identity, laminar measurement lift and a three-partition obstruction. It is intentionally an exponential-time small-instance tester, not an implementation of the assumed FPRAS, exact LP or submodular minimization. No Lean formalization is included. The theoretical algorithm has polynomial binary-size complexity, not an optimized numerical exponent.
