# Universal integral-point complexity on smooth quartics

Research note, 30 November 2026.

## Contents

- `paper.tex`: complete LaTeX proof and bibliography.
- `paper.pdf`: compiled 10-page manuscript.
- `construction.py`: exact SymPy implementation of the quadratic circuit coding, quartic selector, critical-value search, local point construction, and quadratic graph embedding.
- `verification.txt`: output of the executed example tests.
- `requirements.txt`: Python dependency.

## Reproduce

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python -m pip install -r requirements.txt
python construction.py
```

The code tests small systems with zero, one, and two integer base solutions, checks exact local rational points and their derivative, verifies quartic degree and the graph construction, and checks sample four-square counts. It does not instantiate the universal single-fold polynomial or independently verify the imported theorem. The theorem uses OpenAI math family 242 as a premise, per the request; the new argument is a classical mathematical proof, not a Lean formalization. The numerical fixed dimension is not extracted. Poonen's prior smoothing result is discussed, and global literature priority is not certified.

## Upstream source records

- https://github.com/openai/math/blob/main/lean/docs/242.md (blob bd25e975fa489a857799fe63e10890a3de33e9a7)
- https://github.com/openai/math/tree/main/preprints/Single-fold-Diophantine-representations-September-24-2026
- https://github.com/anthropics/formal-math (README blob 3f0629d9ea71b866bfb52913c78a0309cddea0b1; reviewed, not used)
- https://github.com/AxiomMath/erh-totally-real (README blob 45d32957cf2ea12564176713cbfa745dd514d4a5; reviewed, not used)
