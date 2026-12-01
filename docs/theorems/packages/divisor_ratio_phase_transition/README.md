# Sharp density-integrability transition for divisor ratios of prime predecessors

Research note, 2026-12-01. The main theorem is conditional on the Poisson–Dirichlet prime-predecessor limit theorem in OpenAI Math family 011, accepted as correct in the request. The new analytic/probabilistic argument is written in full; it is not Lean-formalized or independently peer-reviewed. Novelty/priority is not certified. The other two supplied repositories were inspected at README/catalogue level but are not dependencies.

## Contents

- `paper.tex` — complete LaTeX manuscript with proofs, citations, limitations and further questions.
- `paper.pdf` — compiled 9-page manuscript.
- `entropy_check.py` — dependency-free Python 3.11+ computation of the numerical threshold and exact binomial identities.
- `numerical_checks.txt` — output from running the script.
- `proof_audit.md` — dependency and proof-obligation checklist.
- `SHA256SUMS` — file integrity manifest (excludes itself).

## Reproduction

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python3 entropy_check.py
sha256sum -c SHA256SUMS  # before rebuilding if checking byte-for-byte supplied artifacts
```

LaTeX packages: standard TeX Live LaTeX, AMS math, lmodern, geometry, booktabs, microtype, hyperref, xcolor. The numerical computation is not needed in the proof. The exact root is specified analytically.

## Source provenance

- https://github.com/openai/math/blob/main/CONTENTS.md — family 011, catalogue.
- https://github.com/openai/math/tree/main/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026 — primary source.
- Source manuscript `paper.pdf` GitHub blob SHA reported by repository directory listing: `c46ae43eabf76a9c1cc53655414567ba4e5b60ae`. Manuscript citation README blob: `916f630a81f5e4ece2e605dc48cecc237d72612e`.
- Repository READMEs consulted: https://github.com/anthropics/formal-math and https://github.com/AxiomMath/erh-totally-real.
- Related literature and citations are in the manuscript. The source theorem is used as an assumption; its proof was not rebuilt. The attempted `lean/docs/011.md` fetch returned 404; no machine-checking status is inferred from this.

## Scope

The result concerns an almost-sure property of the limiting random measure, with both divisors sampled independently conditional on the *same* prime. A fixed-window smoothing statement is proved using iterated limits (prime cutoff first, window second). No explicit simultaneous shrinking-window rate, no claim about each individual prime, and no universal L^q sufficiency for q>2 are made.
