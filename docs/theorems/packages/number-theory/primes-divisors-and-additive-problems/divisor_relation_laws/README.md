# A relation spectrum and a random fractal limit for divisors of prime predecessors

This research note proves a general linear-relation small-ball law, typical/averaged negative-moment thresholds, and a fractal-support hitting bound, relative to the prime-predecessor Poisson–Dirichlet theorem in `openai/math` (family 011, September 24, 2026).

## Files
- `paper.tex` — complete LaTeX manuscript with proofs, limitations, literature discussion and source provenance.
- `paper.pdf` — compiled 13-page manuscript.
- `experiment.py` — numerical diagnostics (requires Python 3 and NumPy).
- `diagnostics.csv` / `diagnostics.log` — executed output, using 9,591 primes and 500,000 samples per limiting model.
- `SHA256SUMS` — checksums of the contents.

## Reproduce
```
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
python experiment.py --x 100000 --samples 500000 --seed 20261130
sha256sum -c SHA256SUMS  # before rebuilding/rerunning
```

## Scope
The GitHub connector retrieved both repository catalogues/READMEs and the selected OpenAI manuscript's introductory and final probability sections. The new deductions use only the selected theorem, not the Anthropic formalizations. The arithmetic theorem is an external black box whose analytic proof was not independently audited. The probabilistic results have complete human-readable proofs here; no new Lean verification or exhaustive priority search was performed. The prime limit is iterated (cutoff first, tolerance second), not a quantitative shrinking-window asymptotic. Numerical diagnostics are not proofs.
