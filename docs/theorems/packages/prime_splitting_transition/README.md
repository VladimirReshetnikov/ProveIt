# A Gaussian–Gumbel phase transition in repeated prime-splitting patterns

Research note, 1 December 2026.

## Main contribution

For the explicit totally real quartic S4 family in ProveIt, consider the prime index by which every simultaneous splitting pattern among r fields has occurred m times. Assuming the repository's arithmetic sampling theorem, the note proves a sharp transition at m ~ log(r)/(2-log(3)), from a Gumbel law to a Gaussian law. In the critical window it gives the law of the maximum of a standard Gaussian and a deterministic cutoff, a finer defective Gumbel limit, conditional winner laws, and a general product-alphabet theorem for a unique rarest symbol and a next-weight ratio at least two.

## Files

- `paper.pdf` — compiled nine-page proof.
- `paper.tex` — complete editable LaTeX source, including bibliography.
- `verify.py` — standard-library finite checks and numerical illustrations using integer gamma survival functions; no network access needed.
- `critical_window.csv` — computed examples for the two-race model (not data from sampled number fields).
- `verification.txt` — recorded actual script output.
- `sources.json` — inspected GitHub sources and dependency roles.
- `VALIDATION.txt` — build and visual verification record.
- `SHA256SUMS` — integrity hashes.

## Reproduce

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

A standard TeX Live installation with AMS, Latin Modern, geometry, booktabs, microtype, xcolor and hyperref packages suffices.

## Scope

The original arithmetic result and its web-catalog dependencies are treated as correct, as requested. The new proof is human-readable and is not Lean-formalized. The distributional limit is iterated (height cutoff first); no simultaneous growing-height rate or arithmetic moment-convergence result is claimed. The finite checks do not verify the imported results or replace the proof. The numerical model uses floating-point evaluation of an exact formula, not certified interval arithmetic. The contribution is proposed as a new research result; worldwide priority and field-level breakthrough status remain unverified. No repository files were modified.
