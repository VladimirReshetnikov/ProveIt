# Undecidable inversion of injective birational polynomial maps

Research note, December 1, 2026.

## Contents

- `polynomial_inversion.tex` — complete self-contained downstream proofs, with the single-fold representation theorem used as an imported hypothesis.
- `polynomial_inversion.pdf` — compiled eight-page manuscript.
- `verify_construction.py` — standard-library Python implementation of the quadratic circuit transformation and the quintic, cubic, and scalar maps, with exact inverse algorithms off the exceptional sets.
- `verification.txt` — output of the executed finite tests.
- `sources.md` — source provenance and related-work search notes.
- `SHA256SUMS` — SHA-256 hashes of the deliverables (excluding this manifest itself).

## Reproduce

Run `pdflatex polynomial_inversion.tex` twice, or `latexmk -pdf polynomial_inversion.tex`. Run `python3 verify_construction.py` to repeat the tests. No third-party Python dependencies are needed.

## Result status

The proof is conditional on OpenAI/math family 242, as requested. Its downstream arguments are written out in the paper. The examples in Python use a simple explicit single-fold polynomial `w*w-a`, not a universal halting polynomial. The universal coefficients and numerical dimensions are not extracted from the upstream proof. No Lean verification of the new results or exhaustive priority search was performed. The nonnegative source lattice is essential in the birational map statements; the signed cubic map does not necessarily map that lattice into itself.
