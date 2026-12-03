# The correction factor in many-color Ramsey multiplicity

Research note — December 2, 2026.

## Main results

The note proves a quantitative reverse extraction from small many-color Ramsey multiplicity of the expanded simplex (triforce in uniformity three) to a clean partite simplex system. A parallel extraction starts with a one-color host. In particular, for each fixed positive stretched-log exponent at most one, the corresponding lower correction for many-color multiplicity is equivalent to its one-color analogue and to the upper extremal density bound for clean simplex systems. In uniformity three these are also equivalent to a quantitative quasipolynomial triangle-removal bound of the corresponding exponent.

The general removal bound is not proved. The exact affine progression template identity and its quantitative obstruction use the catalog's OpenAI family 159 manuscript theorem; the central extraction and equivalence do not require that imported input. The research direction was selected to extend the catalog's existing many-color exponent theorem beyond its leading exponent. Priority is provisional, and no new Lean proof or independent expert certification is claimed. No repository files were changed.

## Contents

- `paper.tex`, `paper.pdf`: complete mathematical proofs, scope, and references.
- `verify.py`, `verification.txt`: exact finite checks and recorded execution.
- `SOURCES.md`: source provenance and prior-art comparison.
- `Makefile`, `SHA256SUMS`: reproducible build and integrity checks.

## Reproduce

Python 3.10+ and pdfLaTeX with Latin Modern, AMS, mathtools, booktabs, microtype, geometry, xcolor, hyperref and fancyhdr are sufficient. No network access is needed for building or checking.

```sh
sha256sum -c SHA256SUMS
make verify
make -B paper.pdf
```

The finite checks are not a substitute for the written proofs of the general theorems. The checksum manifest describes the delivered files, not the potentially timestamp-dependent regenerated PDF.
