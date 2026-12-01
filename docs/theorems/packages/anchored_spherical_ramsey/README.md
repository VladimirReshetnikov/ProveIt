# Three free vertices on algebraic spheres

**Research note — December 1, 2026**

The paper assumes the finite Euclidean Ramsey tensor criterion from OpenAI's mathematics manuscript collection (family 172). All subsequent general theorems are proved in the paper. The main candidate contributions are the sharp anchored generic obstruction, the sharp transcendence-degree rigidity theorem, and minimal non-Ramsey configurations with only four moving vertices. The three-arbitrary-point positive result also follows from Strinz's prior two-group theorem; we give an independent direct tensor proof. The fully generic higher-dimensional obstruction was already established by Pálvölgyi. No claim of exhaustive priority, peer review, or Lean verification is made.

## Files

- `paper.tex` — complete LaTeX manuscript with references.
- `paper.pdf` — compiled 12-page manuscript.
- `verify.py` — deterministic exact-rational checks (SymPy).
- `certificates.json` — exact rational base configurations, moment weights, tangent velocities and energies for dimensions 3, 4, and 5. The first `anchor_count` parameter tuples are fixed; the remaining four are rational base values used to establish nonvanishing. **The rational base itself is not non-Ramsey.** The theorem's non-Ramsey specialization requires algebraically independent moving parameters.
- `verification.txt` — successful execution log, including exact Lorentz certificate checks for dimensions 2–5.
- `Makefile` — convenient build and verification commands.
- `SHA256SUMS` — integrity hashes for the archive contents other than the manifest itself.

## Reproduce

Use Python 3 with SymPy and a standard TeX Live installation with LaTeX packages `lmodern`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `geometry`, `xcolor`, and `hyperref`.

```sh
python -m pip install sympy
python verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

All computations are rational. They are finite corroboration of the proof ingredients, not a machine-checked proof of the general theorems.

## Source provenance

The four requested repositories were consulted via their indexes and selected files. Only the OpenAI tensor criterion is an essential nonstandard imported result. The ProveIt circle and frequency-threshold notes informed the choice of problem. The Anthropic and AxiomMath results were not needed for this proof.

- OpenAI: https://github.com/openai/math/blob/main/CONTENTS.md (blob `7d4a8770643439016a70f23a4524d0ebacc78900`), family 172. Manuscript: https://github.com/openai/math/tree/main/preprints/A-classification-of-finite-Euclidean-Ramsey-configurations-September-23-2026 .
- ProveIt: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md (blob `b4ee6c08edd85bc3da2136cda840e3d2a6730e50`), especially `ramsey-circle` and `ramsey_frequency_threshold`.
- Anthropic: https://github.com/anthropics/formal-math (README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`).
- AxiomMath: https://github.com/AxiomMath/erh-totally-real (README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`).
- Prior work: https://arxiv.org/html/2609.23327v1 (Appendix A, especially Lemma A.1 and Theorems A.3 and A.12); https://github.com/wstrinz/algebraic-plus-three-ramsey; https://github.com/wstrinz/spherical-ramsey (README blob `14df8d9a2e354255ab06b1c8fde9d47a6ac23ba5`, FRONTIER.md blob `c1ed3ea99a0bda280c8d03a445c62578b8562994`).

The novelty comparison is limited to the consulted materials and targeted searches. The exact source criterion is taken as true under the problem's premise. No original repository was modified.
