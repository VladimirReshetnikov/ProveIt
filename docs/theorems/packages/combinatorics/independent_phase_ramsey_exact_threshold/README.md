# Independent-phase Euclidean Ramsey samples

Research note dated December 2, 2026. Main result: under OpenAI Math family 172's tensor-field classification, the maximum size of a Ramsey sample on the orbit of two algebraically independent unit phases with positive algebraic radii is **19**, closing the 19-versus-20 question in ProveIt's independent-rotation note.

## Contents

- `paper.tex`, `paper.pdf`: eight-page mathematical manuscript with complete new arguments, a review of the local tensor criterion reduction, exact hypotheses, references, and further research questions.
- `verify.py`: Python standard-library rational interpolation and modular rank checks.
- `verification.json`: actual output of the verification run. It includes a nonzero minor certificate for the 19-point interior-deletion example, exact finite rank tests, and rational collision computations (only the displayed decimal conversions are approximate).
- `SOURCES.md`: source provenance, dependency and novelty audit.
- `Makefile`: reproduce the checks and PDF.
- `SHA256SUMS`: integrity checks for the delivered files.

## Reproduce

Python 3.10+ and standard TeX Live with Latin Modern, amsmath, amssymb, amsthm, mathtools, booktabs, geometry, microtype, xcolor, hyperref, and fancyhdr.

```sh
sha256sum -c SHA256SUMS
make verify
make paper.pdf
```

The theorem is a consequence of the imported classification, not a new verification of that classification. No new Lean proof is claimed. The search for priority was targeted, not exhaustive. Exact finite computations supplement the proof but do not certify the infinite-family assertions. No GitHub files were modified.
