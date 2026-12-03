# Independent rotations and a sharp sampling-dependent Euclidean Ramsey threshold

Research note, 2 December 2026.

## Contents

- `paper.tex` — complete mathematical proof, with the imported tensor-field classification stated explicitly.
- `paper.pdf` — compiled manuscript.
- `verify.py` — standard-library Python 3 exact integer/rational certificate checks and modular rank sanity tests.
- `verification.txt` — actual output of the script.
- `sources.md` — source audit, comparison, and proof dependencies.
- `SHA256SUMS` — file checksums for the deliverable.

## Main results

For a fixed two-phase orbit with algebraically independent unit phases and positive real algebraic radii, every integer sample of size at most 18 is Euclidean Ramsey. A 19-term arithmetic-progression sample is non-Ramsey and inclusion-minimal. Every interior deletion from a 20-term arithmetic-progression sample is Ramsey, demonstrating sampling dependence at size 19.

For k independent phases (k >= 2), every sample through 2k^2+2k+6 is Ramsey, and every sample from 2k^2+6k+1 onward is non-Ramsey. The universal guarantee and maximal possible size are both d^2/2+O(d) in ambient dimension d=2k.

The only imported nonclassical theorem is OpenAI Math family 172. Its correctness is assumed as requested, not independently established in this note. No new Lean proof or independent publication-priority certification is claimed. The exact maximum Ramsey sample size for two phases remains 19 or 20. The general bounds need not coincide. No explicit coloring or ambient dimension bound is furnished.

## Reproduce

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS  # check original delivered bytes before rebuilding
```

The script checks every finite integer calculation in the interior-deletion proof. Its modular ranks are corroboration only; the general claims are proved over rational-function fields in the paper.
