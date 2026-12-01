# Countable projection-dimension spectra and arithmetic singularity of Cantor convolutions

Research note, 1 December 2026.

## Main results

Under the full one-dimensional entropy-rate dimension theorem (OpenAI family 148), finite scalar-homothetic self-similar systems in any finite ambient dimension have a countable spectrum of one-dimensional projection dimensions. Exact collision subspaces classify the strata, and strict sublevel sets are precisely countable unions of proper linear subspheres, each with a finite word-length entropy certificate. In dimension two, the exceptional directions are at most countable.

The arithmetic application classifies dimension loss and non-Rajchman behavior for products of uniform integer-base missing-digit laws, under `sqrt(b) < m < b` and `gcd(m,b)=1`. Rational projective directions are precisely the directions with dimension loss and nondecaying Fourier transforms. Almost every direction has an L2 density, but Baire-generic directions are singular, full dimensional and Rajchman. A constructive refinement yields computable Liouville slopes with arbitrarily slow decay relative to prescribed effective gauges. A separate example exhibits transcendental exceptional slopes for a transcendental contraction.

## Contents

- `projection_spectrum.tex` — complete manuscript and bibliography.
- `projection_spectrum.pdf` — compiled manuscript.
- `verify_entropy.py` — exact digit convolution and rational interval arithmetic, no external Python packages.
- `verification.txt` — recorded output of the finite verification script.
- `entropy_examples.csv` — certified finite-entropy dimension intervals for ten examples.
- `SOURCES.md` — source provenance and boundaries of the repository survey.
- `PROOF_AUDIT.md` — proof dependency and limitations audit.
- `SHA256SUMS` — file integrity manifest.

## Reproduction

Run the following commands in this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error projection_spectrum.tex
pdflatex -interaction=nonstopmode -halt-on-error projection_spectrum.tex
python3 verify_entropy.py
sha256sum -c SHA256SUMS  # check original files before rebuilding PDF
```

The Python checks confirm finite combinatorial identities and certified intervals. They do not independently establish the infinite-dimensional/limiting claims or verify Lean. The paper uses the user's stipulated assumption about the correctness of imported results. The extension is a candidate for research novelty rather than a claim of priority over the literature or a newly resolved named conjecture.
