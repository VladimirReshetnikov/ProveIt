# Two sharp identification thresholds for prime-splitting fingerprints

Research note, 1 December 2026.

The 12-page manuscript proves a sharp all-candidate error/erasure threshold, Poisson critical law with a prime-specific normalization, and a second Gaussian threshold for the fraction of individually identifiable fields. It treats both full splitting types and degree-one prime counts. Further results cover almost-lossless expurgation, unconditional simultaneous-height sampling for the unconditioned quartic polynomial family, and an Euler-product correction for squarefree conditioning.

## Files

- `paper.tex`, `paper.pdf`: complete human-readable proof and bibliography.
- `verify.py`: standard-library Python checks of the exact polynomial identities, positivity certificates, local modular counts and generating-function identities; numerical illustrations of the two thresholds.
- `local_counts.csv`: exact local counts and rational disagreement probabilities for 54 primes through 251.
- `rates.csv`: numerical rate and variance values for both alphabets.
- `finite_examples.csv`: exact rational finite-length pair-tail probabilities and illustrative critical sample sizes.
- `verification.txt`: actual output of the verification script.
- `sources.md`: source and scope manifest.
- `VALIDATION.txt`: build and review record.
- `SHA256SUMS`: checksums of the delivered files other than the checksum file.

## Reproduce

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS # before rebuilding, for byte-level integrity
```

Python 3.8+ and a standard TeX Live installation with AMS, Latin Modern, geometry, microtype, booktabs, and hyperref suffice. The generated CSV rate estimates and Euler-product truncations are illustrative, not certified numerical error bounds. The exact finite checks are not substitutes for the analytical proof.

## Scope

The squarefree-discriminant statements rely on the recently claimed quartic squarefree-values density theorem and use a height-first iterated limit. The raw polynomial scheme uses only classical local algebra, finite-field Chebotarev/Weil, CRT and probability, with an explicit sufficient height bound; it does not require GRH or ERH. The raw scheme may include repeated isomorphism classes unless the additional conditioning in Proposition 6.3 is imposed. No claim of a uniform squarefree height estimate, efficient decoding, independent verification of the imported theorem, Lean formalization, or worldwide priority is made. No GitHub repository files were changed.
