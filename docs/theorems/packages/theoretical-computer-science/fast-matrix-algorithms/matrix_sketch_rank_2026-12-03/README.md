# Sharp complexity of linear sketches of matrix products

Research note, 3 December 2026. Start with `paper.pdf`.

Let `L` be any surjective linear map from n-by-n matrices to F^r. Assuming the exact rectangular matrix multiplication exponent catalogued in ProveIt, the tensor of `L(AB)` has asymptotic rank, geometric border rank and ordinary rank at least

    n * sqrt(r) * exp((log(r))^2 / (16*log(n))).

Equality in asymptotic rank occurs exactly for r = k^2 and measurement spaces that are tensor products of two k-dimensional subspaces, equivalently a k-by-k block up to invertible row/column coordinate changes. The optimal exact scalar arithmetic exponent at r = n^(2 beta + o(1)) is 1 + beta + beta^2/4. The paper also proves a rectangular extension, a finite sandwich within factor four (approaching one in the square case as r grows), an entropy-sensitive lower bound and a generic-chart circuit transfer.

## Contents

- `paper.tex`, `paper.pdf`: full statements and proofs, 12-page manuscript.
- `verify.py`, `verification.json`: reproducible finite tests, exact rational algebra and combinatorics, with floating-point checks for entropy and rounded sizes.
- `SOURCES.md`: source provenance, assumptions and comparison scope.
- `PROOF_AUDIT.md`: proof obligations, limitations and validation notes.
- `Makefile`, `SHA256SUMS`: reproduction and integrity.

## Reproduce

Python 3.8+ (standard library only) and pdfLaTeX with common AMS, Latin Modern, geometry, hyperref, microtype and fancyhdr packages.

```sh
sha256sum -c SHA256SUMS  # before rebuilding PDF
make verify
make pdf
```

This is a human-readable mathematical derivation conditional on Input R, not an independent certification of that input, machine-checked proof or claim of established publication priority. The structural hashing and degeneration reductions are unconditional. The result concerns fixed exact linear measurements, not approximate sketches, numerical stability, or bit complexity. No GitHub files were modified.
