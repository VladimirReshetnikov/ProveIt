# Spectral-moment hiding

Research note, 3 December 2026. Start with `paper.pdf`.

## Main contributions

For every fixed moment index ℓ≥3, an explicit thin family of N×N real positive-definite correlation matrices fixes the first ℓ−1 spectral moments exactly. The ℓth moment, or equivalently the first unknown characteristic-polynomial coefficient, has optimal arithmetic exponent 9/4 assuming the catalogued theorem 379.6. The bound holds even when the condition number tends to 1 arbitrarily quickly. The lower bound applies to bounded-arity C³ scalar computation trees with comparisons, on the promise itself.

For every fixed k≥2, two correlation matrices with individual spectra {1−δ,1+δ} of equal multiplicities, fixed product determinant, and fixed first k−1 joint moments have the same sharp complexity for the kth joint moment. Two half-rank orthogonal projections with fixed diagonal 1/2 have the corresponding principal-angle result.

The proof is a block-cycle holonomy identity and a separated-third-jet rank bound. The latter is proved directly, including the passage to an open execution cell on a thin family; no assumption that the algorithm is regular at the identity is necessary.

## Files

- `paper.tex`, `paper.pdf` — full proof, statements, sources, and scope.
- `verify.py`, `verification.json` — exact rational finite identity tests (301 checks passed).
- `SOURCES.md` — inspected source paths, assumptions, and novelty comparison.
- `PROOF_AUDIT.md` — critical proof steps and limitations.
- `Makefile`, `SHA256SUMS` — reproduction and integrity.

## Reproduction

```
sha256sum -c SHA256SUMS
make verify
make pdf
```

Python 3.8+ standard library and pdfLaTeX with common AMS/Latin Modern packages suffice. The reference computations use ordinary dense operations and exact fractions; they do not implement or benchmark the assumed asymptotic multiplication algorithms.

The upstream result is taken as correct as requested, not certified here. The proof is a new proposed transfer; it is not independently peer-reviewed or proof-assistant checked, and worldwide priority is not established. Only exact scalar complexity is claimed, not bit complexity, numerical stability, approximate spectral computation, or a matching exponent when moment order grows with dimension. No GitHub files were changed.
