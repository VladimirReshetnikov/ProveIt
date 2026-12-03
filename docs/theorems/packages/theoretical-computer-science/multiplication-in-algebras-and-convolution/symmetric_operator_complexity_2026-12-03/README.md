# The sharp exponent of permutation-invariant matrix multiplication

Research packet, 3 December 2026. Read **paper.pdf** (10 pages); the editable source is `paper.tex`.

## Results

- Over any characteristic-zero field, multiplication of permutation-invariant operators on n two-dimensional tensor factors, in any fixed local orbit-sum basis, has formal arithmetic exponent `1 + omega_F`, where `omega_F` is the square matrix-multiplication exponent. Under the catalogued result `omega_F = 9/4`, this is exactly `13/4` in n or `13/12` in the compressed dimension `binom(n+3,3)`.
- An explicit bidirectional Schur-coordinate transform has cost `O_epsilon(n^(3+epsilon))`. The new factorization is a binomial convolution followed by a Newton polynomial transform at nodes `k(n+1-k)`, with diagonal scalings. This handles the original input and output coordinates, including symmetrized Pauli coordinates over C, without expanding the exponential Hilbert space.
- The exact asymptotic rank is `sum_{k=0}^{floor(n/2)} (n-2k+1)^omega_F`; with the stipulated exponent this is `(2/13 + o(1))*n^(13/4)`. The same arithmetic exponent applies to the single scalar trace `Tr(XYZ)` of three arbitrary invariant operators.
- For every fixed split semisimple algebra A of dimension D with matrix block sizes d_i and L = sum d_i, the symmetric tensor-power algebra has an exact Weyl-dimension rank sum, an explicit gamma-product leading coefficient, and conditional polynomial exponent `D-1+(D-L)/8`. The latter is an arithmetic exponent in split-block coordinates; the original-coordinate transform is proved for the two-dimensional local matrix case, not general A.

## Reproduce

```
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

Python 3.9+ with standard library only; pdfLaTeX with standard AMS, Latin Modern, geometry, hyperref, booktabs, microtype, and fancyhdr packages. The delivered test run passed 11,746 assertions, of which 11,736 used exact rational or integer arithmetic and 10 compared gamma constants numerically. The finite reference implementation uses elementary polynomial and matrix kernels; it validates identities, not the claimed fast asymptotic runtime. The fast algorithm is specified and analyzed in the paper. The numerical exponent is conditional on the stipulated square exponent; the equivalence in terms of omega_F uses classical spectral duality. No Lean formalization, independent proof certification, bit-complexity claim, or worldwide novelty certification is made. No GitHub files were modified.

## Contents

- `paper.tex`, `paper.pdf`: full mathematical statements and proofs.
- `verify.py`, `verification.json`: exact checks and recorded output.
- `SOURCES.md`: provenance, imported theorem and limited overlap review.
- `PROOF_AUDIT.md`: main obligations and limitations.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.
