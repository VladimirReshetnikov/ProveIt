# The sharp displacement-rank law for implicit matrix products

Research note, 2026-12-03. Start with `paper.pdf` (11 pages).

Given dense integer factors A1,...,Aℓ and C, suppose the residual E=A1...Aℓ−C has Stein displacement rank q=rank(E−Z E Zᵀ)=O(n^ρ), where Z is the down-shift. Assuming the catalog's exact rectangular exponent, dense recovery, exact-size generator recovery, and the scalar squared Frobenius norm have the same optimal deterministic exact-arithmetic exponent:

- 2 for 0≤ρ≤1/2;
- 1+ρ+1/(4ρ) for 1/2<ρ≤1.

Even with invertible factors and an SPD residual of condition number at most 5/3, the lower bound holds. For SPD residuals the determinant and the dense inverse have the same exponent, using an additional classical structured multiplication theorem and the Schur recursion proved in the note. A heterogeneous theorem covers general invertible sparsely separable displacements, including rectangular Stein and Cauchy-like structure. The method does not require a supplied displacement generator or rank.

## Files

- `paper.tex` and `paper.pdf`: complete statement, proof and references.
- `verify.py`: exact rational small-instance verification and illustrative sketch recovery, including heterogeneous fallback and generator identities.
- `verification.json`: recorded output (1,119 assertions passed).
- `SOURCES.md`: provenance and targeted novelty check.
- `PROOF_AUDIT.md`: proof dependencies, endpoint checks and limitations.
- `Makefile`: rebuild and test commands.
- `SHA256SUMS`: file-integrity manifest.

## Reproduce

Python 3 with SymPy 1.14.0 and a standard pdfLaTeX distribution (AMS, Latin Modern, microtype, geometry, booktabs, hyperref, xcolor):

```sh
sha256sum -c SHA256SUMS
make verify
make pdf
```

The reference implementation uses exact dense SymPy arithmetic instead of the assumed fast backends. Its finite checks do not establish asymptotic complexity, prove the imported exponent, or constitute a formal proof replay. This is a conditional mathematical research contribution; publication priority is unverified. No changes were made to the GitHub repository.
