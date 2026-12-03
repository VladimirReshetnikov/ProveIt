# Exact Gaussian inference after random observations

Research note — December 2, 2026. Start with `paper.pdf` (10 pages); `paper.tex` is its complete source.

## Main contribution

Assuming the quantitative sparse Hamiltonian-cycle degree-component border lower bound in ProveIt web entry 379.3, we prove that for every sufficiently large dimension D there is a fixed bipartite graph of maximum degree three and a distinguished leaf for which:

- Exact expected conditional variance and expected log conditional variance under independent random observations require exp(Omega((log D)^2/(log log D)^2)) scalar gates. This permits arbitrary bounded-arity regular smooth gates with ceil(sqrt(D)) derivatives and arbitrary real constants. The graph is fixed, the observation rate is fixed (including 1/2), and the precision matrices are unit-diagonal symmetric M-matrices in any fixed positive-radius spectral neighborhood of the identity.
- A deterministic relative approximation scheme for the variance excess and log variance uses O(D + (ell+1)3^ell) operations, ell=O(log(1/epsilon)) for fixed spectral margin. This part is unconditional and gives a bit-model FPTAS for rational input and fixed rational probability and margin.

A path Laplacian implements an all-or-none survival gadget; a common polynomial denominator lets small-parameter Taylor coefficients reproduce its infinite-coupling limit. The reduction stays inside the admissible well-conditioned domain. Two polynomial interpolations recover the hard Hamiltonian-cycle polynomial. A one-edge Schur complement transfers the result to a leaf and to conditional entropy.

## Files

- `paper.tex`, `paper.pdf`: full statements and proofs.
- `code/verify.py`, `verification.json`: exact finite checks and recorded results.
- `code/approximate.py`, `code/example.json`, `approximation_example.json`: deterministic approximation implementation and actual example output. The reference implementation accepts rational weights; it checks a sufficient row-sum certificate or accepts a separately justified spectral bound with `--trust-bound`.
- `SOURCES.md`: source identifiers and overlap review.
- `PROOF_AUDIT.md`: assumptions, key proof obligations, and limitations.
- `Makefile`, `SHA256SUMS`: reproducibility and integrity.

## Reproduce

```sh
sha256sum -c SHA256SUMS
make verify
make example
make pdf
```

The code uses only Python 3's standard library. Rebuilding the PDF requires a standard pdfLaTeX installation. The finite tests verify the stated finite identities, not the asymptotic lower bound. No Lean formalization or independent validation of the source result was attempted. The result is a candidate new contribution, not a certified worldwide priority claim. No files in ProveIt were changed.
