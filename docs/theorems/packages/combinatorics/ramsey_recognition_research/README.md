# The exact information complexity of Euclidean Ramsey recognition

Research note — December 1, 2026.

The paper develops a polynomial-certificate formulation of the Euclidean Ramsey tensor criterion, proves a sharp second-Turing-jump classification of recognition on Cauchy names, and proves local F-sigma completeness and an exact six-dimensional Hausdorff-measure law for the locus of Ramsey circle configurations. The hardness already holds on a uniformly separated seven-point analytic family with polynomial-time computable names. With the imported Jones small-spherical-set theorem, the threshold in affine dimension d >= 2 is exactly d+5 vertices.

## Files

- `paper.tex`: complete source, including proofs, imported hypotheses, comparisons, and further research questions.
- `paper.pdf`: compiled manuscript.
- `verify.py`: exact rational/symbolic checks of the heptagon obstruction, generic seven-node moment identity, two-projective-block identity, a finite polynomial certificate, and fast Cauchy names for the sparse-bit construction.
- `verification.txt`: actual verification output.
- `SOURCES.md`: source provenance and dependency scope.
- `Makefile`, `requirements.txt`: build and verification instructions.
- `SHA256SUMS`: checksums of the delivered files (excluding the manifest itself).

## Reproduce

Use Python 3.10+ and SymPy (tested with 1.13.1 or later; see `requirements.txt`) and a standard TeX Live distribution including Latin Modern, amsmath, amssymb, amsthm, mathtools, microtype, booktabs, geometry, xcolor, hyperref.

```sh
python -m pip install -r requirements.txt
make verify
make paper.pdf
sha256sum -c SHA256SUMS  # verify the as-delivered package before rebuilding
```

The scripts check finite identities, not the general theorems. In particular, the rational sample of the generic seven-node obstruction is a test of its matrix identities with prescribed symbolic velocities, not a non-Ramsey instance. The exact-ideal recognition algorithm is specified and proved terminating in the paper; the package contains an illustrative certificate check, not a general optimized syzygy solver.

## Status

The OpenAI tensor classification (family 172) is taken as an imported theorem, not independently verified here. The trivial lower-cardinality side of the sharp threshold additionally uses the reported Jones spherical m+4 result. The non-Ramsey heptagon is due to Pálvölgyi; the note derives its obstruction directly from the imported tensor criterion. The generic-seven obstruction, arithmetic rigidity bound, and two-projective-group positivity have antecedents. The candidate new contributions are the exact polynomial certificate enumeration and full-ideal decision test, one-call/second-jump recognition classification, local Borel completeness, and local Hausdorff-measure classification. No claim of exhaustive priority, peer review, or new Lean formalization is made. No changes were written to the repository.
