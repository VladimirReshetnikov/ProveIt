# Exact complexity of low-rank matrix products

Research note — 2026-12-02. Start with `paper.pdf` (9 pages).

Under the catalogued exact rectangular matrix multiplication theorem, the paper proves the sharp deterministic arithmetic exponent for recovering the full product or a rank-revealing skeleton of a fixed chain of dense integer matrices, when only the rank of the final product is small. Rational inputs supplied as integer numerator-denominator pairs are also supported. The algorithm finds the rank itself via doubling, without being told a rank bound.

For dimensions n^a_0,...,n^a_l and final rank <= n^r, with r no larger than any a_i, the skeleton exponent is max_i W(a_(i-1),a_i,r); the dense-output exponent also includes W(a_0,a_l,r). For square chains, both equal 2 for r <= 1/2 and 1+r+1/(4r) otherwise. The same square law holds for arbitrary explicit exact-rank factorizations. The model counts exact arithmetic operations, tests, reads and writes, NOT bit operations. The deterministic Wronskian specialization uses large integers. No practical numerical stability or running time is asserted.

## Contents and reproduction

- `paper.tex`, `paper.pdf`: proof, exact bounds, lower-bound reductions, source discussion, further questions.
- `verify.py`: standard-library exact reference implementation of the rank condenser, recursive pivot selection and inverse, rank doubling, skeleton reconstruction, and independent small-case checks. It uses ordinary matrix multiplication, not the imported asymptotic algorithm.
- `verification.txt`: actual deterministic seeded test output.
- `sources.md`: dependency audit and provenance.
- `Makefile`: rebuild and test.
- `SHA256SUMS`: archive payload checksums (excludes itself).

Run `sha256sum -c SHA256SUMS` before rebuilding, `python3 verify.py` for the finite audit, and `make pdf` to rebuild the LaTeX paper with a standard TeX distribution. No network access is needed for these steps.

The requested upstream results are assumed correct. This packet proves the new reductions relative to that assumption; neither the upstream proof nor the new paper has been independently machine-checked here. Targeted catalog and literature searches were undertaken, but neither absolute novelty nor breakthrough priority is certified. No GitHub repository changes were made.
