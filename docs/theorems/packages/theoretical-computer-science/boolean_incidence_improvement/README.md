# Incidence-algebra multiplication below 3.5^n

Research derivation dated 2 December 2026. Start with `paper.pdf` (8 pages).

## Result

Conditional on the rectangular matrix-multiplication theorem and simultaneous
spectral-price hull in ProveIt, the asymptotic rank of the multiplication tensor
of the two-element chain is strictly less than 3.4982 over every field. Thus
multiplication of general interval functions on the n-dimensional Boolean
lattice takes O_F(3.4982^n) field operations for each fixed field F. In terms of
N = 3^n coefficients, the exponent is at most 1.139846, improving the previous
3.5187786... base and 1.145185 exponent. The paper also proves a general
endpoint-threshold compiler, a bit-cost corollary for integer inputs, and
inversion/powering corollaries.

The key is a disjoint partition of weak triples into endpoint boxes and
middle-vertex boxes. The global numerical bound follows from a finite dyadic
cover, with integer upper enclosures for every tested quantity. The fixed-field
fast rank scheme is guaranteed by the spectral theorem; it is not instantiated
by the verifier. The result is a conditional improvement of the catalogued
bound, not an unrestricted optimality result or a priority certification.

## Contents

- `paper.tex`, `paper.pdf`: full mathematical proof and source references.
- `verify.py`: standard-library-only exact verifier for the spectral cover and
  support partitions; no floating-point comparisons establish the bound.
- `spectral_cover.csv`: 2,540 terminal rectangles with passing inequality and
  scaled upper bound. Endpoints are divided by 2^18; upper bounds by 10^14.
  `power` is the exponent k in the comparison with (17491/5000)^k.
- `verification.json`: actual executed report, including enumeration of
  106,169,680 triple occurrences across ten block types.
- `SOURCES.md`: repository provenance and novelty boundaries.
- `Makefile`: rebuild and check commands.
- `SHA256SUMS`: payload hashes (check before regenerating files).

## Reproduction

    sha256sum -c SHA256SUMS
    python3 verify.py
    make pdf

Python 3.10+ is sufficient. Run Python without `-O` so that assertions are
active. The largest partition test uses a byte array of 4^13 bytes (64 MiB)
plus smaller auxiliary data. The certificate can be checked without exhaustive
partition enumeration using `python3 -c 'import verify; print(verify.verify_cover())'`.
The LaTeX build requires pdfLaTeX and common AMS, Latin Modern, microtype,
booktabs, geometry, xcolor, and hyperref packages. The PDF may differ in metadata
on rebuild. No internet connection is required for verification or compilation.

The new proof uses stipulated upstream results, not an independent Lean replay.
The certificate proves the finite inequalities, not a fast implementation of the
imported theorem. No repository modifications were made.
