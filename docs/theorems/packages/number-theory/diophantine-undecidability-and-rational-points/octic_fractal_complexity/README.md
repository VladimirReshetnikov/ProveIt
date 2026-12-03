# Fractal dimensions and analytical-hierarchy hardness on nearly round algebraic spheres

Research manuscript, December 1, 2026. Start with `paper.pdf` (10 pages, or see the PDF metadata for the final page count).

## Main results

Conditional on the cited marked-octic theorem and the Diophantine definition of integers in the rationals, the paper proves:

- In one fixed ambient dimension, the exact spectrum of Hausdorff dimensions of one-coordinate projections of rational-point closures on smooth nearly round affine octics is the set of [0,1] reals left-c.e. relative to the second Turing jump. One projected dimension has the third-jump Turing degree.
- Exact Sigma^0_3/Pi^0_3 and Sigma^0_4/Pi^0_4 threshold classifications, including equality to any fixed rational dimension.
- Pi^1_1-complete countability even for zero-dimensional projections with computable finite Hausdorff nets. The reduction comes from well-foundedness of computable infinitely branching trees.

The octic inputs are smooth and geometrically integral, real-analytically nearly round and strictly convex, everywhere locally integral, and have nonempty rational loci. These are properties of the hypersurfaces; the dimension and countability statements concern the specified one-coordinate projection, **not** the full ambient rational-point closure. The new fractal and hierarchy proofs are independent of the imported arithmetic results.

## Files

- `paper.tex`, `paper.pdf`: complete proofs and bibliography.
- `verify.py`: exact-rational finite constructions (Cantor digit sets, activation levels, sparse tree words and finite nets). Standard library only; Python 3.10+.
- `verification.json`: recorded verification output.
- `build_and_check.txt`: final compilation and verification summary.
- `sources.md`: source and assumption record.
- `SHA256SUMS`: integrity manifest.

## Reproduction

Run:

```sh
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
sha256sum -c SHA256SUMS
```

The hash command verifies the delivered snapshots; PDF metadata can change after recompilation. The verification script does not produce a universal DPRM polynomial or a concrete compiled octic. The proof of existence of a uniform compiler fixes a valid integer-definition polynomial and a DPRM representation of the universal enumerator relation; no numerical universal dimension or expanded coefficient table is claimed. No proof assistant was run. The limited literature comparison does not certify historical priority. The GRH catalog was surveyed at README level but is not used. No GitHub files were modified.
