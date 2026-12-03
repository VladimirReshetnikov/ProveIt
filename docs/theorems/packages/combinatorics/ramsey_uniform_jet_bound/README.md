# Degree-independent jet bounds for Euclidean Ramsey configurations

Research note — 2 December 2026.

## Main result

Assuming the OpenAI Math family 172 tensor-field classification, any finite full-span Euclidean configuration in R^d with coordinate field of transcendence degree at most one is Ramsey iff its intrinsic diagonal jet test passes through order

    B(d) = ((d+1)^2)! / (((d+1)!)^(d+1)) - 1.

This is independent of cardinality and of coordinate degrees. The result answers the first further research question in the ProveIt `ramsey_jet_hierarchy` package. The proof also gives sharper rank-dependent sufficient orders and an O_d(L+n) exact-field-operation algorithm for rational motions given by straight-line programs. No polynomial bit-complexity or sharpness is claimed. The general case of higher transcendence degree is not solved.

## Files

- `paper.tex` — complete manuscript and proofs, with further research questions and citations.
- `paper.pdf` — compiled 10-page manuscript.
- `verify.py` — independently replayable exact finite checks of the combinatorial and Wronskian estimates and selected jet-system ranks over Q(T).
- `verification.txt` — recorded successful run.
- `SOURCES.md` — source provenance and novelty scope.
- `requirements.txt` — Python dependency.
- `Makefile` — build and verification commands.
- `SHA256SUMS` — integrity checksums for the delivered files.

## Reproduction

Python 3.10+ and SymPy 1.14.0 were used for the verification. Build the PDF with standard TeX Live (pdfLaTeX, Latin Modern, amsmath, amssymb, amsthm, mathtools, booktabs, microtype, geometry, xcolor, hyperref, fancyhdr).

```sh
sha256sum -c SHA256SUMS       # before rebuilding
python -m pip install -r requirements.txt
python verify.py
make paper.pdf
```

The code is supporting evidence, not a formal proof of the universal result. It intentionally does not run the worst-case dimension-only bound as a large linear system. All symbolic circle tests use the exact field Q(T), not a numerical approximation or an algebraic sample. The positive control is only tested through order two in code; its exact property follows from the imported classification's five-point corollary.

## Status

The only essential nonstandard imported theorem is family 172, taken as true under the requested premise. The previous ProveIt jet hierarchy is used for comparison and lower bounds. The main uniform upper bound and arithmetic-operation result are proved in the manuscript. Priority is provisional; no new Lean verification or independent human review is claimed. No GitHub repository was modified.
