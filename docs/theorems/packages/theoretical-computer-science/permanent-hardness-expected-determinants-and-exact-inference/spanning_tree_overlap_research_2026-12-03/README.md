# Exact complexity of random spanning-tree overlap

Research note, 3 December 2026. This archive develops a permanent reduction for overlap statistics of two independent weighted spanning trees on one complete graph.

## Files

- `paper.tex` — complete LaTeX manuscript, including all proofs and references.
- `paper.pdf` — compiled 11-page paper.
- `verify.py` — dependency-free Python 3 exact-arithmetic sanity checks and an executable reference implementation of the one-query encoder/decoder, tree enumeration, matrix-tree oracle, exterior algebra DP and uniform recurrence.
- `verification.json` — results from executing the verification script.
- `SOURCES.md` — provenance and assumption ledger.
- `Makefile` — reproducible LaTeX build and verification commands.
- `SHA256SUMS` — checksums of the delivered files other than itself.

## Main claims

For any fixed rational fugacity lambda >= 0 other than 1, exact evaluation of E[lambda^|T intersect U|] is #P-hard by a single exact-value query on K_(2m+2), even with every edge weight in [1-2^(-N^2), 1]. The second vector in the bit reduction is fixed independently of the input permanent matrix. The main algebraic identity is

    [z^k] F_lambda(A_X(z), B(z)) = lambda^j (lambda-1)^m per(X),

on N=2m+2+j vertices. Taking j=0 gives the fixed-fugacity reduction; extracting the coefficient of lambda^j gives hardness for an individual overlap probability. The superpolynomial arithmetic and border-circuit lower bounds are conditional on the accepted AF-V01 and AF-V02 results. The digit reduction, exact evaluation DP, FPTAS on the exponentially shrinking weight box and FPRAS for constant weight ratios are independent of those assumptions.

## Build and verification

Run `make` (requires pdfLaTeX and standard AMS/Latin Modern packages) and `make verify` (requires Python 3.10+; standard library only). The exact oracle in `verify.py` is intentionally slow, using enumeration at small sizes for independent checking; it is not a proposed efficient permanent algorithm. All 65 recorded small-instance checks passed in the delivery environment: 33 forced-gadget checks, 6 single-query decodings, 20 uniform recurrence checks, and 6 exterior algebra checks. These are finite tests, not a formal proof.

## Scope

The two laws may differ. The exact circuit lower bound concerns the two-vector function, not the particular frozen second-vector sequence from the bit reduction. No lower bound for numerical approximation or Boolean polynomial-time algorithms is inferred from the assumed arithmetic bounds. A literature search identified related work on overlap distributions and determinant partition functions; independent novelty certification, peer review and Lean formalization are not included. No changes were made to the upstream GitHub repository.
