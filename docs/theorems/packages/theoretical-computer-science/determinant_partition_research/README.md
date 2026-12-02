# Exact common bases below the exponential scale

Research note, December 2, 2026.

**Main deliverable:** `paper.pdf` (compiled from `paper.tex`).

## Main mathematical claims

Assuming the Boolean tensor-contraction theorem in OpenAI's October 25, 2026 ETH manuscript (catalogued as ProveIt web family 378), the paper proves:

1. A general deterministic polynomial-space exact compiler for sums of products of determinants of Boolean-selected submatrices, with time polynomial in input/precision times `2^{O(s/sqrt(log(s+2)))}`. The parameter `s` accounts for mask circuitry, matrix dimensions, the entropy of selected positions and the ring precision.
2. An exact common-base counting algorithm for explicitly represented regular matroids, with the above time and polynomial space when the representations have linear total incidence. A separate rank-sensitive encoding for a fixed number of rank-`r` TU matrices, each with `O(n)` nonzeros on `n <= r^{O(1)}` labels, has time `poly(L) * 2^{O(r log(2+n/r)/sqrt(log(r+2)))}`. This is subexponential in `r` for `n/r = 2^{o(sqrt(log r))}`.
3. A zero-test compiler for products of bounded-determinant indicators, using one-hot choices and inactive determinant copies rather than enumerating exponentially many polynomial monomials.
4. Applications to common spanning trees and co-trees, simultaneous rooted forests, local quotas, exact sampling, and constrained products of determinantal point process weights. Simple cactus reductions illustrate exact counting hardness for two graph factors and decision hardness for three, with pins.

The proofs reuse the block sign and selected-position rank ideas in the existing ProveIt degree-constrained forest paper. New ingredients are the general determinant-product mask construction, bounded-minor zero-test compilation, and canonical selected-column quantiles with shared column tensors. The paper explicitly compares to existing approximation theorems and exponential-in-rank dynamic programming.

## Files and reproducibility

- `paper.tex`: complete manuscript and bibliography.
- `paper.pdf`: compiled and visually inspected manuscript.
- `verify.py`: dependency-free Python reference implementation and exhaustive/seeded finite checks. This is deliberately slow; it evaluates the rank-encoded matching expansion by explicit enumeration, not the imported fast tensor contraction. It tests the identities that justify the reduction.
- `verification.json`: actual output of `python3 verify.py`.
- `SOURCES.md`: source paths, blob hashes, and prior-art search scope.
- `Makefile`: build and verify commands.
- `SHA256SUMS`: hashes of the deliverable files.

From this directory, run:

```sh
python3 verify.py
make pdf
sha256sum -c SHA256SUMS
```

The PDF requires a conventional LaTeX installation with AMS packages, Latin Modern, microtype, booktabs, geometry, hyperref and fancyhdr. The verifier requires Python 3.8+ and only the standard library. Rebuilding the PDF may change its byte hash because of PDF metadata; check hashes before rebuilding.

## Status and limits

The result is a conditional mathematical deduction using the upstream theorem exactly as stated, not an independent reproof of that theorem. The reference implementation confirms finite combinatorial identities, not the asymptotic performance or upstream result. No Lean proof is included. A targeted novelty audit found relevant predecessors but not an identical statement; first-publication priority is not certified. The rank-sensitive time claim has explicit sparsity, rank and ground-set-size restrictions, and does not dominate the classical exponential-in-rank DP in every density regime. No result on arbitrary oracle-access matroids or unrestricted binary matroids is claimed.
