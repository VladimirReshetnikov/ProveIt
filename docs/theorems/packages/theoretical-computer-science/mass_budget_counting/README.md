# Subexponential exact counting in nonnegative integer programming

Research package — 2026-12-02.

## Main result

Assuming the catalogued Boolean tensor-contraction theorem (OpenAI family 378), a uniform deterministic algorithm exactly counts nonnegative integer solutions subject to individual interval bounds and arbitrary polynomial-time-testable row-local admissibility conditions on `Ax`, with finite row capacities `b_i`.

Let `K = sum(b_i)`, `M = nnz(A)` and `L` be the explicit binary input length. Its time bound is

```
L^O(1) * 2^O(min(K, K log(2+M/K)/sqrt(log(K+2))))
```

and its working space is polynomial in `L`, even when the capacities are binary and very large. `K=0` is treated separately. All logarithms are base two. Unbounded individual multiplicities are allowed on nonzero columns, with finite implied upper bounds. The algorithm does not expand multiplicities into binary variables. It also handles statistic profiles (total multiplicity or support size of the nonzero columns), ranking/unranking and exact uniform sampling by self-reduction.

Applications: arbitrary-rank hypergraph exact covers and packings; degree-constrained hyperedge multisets; sparse cell-bounded contingency tables and multiple marginal constraints. For `M=O(K)` the exponential factor is `2^O(K/sqrt(log K))`; when `M/K = 2^o(sqrt(log K))`, it is `2^o(K)`. The dense regime uses an exact finite-difference fallback. The result is not a subexponential-in-vertices algorithm for arbitrary dense permanent, nor is it a polynomial-time integer programming algorithm.

## Files

- `paper.tex`: complete theorem statements, mathematical proof, complexity ledgers, applications and further questions.
- `paper.pdf`: compiled 10-page paper.
- `verify.py`: standard-library Python reference implementation of the rank encoding, sparse-table realization of record contractions, independent brute-force comparisons and dense finite differences.
- `verification.txt`: actual output from the test run.
- `sources.md`: retrieved source paths, upstream blob identification, and novelty boundary.
- `SHA256SUMS`: checksums of the delivered files (excluding itself).

## Reproduce

```
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

To verify the original delivered bytes, before rebuilding, run `sha256sum -c SHA256SUMS`.

## Status

The upstream theorem is assumed correct as requested. The proof of the new transfer is given in the paper, not independently machine-formalized or peer-reviewed. The Python checks verify finite reductions and examples, not the fast upstream algorithm or the asymptotic time bound. The work was compared with relevant catalog entries and a limited literature search, but absolute novelty and breakthrough status have not been established. No changes were made to the GitHub repository.
