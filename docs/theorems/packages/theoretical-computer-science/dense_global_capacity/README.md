# Dense Global Constraints at the Sparse Capacity-Mass Scale

Research note, December 2, 2026. Start with `paper.pdf` (10 pages).

## Main contributions

Let K be the total capacity of a sparse nonnegative core, M its incidence count, L the complete binary input length, and H = K log2(2+M/K). Under the catalogued Boolean tensor contraction theorem:

* Dense nonnegative additive side rows of total capacity J = O(H) and capacities b_i can be imposed in deterministic time L^O(1) 2^O(H/sqrt(log(K+2)) + sum_i log(b_i+1)). Only J extra bits of dyadic precision are needed for the finite-difference division. This improves the previous bound from exponential to subexponential for sparse hypergraph matchings with O(K/sqrt(log K)) arbitrary dense unit-capacity resource rows.
* Arbitrary succinct commutative monoid summaries of width D bits can be imposed by transmitting one summary per column block. For M=O(K), D=O(K^0.9/log(K+2)) preserves the sparse-core exponent. This includes dense signed linear constraints and dense low-rank signed perturbations under independent core caps.
* For d modular coordinates with common modulus q, the character method takes L^O(1) 2^O(H/sqrt(log(K+2)) + d log q), assuming q times the column-block bound is O(H). It permits composite and even q. For M=O(K), q=O(K^0.9/log(K+2)) and d log q=O(K/sqrt(log(K+2))) suffice to preserve the core exponent.

The precise conditions, large-binary-capacity fallback, polynomial-space proofs, applications and open problems are in the manuscript. The core must have nonnegative coefficients and nonzero columns; arbitrary dense signed systems without independent core bounds are not covered. The theorem addresses exact deterministic bit complexity, not practical wall-clock performance or optimality.

## Files

- `paper.tex`, `paper.pdf`: full mathematical proof, references and scope.
- `verify.py`: standard-library-only regression suite for composition ranks, heavy branches, weighted summary contractions, exact finite differences with two-adic precision, modular character filtering, signed decoding and saturation.
- `verification.txt`: actual recorded successful test run.
- `sources.md`: source links and dependency/proof audit.
- `Makefile`, `SHA256SUMS`: reproduction and integrity checks.

## Reproduce

```
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

Python 3.8+ and pdfLaTeX with AMS, Latin Modern, microtype, geometry, xcolor, booktabs and hyperref are sufficient. The code uses tiny exhaustive reference backends, not the assumed fast contraction theorem. In particular, metadata candidates in the tests are generated from all raw interval assignments, not by implementing the asymptotic metadata traversal. Tests verify finite identities, not the asymptotic complexity. No independent Lean proof or worldwide priority claim is made; the imported theorem is assumed true as instructed. The repository was read only.
