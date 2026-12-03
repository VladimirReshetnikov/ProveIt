# Exact complexity of batched tree-path matrix statistics

**Start with `paper.pdf` (11 pages).** Research note prepared December 2, 2026. The chosen topic is exact arithmetic complexity of path cross-moment and covariance workloads. The supplied theorem collection, including its `web` directory, was inspected using the GitHub connector.

## Results

For a tree and a fixed offline collection of nonempty query paths, attach independent vectors x_e and y_e to each edge. A query returns the sum of x_e y_e^T along its path. Group edges by their distinct nonzero path-incidence signatures s, with multiplicities m_s.

- **Unconditional structural theorem:** every subset of distinct signatures of rank r >= 2 has at most 3r-3 members; rank one has at most one. This holds over every field. Three independent families suffice and sometimes are necessary. On an interval, two suffice and sometimes are necessary.
- **Unconditional tensor theorem:** writing T for the workload tensor and D for the direct sum of independent matrix multiplication tensors MM(p,m_s,d), ordinary and asymptotic rank satisfy R(D)/3 <= R(T) <= R(D) (likewise for asymptotic rank); factor 2 on a line.
- **Conditional sharp exponent:** assuming catalog inputs R and S, the exact arithmetic complexity of the full workload, and even of one scalar with independent matrix readouts, is between constant times asymptotic_rank(D)+q*p*d and this quantity times H^epsilon for every fixed epsilon > 0, where H=2+N+q+p+d. The real lower bound applies to bounded-arity C^3 primitives and comparisons on arbitrary nonempty open data domains. The price formula in the paper expresses asymptotic_rank(D) using only the multiplicities.
- **Conditional worst-case law:** for N edges, q paths of length <= L, and p,d feature dimensions, the sharp cost is q*rho(p,h,d) up to subpower factors, where h=min(L,max(1,ceil(N/q))) and rho is the assumed exact rectangular asymptotic rank. Centered covariance has the same worst-case exponent over the reals when N,L >= 2. The worst case is attained on line trees.

For N=n^2 and p=d=q=n, nested distinct queries have exponent 25/8; disjoint queries have exponent 13/4. Thus the workload matters, not just its dimensions.

## Reproduce

Python 3.10+ standard library suffices for the exact checks. A standard pdfLaTeX installation with AMS packages, geometry, lmodern, hyperref, microtype, xcolor, enumitem and booktabs rebuilds the paper.

```sh
sha256sum -c SHA256SUMS
python3 verify.py
make pdf
```

`verify.py` implements an exact canonical persistent parity trie, compares groups to independent BFS paths, tests the hereditary rank bounds over Q and three finite fields, checks matrix and centered-statistic aggregation and the independent-family extraction, constructs sharp examples, and verifies cutoff and exponent identities with exact arithmetic. The reference code materializes signature tuples for testing and uses a Python dictionary for exact interning. Its naive arithmetic backend and test-only materialization are not a performance benchmark or implementation of the asymptotically fast upstream schemes. The manuscript specifies a deterministic balanced-search-tree implementation that keeps canonical identifiers rather than materializing signature vectors.

## Scope and status

The numerical exponents rely on the user's instruction to accept the catalogued exact rectangular matrix multiplication and asymptotic sum formulas. Their upstream proofs are not independently validated in this package. The incidence lemma and tensor-transfer proof are unconditional, apart from standard classical matroid partition. The new proofs are human-readable, not Lean-formalized or peer-reviewed. The literature screen was limited; worldwide novelty and breakthrough priority are not certified. Costs are exact scalar-operation counts, not bit complexity, approximate computation or empirical wall-clock time. Fixed discrete workload processing is separately bounded; unused input data need not be read under random access. No GitHub changes were made.

`SOURCES.md` records the source inspection and dependence; `verification.txt` contains actual output; `BUILD.txt` records the compilation and visual audit.
