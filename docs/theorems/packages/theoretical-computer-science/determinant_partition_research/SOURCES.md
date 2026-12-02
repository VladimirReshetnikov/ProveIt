# Source and novelty audit

Inspected December 2, 2026 via GitHub and targeted public search. The source theorem collection is large (212 research packages and a web catalog of 375 OpenAI result families at the inspected snapshot). This is a targeted audit, not an exhaustive review of every statement.

## Primary nonclassical assumption

- **OpenAI, The Exponential Time Hypothesis is False (October 25, 2026)**. The source theorem is `thm:tensor-contraction` in `build/quantitative-reduction.tex`. Directly retrieved the statement from the pinned source: <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex>. It is a Boolean bipartite tensor theorem over `(Z/2^p Z)[V]/(V^ell)` with O(s) wires, degree at most ceil(s^0.9), p and ell O(s), and uniform entry-evaluation hypotheses. The time is polynomial times `2^{O(s/sqrt(log s))}`, with polynomial space. This exact statement, not merely the bounded-width SAT corollary, is needed.
- ProveIt mirror of the family: <https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/378-disproof-of-the-exponential-time/378.1-the-exponential-time-hypothesis-is-false.md>. Blob: `734300dc2f30bd148ece70919487e8c6d89cd921`.

## Direct methodological predecessor

- **Rank-compressed signed tensor networks for exact degree-constrained forest counting**, ProveIt package, December 1, 2026: <https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/degree_constrained_forests/forest.tex>. Blob: `64dae1ac914db61fdad62dc500237c1f76230b51`. This contains block sign factorization and rank compression of selected arcs, plus high-in-degree handling for directed forests. The present work explicitly credits those ideas. The general masks, determinant products, synchronized selected-column quantiles, and bounded-minor indicator construction are the extensions in this note.

## Related exact / approximate counting results

- **Approximate counting of common bases of two matroids**, OpenAI, September 23, 2026. <https://github.com/openai/math/tree/main/preprints/Approximate-counting-of-common-bases-of-two-matroids-September-23-2026>. ProveIt web family 114: <https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/114-approximate-counting-of-common-integer>. Family README blob `ed5ec2a8003a52d7f3bdfeae16c13bbf06c1a85a`. It proves a polynomial randomized approximation scheme for two matroids with independence oracles; the present algorithm is exact, representation-sensitive, and may use more than two factors. Related independent manuscript: Xiaoyu Chen and Kuikui Liu, *An FPRAS for Counting Common Bases of Two Matroids*, arXiv:2610.06724, October 5, 2026: <https://arxiv.org/abs/2610.06724>.
- **Mass-budget counting**: <https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/mass_budget_counting/paper.tex>, blob `42e6da71eee689e8d9612f2996c75e9d9d6c9aa3`. Related rank-encoding and local capacity constraints; not an arbitrary determinant-product theorem.
- **Removing the Exponent Loss in Connected-Subset Counting**: <https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/complexity_transfers_2026-12-02/linear_hash_connectivity.tex>, blob `ef7b2e8d7ebfc5eb2a457c4e18b7b373e4f89b43`. Related approximate counting through hashing and parity projections; the present work uses exact determinant cancellation instead.
- **Subexponential Relative Counting of Connected Vertex Sets**: <https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/connected_counting_research/paper.tex>, blob `09effd3abffc3dd7f85734a5e5b90e6a1bc3ea97`.

## Catalogues inspected

- <https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems>, top README blob `7bc3ab136f0b37194c8551dc910316d04e4f3fb3`. Screened the package index for complexity, tensor, matroid, determinant, matching, counting, and forest results.
- <https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web>, web README blob `985b403abcdc6749a166aefe6a974b19fb95d911`. Inspected the OpenAI TCS category, Anthropic fine-grained algorithms and uniform k-CNF counting statements. These two Anthropic statement files have blobs `d7324932a038d53bf3eb03702dede6b15c693127` and `5c346ed84c9aad974741786ddb47d6bb79bf68f1`. They are useful context but not imported in the proof.
- OpenAI TCS category README blob `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`. Families 107, 120, 130, 137, 138, 378, 380 and 114 were examined at least at synopsis level. The AxiomMath vendor index was present in the web catalog; no AxiomMath number-theory theorem is required here.

## Classical inputs and prior-art search

- L. G. Valiant, *The complexity of computing the permanent*, TCS 8 (1979), 189–201. DOI <https://doi.org/10.1016/0304-3975(79)90044-6>. Used for #P-hardness of bipartite perfect matching counting.
- R. M. Karp, *Reducibility among combinatorial problems* (1972), 85–103. DOI <https://doi.org/10.1007/978-1-4684-2001-2_9>. Used for NP-hardness of perfect 3-dimensional matching.
- R. Lyons, *Determinantal Probability Measures: Appendix*, <https://rdlyons.pages.iu.edu/pdf/bases-appendix.pdf>. Standard Cauchy–Binet formula for the number of bases of a single regular matroid. The manuscript's multi-factor and filtered sums are different; it does not claim the single-factor formula is new.

Targeted searches included `exact counting common bases two graphic matroids counting common spanning trees #P complete subexponential algorithm` and `counting common bases regular matroids determinant product exact algorithm common spanning trees complexity`. They surfaced the two-matroid FPRAS and classical determinant formulas. No literature-wide novelty claim follows from these limited searches. Source premises are accepted as requested; their proofs were not independently audited or run in Lean.
