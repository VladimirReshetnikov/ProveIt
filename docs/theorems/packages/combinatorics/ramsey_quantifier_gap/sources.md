# Source and dependency audit

## Repository inspection

The GitHub connector was used to list both requested directories and inspect the main index, web index, OpenAI family index and combinatorics category index. The packages/combinatorics listing included prior work on Euclidean Ramsey configurations, Ramsey multiplicity, and sparse Szemeredi. Relevant statements in web families 159, 160, 161, 170, 171, 172 and 189 were screened; the manuscript uses only family 159 and the sparse Szemeredi package. No repository modifications were made. This was a targeted investigation, not a line-by-line reading of all 270 packages or all 730 manuscripts.

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web

## Exact primary dependencies

1. `docs/theorems/web/openai/combinatorics/159-erdoss-reciprocal-sum-conjecture/159.1-quasipolynomial-bounds-for-arithmetic.md`
   - Git blob SHA returned on reading: `8cfb07dd1573df91eaeec90c3467e89af05ad3de`.
   - Theorem `ap:main`: for each fixed k >= 3, r_k(N) <= C_k N exp(-c_k (log N)^epsilon_k).
   - Original source: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex
   - Status: accepted as an input per the request; not independently checked in this work.
2. `docs/theorems/web/openai/combinatorics/159-erdoss-reciprocal-sum-conjecture/lean.md`
   - Git blob SHA: `e59f720b08039aba6fa8ef62b662bb6e3d62d4d5`.
   - The selected formal theorem is the reciprocal-sum consequence, not the quantitative estimate. The quantitative proofs in this note explicitly require the printed estimate.
3. `docs/theorems/packages/combinatorics/sparse_szemeredi_research/main.tex`
   - Git blob SHA: `108e5e376852d4a7701375d43a6a9d9c313fd7a6`.
   - The local density/supersaturation lemma and weighted union-of-fingerprints proof are adapted, with attribution. The new sparse transfer uses a different hypergraph (blue or graph-independent progressions) and requires the new clique-descent bound. The prior all-blue upper/lower sparse estimates are not presented as new.

## External mathematical background

- D. S. Gunderson, I. Leader, H. J. Prömel, V. Rödl, *Independent arithmetic progressions in clique-free graphs on the natural numbers*, Theorem 2.2: https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ArithSeqInGraphs.pdf
- *Independent Deuber sets in graphs on the natural numbers*, section 5 gives a proof via Szemeredi: https://doi.org/10.1016/S0097-3165(03)00100-6
- Conlon, Fox and Sudakov, *Independent arithmetic progressions*: https://arxiv.org/abs/1901.05084
- Saxton and Thomason, *Hypergraph containers*, Corollary 3.6 including its low-edge-set clause: https://arxiv.org/abs/1204.6595

## Novelty and limitations

A targeted web search for independent arithmetic progressions in clique-free graphs, sparse/random independent progressions, and reciprocal-sum variants located the earlier qualitative theorem and results for graphs with few edges. A GitHub search for independent arithmetic progressions did not reveal the same fixed/adaptive separation. These searches are not exhaustive and do not establish priority.

The claimed original contribution is the quantitative graph-palette descent and sparse transfer, the all-k triangle-witness deletion construction and exponent, and the resulting finite and weighted infinite order-of-quantifiers separation. The bare qualitative fixed/adaptive separation can be derived without the new AI estimate by classical Szemeredi; the explicit vanishing-density rate and weighted recurrence conclusions use that estimate. No exact adaptive threshold is claimed. There is no assertion that any previously listed open problem has been solved, or that any part of this note has been formalized in Lean. The supplied program checks only finite arithmetic and combinatorial claims.
