# RangeInverse: source and dependency ledger

Reviewed on 3 December 2026. This ledger distinguishes imported bounds, related designs, and the construction proved in this delivery.

## Repository snapshots

- Initial ProveIt snapshot used by the main study: `e460e19d2be0231a22b9fac89f8d35ca258bc412`.
- Later ProveIt `main` reference observed during independent design review: `f4dbaf5eec9db18771d7d238a7f645de3ee6fb0b`.
- Durable7 `main` reference observed during that review: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

The independent review fetched individual files through the GitHub connector and recorded their returned Git blob SHAs. A moving branch reference is not used as a substitute for a file hash. The inventory below records the actual reviewed file identities; it does not assert that every file was fetched from the same instant of the moving branch.

## Imported mathematical dependencies

### Rectangular matrix multiplication

The numerical RangeInverse bounds use the upper-bound portion of the full rectangular multiplication law recorded in the following catalog scope:

- Path: `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md`.
- Pinned ProveIt commit: `e460e19d2be0231a22b9fac89f8d35ca258bc412`.
- Git blob SHA, recorded by the main study: `c2802f8ff071abfd34153f02e615880af1e6e360`.
- [Pinned catalog source](https://github.com/VladimirReshetnikov/ProveIt/blob/e460e19d2be0231a22b9fac89f8d35ca258bc412/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md).

For sorted shape exponents x >= y >= z > 0, the law used by BranchWood is

    rho(x,y,z) = x + y + max(0,(x+y)z - xy)^2 / (4xyz).

The catalog scope states the relevant field-uniform result. The numerical use is explicitly under the user's premise that the claimed source results are correct. No upstream Lean build was carried out for this delivery. The separately discussed Uznański route is a characteristic-zero result; it must not be substituted for the all-field scope when stating a finite-field instantiation.

### Persistent inverse backend

The main compact instantiation imports BranchWood's stated theorem.

- Path: `docs/design/linear-algebra/branchwood_persistent_matrix_inverse/paper.tex`.
- Git blob SHA: `241d0c4ac9a9879bc7b0ddd64129b30b1e70af32`.
- [Source paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/linear-algebra/branchwood_persistent_matrix_inverse/paper.tex).
- Reviewed sections: main theorem; exact arithmetic model; general two-scale theorem; scale choices; comparisons and prior-art boundary.

For an n by n nonsingular matrix, BranchWood states:

| Operation or resource | Bound |
| --- | --- |
| Accepted entry update from any retained version | O_epsilon(n^(131/100+epsilon)) amortized |
| Inverse-entry query at any retained version | O(n^(12991/9920)) worst case |
| Determinant query | O(1) worst case |
| Rejected entry update | O(n^(12991/9920)) |
| Initialization with fast factorization | O_epsilon(n^(9/4+epsilon)) |
| Retained and peak space after T accepted backend updates | O(n^2 + T n^(37/31)) |

The exact scales are mu=25/31 and nu=161/320. The query exponent is about 1.3095766; the space coefficient exponent is about 1.1935484. Its guarantee is deterministic, permits arbitrary adaptive branching, and needs no operation horizon. It counts exact field arithmetic and index operations. Its metadata arena is sequential and may append auxiliary indices for old immutable logical versions; lock-free concurrency and reclamation are separate questions.

RangeInverse executes only a constant number of accepted backend updates per accepted rectangle operation. The same asymptotic bounds therefore follow, including all hidden intermediate versions in the update and space count.

## Closest existing designs inspected

| Source | Git blob SHA | Relevance and boundary |
| --- | --- | --- |
| `docs/design/README.md` | `52fa3d39068d2ef53c432fbbb7e38e78d83d9651` | Overview of 45 designs in 11 families |
| `docs/design/linear-algebra/BranchInverse_research/paper.tex` | `a3e35652d8ad94f0f45610b01677b7b98cf0697d` | Real-time persistent inverse; explicitly extends its proof to rank-one updates whose two vectors each have support at most two |
| `docs/design/linear-algebra/midpoint_inverse_forests/paper.tex` | `e1e825222d861063230a376663f77689b01bbf8e` | Four-scale inverse backend; exponent 21/16 and retained-space coefficient exponent 6/5 |
| `docs/design/linear-algebra/ranklens_research/paper.tex` | `5d48d734b16cd62361fd1207cd1e4c367a08fe7d` | Sparse hypothetical changes and nearby-version rank comparisons |
| `docs/design/linear-algebra/branchrank_research/README.md` | `03e1f4475b0fb2fa57815d6db047378addca731f` | Rank-sensitive persistent linear algebra and dynamic matching size |
| `docs/design/persistent-collections/elastic-interval-map/paper/elastic-interval-map.tex` | `d20586405aeade9dfb0cfc737846c82ce17acd85` | Persistent editing of a coordinate line; different operation semantics |
| `docs/design/tree-structured-counting/sparse_tree_inference/paper.tex` | `fbffa443e5bb22cad0318ea9418be85c8a0baaf2` | Sparse edits of factors on a fixed tree; different inference problem |

The independent review read the main design index and all 45 individual design READMEs, then inspected complete papers for the closest inverse/rank designs and selected nearby families. The file `verification/design_catalog_manifest.json` records all 45 README paths and blob SHAs. The scope is a structured survey, not a claim to have rechecked every proof and implementation in every package.

| Family | Designs | Scope |
| --- | ---: | --- |
| `docs/design/linear-algebra/` | 7 | Persistent inverse/determinant, rank, pseudoinverse, and spectral resolvents |
| `docs/design/inner-product-indexes/` | 7 | Persistent inner products, ordered product measures, multiway/offset correlations |
| `docs/design/weighted-product-indexes/` | 3 | Mutable weighted products and lag statistics |
| `docs/design/polynomial-products/` | 3 | Persistent convolution and dynamic symmetric functions |
| `docs/design/quantile-indexes/` | 2 | Weighted quantiles over pairwise sums and paths |
| `docs/design/range-query-indexes/` | 8 | Persistent joins, comparisons, inversions, modes, distinct values, and Jaccard |
| `docs/design/persistent-collections/` | 5 | Acted finger trees, fingerprint ropes, interval collections, priority search queues |
| `docs/design/tree-structured-counting/` | 3 | Separator contraction, tree overlays, and sparse tree inference |
| `docs/design/subgraph-counting/` | 2 | Persistent four-clique and four-cycle statistics |
| `docs/design/string-indexes/` | 3 | Affine equivalence, substring Hamming distance, shared-window substrings |
| `docs/design/distance-indexes/` | 2 | Group betweenness and distances in products of trees |

## Durable7 design context

| Source | Git blob SHA | Relevance |
| --- | --- | --- |
| `README.md` | `a8e25464f331843ffff78c4a2b03df86ef592d43` | Immutable structurally shared collections and branching contracts |
| `docs/reference/semantic-contracts.md` | `b51c2d8bda8acd7224252bf1142615e909b4c5f0` | Failure atomicity, policy identity, no-op behavior, and cross-port contracts |
| `docs/proposals/persistent-delta-map-2026-07-25.md` | `171799490e05223e887d2cf17876c6c352a0f5d4` | Checkpoint-relative exact changes; scoped novelty language |
| `docs/proposals/persistent-run-delta-vector-2026-07-29.md` | `af121d80f3432e6e53004e7b21c0701d9fd4363f` | Persistent run deltas and explicit limits of the update interface |
| `docs/proposals/contextual-rank-sequence-2026-07-25.md` | `55220a73e840bffd9de21289b8291d5318ded809` | Measured persistent sequences and transparent accounting of algebraic costs |
| `docs/proposals/benchmark-independent-next-structures-2026-07-14.md` | `566808318f2a76e153843484a77d793267b7a414` | Library-level operation contracts and implementation boundaries |

Repository: [VladimirReshetnikov/Durable7](https://github.com/VladimirReshetnikov/Durable7).

Durable7 informs the persistent API and validation discipline. RangeInverse is not integrated into, or tested as one of, its nine language ports. Existing names and contracts are not silently redefined.

## Classical and external prior work

1. Jan van den Brand, Danupon Nanongkai, and Thatchaphol Saranurak. *Dynamic Matrix Inverse: Improved Algorithms and Matching Conditional Lower Bounds*. FOCS 2019. [arXiv:1905.05067](https://arxiv.org/abs/1905.05067). This is the principal general dynamic-inverse comparator. It studies entry/column interfaces and explains the role of rectangular multiplication.
2. Jan van den Brand. *Unifying Matrix Data Structures: Simplifying and Speeding up Iterative Algorithms*. SOSA 2021, pp. 1-13. [arXiv:2010.13888](https://arxiv.org/abs/2010.13888); [DOI:10.1137/1.9781611976496.1](https://doi.org/10.1137/1.9781611976496.1). General rational matrix-formula compilation into a larger inverse is prior work. Applying it after introducing difference coordinates gives an alternative route to the range interface.
3. Emile Anand, Jan van den Brand, Mehrdad Ghadiri, and Daniel J. Zhang. *The Bit Complexity of Dynamic Algebraic Formulas and Their Determinants*. ICALP 2024, LIPIcs 297, 10:1-10:20. [Publisher page and paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.10). This separates exact arithmetic bounds from numerical stability and bit complexity and extends matrix-formula maintenance to determinant/rank questions.
4. Jack Sherman and Winifred J. Morrison. *Adjustment of an Inverse Matrix Corresponding to a Change in One Element of a Given Matrix*. Annals of Mathematical Statistics 21(1), 124-127, 1950. [DOI:10.1214/aoms/1177729893](https://doi.org/10.1214/aoms/1177729893). The rank-one inverse formula and its dense quadratic implementation are classical.
5. M. A. Woodbury. *Inverting modified matrices*. Memorandum Report 42, Statistical Research Group, Princeton, 1950. Classical low-rank inverse correction identity, also used and cited by the imported inverse backends.

The targeted query log and resulting novelty boundaries are in `verification/prior_art_review.md`.

## What this delivery proves

The new paper develops and proves the RangeInverse interface and its concrete reduction:

- a difference-coordinate representation of a dense matrix subject to interval-rectangle additions;
- simultaneous sparsity of the transformed update and the desired inverse readout;
- inverse point entries and interval bilinear responses from at most four backend inverse entries;
- an endpoint-valid atomic adapter that routes a constant-support logical update through nonsingular scalar-update states;
- accounting for hidden intermediate versions under unrestricted branching;
- corresponding extensions to sparse transforms, trees, and fixed-dimensional boxes, with their support dependence stated.

The difference-array trick, change-of-basis identities, determinant lemma, rank-one inverse formula, generic persistence, and matrix-formula compilation are not claimed as inventions. The numerical inverse exponents belong to the cited source results. The construction's comparison is against specified existing representations; neither this ledger nor the paper certifies a worldwide first or an optimal lower bound.

