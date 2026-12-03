# Data structure designs

This directory holds delivered research documents whose main contribution is a
**data structure**: a representation together with update and query
algorithms and their worst-case or amortized costs. They come from the same
research deliveries as the theorem packages in
[`docs/theorems/packages/`](../theorems/packages/). They are kept here, apart
from the theorem catalog, and their statements are not listed in
[`docs/theorems/RESULTS.md`](../theorems/RESULTS.md).

Each design directory is kept as delivered, except that checksum lists were
removed. It holds the design paper (LaTeX and PDF), usually a reference
implementation and verification script, and the delivery's README and source
notes.

Closely related proposals, which solve the same problem or extend one
another, are grouped into family directories. The layout is
`docs/design/<family>/<design>/`. Designs without a close relative sit
directly in `docs/design/`.

Most of the bounds assume imported results from the
[`web/`](../theorems/web/README.md) catalog. Common ones are:
- the exact rectangular matrix-multiplication exponent (OpenAI family 379);
- the Alman–Vassilevska Williams thin-product entry oracle (AF-F14);
- a counting theorem.

Each entry below names the input it assumes. The algorithmic reductions are
proved in the papers themselves. ProveIt has not checked or formalized any of
these designs.

| Family | Problem | Designs |
| --- | --- | ---: |
| [`matrix-inverses/`](matrix-inverses/) | inverse, determinant, pseudoinverse and resolvent series of a matrix under entry updates, persistently or dynamically | 5 |
| [`inner-product-indexes/`](inner-product-indexes/) | exact inner products, multiway correlations, distances and rank/select between versions of a persistent vector | 6 |
| [`weighted-product-indexes/`](weighted-product-indexes/) | entries of A·diag(w)·B and pairwise vector statistics under updates | 3 |
| [`convolution-indexes/`](convolution-indexes/) | coefficients of products of persistent polynomials and group-algebra elements | 2 |
| [`quantile-indexes/`](quantile-indexes/) | quantiles and range queries over all pairwise sums or two-edge paths | 2 |
| *(no family)* | persistent sequences with range actions; persistent range mode; persistent satisfiability | 3 |

## Matrix inverses

Three fully persistent designs answer the same queries: inverse entries and
the determinant of any historical version of a nonsingular n×n matrix, under
single-entry updates applied to any version. They differ in how they charge
replay on a branching version tree. SpectralJet applies the same checkpoint
technique to a matrix over a truncated polynomial ring, whose inverse holds
the walk series. The pseudoinverse design is dynamic rather than persistent.

- [`BranchInverse_research/`](matrix-inverses/BranchInverse_research/paper.tex):
  **BranchInverse**, a real-time persistent inverse.
  - An incremental checkpoint scheduler on the version tree pays for updates,
    and a bordered LDU representation survives checkpoint changes.
  - Under the balanced rectangular exponent: O(n^((1+√3)/2)+ε) worst-case
    updates, O(n^((1+√3)/2)) entry queries, O(1) determinant queries, and
    O(n² + m·n^((7−√3)/4)) space.
  - With only the catalogued square and half-thin bounds: O(n^(7/5)+ε)
    updates.
- [`branchwood_persistent_matrix_inverse/`](matrix-inverses/branchwood_persistent_matrix_inverse/paper.tex):
  **BranchWood**, a two-scale inverse index.
  - Replay is charged by marking an ancestor halfway along an overlong path,
    and low-rank differences are stored between microcheckpoints.
  - Under the full rectangular bounds: O(n^1.31+ε) amortized updates,
    O(n^(12991/9920)) worst-case entry queries, and O(n² + U·n^(37/31))
    space. With only the square and dual bounds, the exponent is 43/32.
- [`midpoint_inverse_forests/`](matrix-inverses/midpoint_inverse_forests/paper.tex):
  **midpoint inverse forests**, a four-scale hierarchy.
  - Uses midpoint marking plus a Schur-complement suffix identity, which
    rebases an old version without replaying its history.
  - Under the rectangular bounds: O(n^(21/16)+ε) amortized updates,
    O(n^(21/16)) worst-case entry queries, and O(n² + T·n^(6/5)) space.
  - Also gives an unconditional subquadratic bound via Strassen
    multiplication, and exponent 7/5 from ω = 9/4 alone.
- [`SpectralJet/`](matrix-inverses/SpectralJet/paper.tex): **SpectralJet**,
  a persistent index for length- and cost-marked walks,
  characteristic-polynomial prefixes and nonbacktracking zeta functions of a
  dynamically changing graph, with T = (K+1)(C+1) for length cutoff K and
  cost cutoff C.
  - Under the rectangular bounds: Õ(T·n^(1.309982+ε)) amortized arc
    updates from any version, Õ(T·n^1.3096) worst-case truncated
    walk-series queries for any endpoint pair, and O(1) coefficients of the
    closed-walk series, reciprocal zeta function and characteristic prefix.
  - A weighted Ihara–Bass reduction turns each arc assignment into four
    entry edits of an n×n matrix. The construction is valid in every
    characteristic.
- [`dynamic_pseudoinverse_results_2026-12-02/`](matrix-inverses/dynamic_pseudoinverse_results_2026-12-02/paper.tex):
  **dynamic pseudoinverses through rank changes**, for positive semidefinite
  matrices under constant-support rank-one updates.
  - Maintains the Moore–Penrose inverse, nullspace projector, rank,
    pseudodeterminant and the trace of the pseudoinverse.
  - When the nullity is O(n^0.503236), updates and entry queries cost
    O(n^1.309914+ε) in the worst case, under the rectangular bounds.

## Inner-product indexes

All six maintain a branching history of fixed-dimensional integer vectors
and answer exact queries between two (or, for AnchorTensor, several)
arbitrary versions. They build on the
static thin-product oracle AF-F14, with the landmark idea of
`landmark_gram_index` as the common core.

- [`landmark_gram_index/`](inner-product-indexes/landmark_gram_index/paper.tex):
  **landmark Gram index**, full inner products.
  - A generic conversion turns a static thin-product oracle into an online
    persistent structure.
  - O(D^0.437) worst-case queries, O(N/D^0.437) amortized updates, and
    O(N²/D^0.937) space.
- [`BranchGram/`](inner-product-indexes/BranchGram/paper.tex):
  **BranchGram**, with compressed checkpoints.
  - A midpoint-promotion rule keeps a marked ancestor within 2k edges of
    every version, and Gram-product slabs are stored compressed.
  - O(D^0.437 + k·log(D+1) + log(N+2)) worst-case queries, and batch
    checkpoint integration without materializing Gram entries.
- [`sparse_bridge_range_gram_2026-12-03/`](inner-product-indexes/sparse_bridge_range_gram_2026-12-03/paper.tex):
  **sparse-bridge range Gram indexes**: range-restricted inner products,
  squared distances, and selection by distance mass. On bit vectors these
  give historical Hamming rank and the position of the k-th disagreement.
  - With h = Θ(√D): O(√D) worst-case queries, O(N/√D) amortized updates,
    and O(N²/D^0.5315) space.
- [`pooled_persistent_product_measure/`](inner-product-indexes/pooled_persistent_product_measure/paper.tex):
  **pooled persistent product measure**: the coordinatewise product of two
  versions, treated as an ordered measure.
  - Supports interval masses, weighted rank and selection, successor, and
    support reporting.
  - All blocks at one depth share a single inner-product arena:
    O(D^0.437·log D) worst-case rank and select, and O(N·D^(−0.437)·log D)
    amortized updates.
- [`AnchorTensor_research/`](inner-product-indexes/AnchorTensor_research/paper.tex):
  **AnchorTensor**, multiway correlations: the sum of coordinatewise
  products of up to r ≥ 3 retained versions.
  - Freezing the newest r−2 checkpoints into the weight vector leaves a
    two-argument thin product, compressed with AF-F14 at each checkpoint
    promotion.
  - For N ≥ c·D^18.437: Õ(D^0.437) worst-case queries,
    Õ(1 + N^(r−1)/D^(0.437r+0.063)) amortized updates and
    Õ(D + N + N^r/D^(0.437r+0.063)) space. For r = 3 the update bound is
    Õ(N²/D^1.374).
- [`persistent_mosaic_gram_2026-12-03/`](inner-product-indexes/persistent_mosaic_gram_2026-12-03/paper.tex):
  **Persistent Mosaic Gram**, vectors built from a preprocessed dictionary.
  - Supported updates: point assignments, affine range actions, painting a
    range from a dictionary row, and range copying across versions.
  - O(log D) worst-case updates, and interval inner products between
    dictionary fragments in O(min{D, b + D^0.437}).

## Weighted-product indexes

These answer exact entry queries to a product with a mutable middle factor,
or pairwise statistics between mutable vectors. All three assume AF-F14.

- [`hot_endpoint_compressed_snapshots_2026-12-03/`](weighted-product-indexes/hot_endpoint_compressed_snapshots_2026-12-03/paper.tex):
  **hot-endpoint compressed snapshots**: entries of A·diag(w)·B, with point
  assignments to all three operands.
  - For N ≥ D^18: O(N²/D^0.063) preprocessing, O(N) amortized local
    updates, O(N²/√D) global updates, and O(D^0.437) worst-case queries.
- [`compressed_weighted_intersection_research/`](weighted-product-indexes/compressed_weighted_intersection_research/paper.tex):
  **compressed weighted-intersection indices**: the same product, with a
  fully persistent weight vector.
  - A compiler from static indexes gives Õ(N²/D^(1/2)) worst-case updates
    and Õ(D^0.437) queries. A certified oracle tradeoff improves the update
    denominator to D^0.5042.
- [`LagRange_research/`](weighted-product-indexes/LagRange_research/paper.tex):
  **LagRange**, dynamic indexes for the distribution of differences b − a
  between weighted coordinates of two vectors.
  - Answers gap-interval counts, lag order statistics and a sparse lag
    histogram.
  - For N ≥ D^18: Õ(N·D^0.563) amortized updates and O(D^0.437)
    worst-case interval-count queries. A masked variant supports pair
    selection and reporting.

## Convolution indexes

- [`BranchConv_research/`](convolution-indexes/BranchConv_research/paper.tex):
  **BranchConv**, persistent polynomial-product indexes for two coefficient
  arrays.
  - Queries return a product coefficient or a polynomially weighted interval
    sum.
  - With the formal convolution bound (OpenAI 379.4):
    O(√n·(1+log n)^(1/4+ε)) worst-case updates and queries.
- [`ForkConvolve/`](convolution-indexes/ForkConvolve/paper.tex):
  **ForkConvolve**, the noncommutative analogue: coefficients of ordered
  products of two historical group-algebra elements.
  - Given static convolution cost T(N): O(b) worst-case queries and
    O(log(U+2) + T(N)/b + U·T(N)/b²) amortized updates.
  - With ω = 9/4 on extraspecial 2-groups: cross-version exponent 17/24,
    and same-version exponent 9/16.

## Quantile indexes

- [`quantile_product_research/`](quantile-indexes/quantile_product_research/quantile_product.tex):
  a **truly subcubic index for weighted quantiles** of the pairwise sums
  A_ik + B_kj.
  - Assumes the Alman–Vassilevska Williams selected-entry data structure.
  - Õ(n^(3−7/3000)) preprocessing, then Õ(n^(1−7/3000)) expected queries.
- [`weighted_range_quantile_research/`](quantile-indexes/weighted_range_quantile_research/manuscript.tex):
  **all-pairs orthogonal path queries and bottleneck quantiles**: weighted
  two-edge paths with orthogonal restrictions on both edges.
  - Under the rectangular exponent: O(n^(4−2r+r²/4)+ε) preprocessing and
    Õ(n^r) queries.
  - One query per ordered pair costs O(n^(8−2√7)+ε) in total.

## Designs without a family

- [`acted_persistent_finger_tree/`](acted_persistent_finger_tree/paper/apft_paper.tex):
  the **Acted Persistent Finger Tree** (APFT), a fully persistent sequence.
  - It combines the O(1) amortized endpoint operations and O(log min)
    concatenation of 2–3 finger trees with lazy monoid-action range updates,
    including non-invertible ones, and range reversal.
  - Range updates and reversals are finger-localized, and lookups and range
    queries allocate nothing.
  - Unconditional: it uses no imported theorem. It has a Python
    implementation with differential tests and benchmarks.

- [`branchmode_research/`](branchmode_research/paper.tex): **BranchMode**,
  real-time fully persistent exact range mode for a fixed-length array under
  point assignments.
  - Under the rectangular bounds, both operations take worst-case
    O(n^(τ+ε)), where τ = (62 − √977)/47 ≈ 0.6541. This is below the
    published 0.655994 for ephemeral dynamic range mode.
- [`psci_dynamic_sat_model_counting_2026-12-03/`](psci_dynamic_sat_model_counting_2026-12-03/paper.tex):
  **persistent separator-contraction indexes** for clause insertions and
  deletions on a fixed tree of variable bags.
  - Assumes AF-E01.
  - Worst-case updates in 2^o(B)·log(m+1), and constant-time satisfiability
    queries at any retained version.
  - Further compilers maintain counts modulo a prime, or exact counts when
    the interfaces are small (the latter assuming OpenAI family 107).
