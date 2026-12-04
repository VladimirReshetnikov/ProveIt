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
| [`linear-algebra/`](linear-algebra/) | inverse, determinant, pseudoinverse, rank and resolvent series of a matrix and DAG path sums under point or rectangle updates, persistently or dynamically | 10 |
| [`inner-product-indexes/`](inner-product-indexes/) | exact inner products, multiway and offset correlations, distances and rank/select between versions of a persistent vector | 7 |
| [`weighted-product-indexes/`](weighted-product-indexes/) | entries of A·diag(w)·B and pairwise vector statistics under updates | 3 |
| [`polynomial-products/`](polynomial-products/) | coefficients of products of persistent polynomials, group-algebra elements and linear factors | 3 |
| [`quantile-indexes/`](quantile-indexes/) | quantiles and range queries over all pairwise sums or two-edge paths | 2 |
| [`range-query-indexes/`](range-query-indexes/) | joins, comparisons, inversions, modes and set intersections over ranges of persistent arrays | 8 |
| [`catenable-sequences/`](catenable-sequences/) | finger trees, catenable deques and ropes: persistent sequences with fast concatenation, splitting and block moves, the summaries they maintain, and comparisons between their versions | 15 |
| [`persistent-collections/`](persistent-collections/) | interval sets, interval maps over an edited line, priority search queues, mergeable affine arrays, globally clipped arrays, reference-diffed and curvature-diffed arrays, and bitvector sets, with richer operations than the classical structures they extend | 9 |
| [`persistent-distributions/`](persistent-distributions/) | weighted distributions on a fixed ordered support: sampling, scaling, comparison, likelihood thresholds, transport, coupling and consensus between versions, on ordered or tree supports | 11 |
| [`tree-structured-counting/`](tree-structured-counting/) | exact satisfiability, partition counts and marginals over a tree under factor or clause edits | 4 |
| [`subgraph-counting/`](subgraph-counting/) | four-clique and four-cycle counts of a graph under persistent edge edits | 2 |
| [`string-indexes/`](string-indexes/) | comparisons between substrings, windows or point sequences, exactly or up to an affine map, a projective map or a renaming of symbols, and changes in their stateful annotations | 6 |
| [`path-indexes/`](path-indexes/) | exact distances, betweenness, and checkpoint-coverage histograms of paths in graphs, DAGs and tree products | 4 |
| [`transport-networks/`](transport-networks/) | exact transport cost after sparse supply changes or new links on cactus and tree networks | 2 |
| [`convex-regression/`](convex-regression/) | persistent convex piecewise functions and exact dynamic isotonic regression and total-variation denoising | 3 |
| [`sparse-deviation-indexes/`](sparse-deviation-indexes/) | dynamic forests, functional graphs, shortest paths over a tree decomposition, and inverses of tree-patterned matrices, whose costs depend only on the current changes from a preprocessed baseline | 5 |
| [`top-k-indexes/`](top-k-indexes/) | persistent top-k sets under bulk priority actions, with coordinated weighted samples | 3 |
| [`expiring-aggregators/`](expiring-aggregators/) | monoid sums of values whose expiry instants are known on insertion | 2 |
| *(no family)* | dynamic Hamming-shell histograms on the Boolean cube | 1 |

## Linear algebra

Three fully persistent designs answer the same queries: inverse entries and
the determinant of any historical version of a nonsingular n×n matrix, under
single-entry updates applied to any version. They differ in how they charge
replay on a branching version tree. SpectralJet applies the same checkpoint
technique to a matrix over a truncated polynomial ring, whose inverse holds
the walk series. BranchRank builds a rank index on an inverse backend such as
BranchWood, and RankLens adds cheap comparisons between nearby versions to
it. PanelPatch extracts inverse submatrices from BranchWood, RangeInverse
reduces rectangle updates to any point-update inverse index, and ForkFlow
specializes the inverse-update formula to acyclic transfer networks. The
pseudoinverse design is dynamic rather than persistent.

- [`BranchInverse_research/`](linear-algebra/BranchInverse_research/paper.tex):
  **BranchInverse**, a real-time persistent inverse.
  - An incremental checkpoint scheduler on the version tree pays for updates,
    and a bordered LDU representation survives checkpoint changes.
  - Under the balanced rectangular exponent: O(n^((1+√3)/2)+ε) worst-case
    updates, O(n^((1+√3)/2)) entry queries, O(1) determinant queries, and
    O(n² + m·n^((7−√3)/4)) space.
  - With only the catalogued square and half-thin bounds: O(n^(7/5)+ε)
    updates.
- [`branchwood_persistent_matrix_inverse/`](linear-algebra/branchwood_persistent_matrix_inverse/paper.tex):
  **BranchWood**, a two-scale inverse index.
  - Replay is charged by marking an ancestor halfway along an overlong path,
    and low-rank differences are stored between microcheckpoints.
  - Under the full rectangular bounds: O(n^1.31+ε) amortized updates,
    O(n^(12991/9920)) worst-case entry queries, and O(n² + U·n^(37/31))
    space. With only the square and dual bounds, the exponent is 43/32.
- [`midpoint_inverse_forests/`](linear-algebra/midpoint_inverse_forests/paper.tex):
  **midpoint inverse forests**, a four-scale hierarchy.
  - Uses midpoint marking plus a Schur-complement suffix identity, which
    rebases an old version without replaying its history.
  - Under the rectangular bounds: O(n^(21/16)+ε) amortized updates,
    O(n^(21/16)) worst-case entry queries, and O(n² + T·n^(6/5)) space.
  - Also gives an unconditional subquadratic bound via Strassen
    multiplication, and exponent 7/5 from ω = 9/4 alone.
- [`SpectralJet/`](linear-algebra/SpectralJet/paper.tex): **SpectralJet**,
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
- [`dynamic_pseudoinverse_results_2026-12-02/`](linear-algebra/dynamic_pseudoinverse_results_2026-12-02/paper.tex):
  **dynamic pseudoinverses through rank changes**, for positive semidefinite
  matrices under constant-support rank-one updates.
  - Maintains the Moore–Penrose inverse, nullspace projector, rank,
    pseudodeterminant and the trace of the pseudoinverse.
  - When the nullity is O(n^0.503236), updates and entry queries cost
    O(n^1.309914+ε) in the worst case, under the rectangular bounds.
- [`branchrank_research/`](linear-algebra/branchrank_research/paper.tex):
  **BranchRank**, rank-sensitive persistent linear algebra for matrices of
  any shape whose rank is promised at most R. Singular matrices are allowed.
  - Uses shared sparse random projections and a nonsingular completion. A
    buffered switch rule never passes a singular matrix to the inverse
    backend.
  - Under the rectangular bounds: Õ(R^(1.30992+ε)) worst-case updates and
    constant-time rank queries.
  - Exact rank distance and row/column-space join dimensions between any two
    versions cost O(R^(9/4+ε)).
- [`ranklens_research/`](linear-algebra/ranklens_research/paper.tex):
  **RankLens**, sparse sensitivity on top of a BranchRank-style index.
  - Two randomized nullspace readout panels reduce the rank of a rank-s
    perturbation to the rank of a 2s×2s matrix, without modifying the index.
  - The same panels give rank distance and space-join dimensions between
    nearby versions. They also decide whether a sparse linear functional is
    forced by a sparse linear system.
  - Under the rectangular bounds: Õ(R^(1.30992+ε)) worst-case updates, O(1)
    rank queries, and Õ((s+1)²·R^(1.30992+ε)) for s hypothetical changes or
    a version pair at edit distance s. This is a power of R below
    BranchRank's pair routine when s is small.
- [`panelpatch_research_2026-12-03/`](linear-algebra/panelpatch_research_2026-12-03/paper.tex):
  **PanelPatch**, small experiments on large persistent matrices: a
  selected k×k inverse submatrix of a BranchWood version, from three
  rectangular products and a solve.
  - Costs O(n^(12991/9920)+ε) for k = O(n^(4025/12991)), the same leading
    exponent as a single entry query, with no extra storage per version.
  - A panel supports determinant, rank, inverse, derivative and
    leave-one-out tests for a hypothetical sparse patch. A two-block lift
    turns a k-coordinate region into its own persistent sandbox.
  - Also removes a quadratic readout overhead in RankLens.
- [`RangeInverse_2026-12-03/`](linear-algebra/RangeInverse_2026-12-03/paper.tex):
  **RangeInverse**, persistent linear algebra with rectangle updates (add a
  scalar to a Cartesian rectangle of entries) and block responses (sum of a
  rectangle of the inverse).
  - Reduction: any persistent point-update inverse index handles a
    rectangle update with at most eight point updates and four entry
    queries, via the congruence B = DAD^T.
  - On BranchWood: O(n^1.31+ε) amortized rectangle updates and
    O(n^(12991/9920)) block responses.
- [`forkflow_research/`](linear-algebra/forkflow_research/paper.tex):
  **ForkFlow**, real-time persistent transfer networks: exact weighted path
  sums in a topologically ordered DAG under edge-weight assignments, with
  what-if queries under temporary edits.
  - The interaction matrix of the inverse-update formula is strictly upper
    triangular, so edits need no factorization.
  - Under the rectangular law: O(n^(4/3)+ε) worst-case updates and
    O(n^(3/2)) path-sum queries, even with O(n^(3/4)) temporary edits.
    This beats BranchInverse at that query budget.

## Inner-product indexes

All seven maintain a branching history of fixed-dimensional integer vectors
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
- [`OrbitRope_research/`](inner-product-indexes/OrbitRope_research/paper.tex):
  **OrbitRope**, offset-aware correlation, extending Persistent Mosaic Gram
  to independently positioned substrings.
  - Supports arbitrary-offset splicing, cyclic dictionary paints, reversals
    and affine range actions in O(log D), with reverse alignments allowed.
  - A compressed atlas is indexed by the relative dihedral transformation of
    the two fragments.
  - With AF-F14 and AF-F16, for N ≥ D^18: O(N²·D^1.5) preprocessing for
    O(D^0.434) substring-product queries.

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

## Polynomial products

- [`BranchConv_research/`](polynomial-products/BranchConv_research/paper.tex):
  **BranchConv**, persistent polynomial-product indexes for two coefficient
  arrays.
  - Queries return a product coefficient or a polynomially weighted interval
    sum.
  - With the formal convolution bound (OpenAI 379.4):
    O(√n·(1+log n)^(1/4+ε)) worst-case updates and queries.
- [`ForkConvolve/`](polynomial-products/ForkConvolve/paper.tex):
  **ForkConvolve**, the noncommutative analogue: coefficients of ordered
  products of two historical group-algebra elements.
  - Given static convolution cost T(N): O(b) worst-case queries and
    O(log(U+2) + T(N)/b + U·T(N)/b²) amortized updates.
  - With ω = 9/4 on extraspecial 2-groups: cross-version exponent 17/24,
    and same-version exponent 9/16.
- [`dynamic-symmetric-functions/`](polynomial-products/dynamic-symmetric-functions/paper.tex):
  **dynamic elementary symmetric functions**: maintain a product of monic
  linear factors when one root is reassigned, and return a coefficient of an
  order chosen at query time.
  - Any order over a field: Õ(n^(2/3)) worst-case updates and queries.
  - Over a polynomial-size prime field, in bit operations: O(n^(1/2+ε)),
    deterministically.
  - One fixed linear readout: Õ(√n) updates and O(1) queries.
  - These improve the worst-case update of the eager O(n) Frandsen–Hansen–
    Miltersen comparator. A reusable oracle gives remainders modulo a monic
    polynomial supplied at query time.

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

## Range-query indexes

All eight answer aggregate queries between ranges of a fixed-length array
under point assignments, on persistent version histories. The two ForkJoin
documents are different designs with the same name. BranchOrder and
BranchOrderJoin solve the same range-order problem with the same full-batch
exponent, by different rebuilding identities.

- [`ForkJoin_research/`](range-query-indexes/ForkJoin_research/paper.tex):
  **ForkJoin, a fully persistent range-join index**: weighted equality and
  dominance joins between two ranges of any two versions.
  - Signed Euler-event tapes compile each operand, and a block Gram matrix
    on two independent block axes answers joins.
  - Unconditionally: Õ(N^β) amortized edits, Õ(N^(1−β)) worst-case queries
    and Õ(N + N^(2β)) space.
  - Under the rectangular exponent, bulk import of a branching history takes
    O(N^((13−√7)/8)+ε).
- [`forkjoin_research_2026-12-03/`](range-query-indexes/forkjoin_research_2026-12-03/paper.tex):
  **ForkJoin: compressed range joins and persistent pair selection**:
  equality-pair counts between intervals of two weighted sequences.
  - The dense block-pair table of Duraj–Kleiner–Polak–Vassilevska Williams
    is replaced by a sparse range index for rare keys and a compressed
    thin-product oracle (AF-F14) for frequent ones.
  - For b = n^a, 0 < a < 437/18437: Õ(n²/b^(937/437)) preprocessing and
    Õ(b) worst-case counts.
  - Extends to strict comparisons and range inversion counts. Versions take
    O(log² n) point replacements.
- [`versioned_range_join_index_2026-12-03/`](range-query-indexes/versioned_range_join_index_2026-12-03/paper.tex):
  **Versioned Range Join Index**: equijoin cardinalities, rank comparisons,
  weighted absolute differences and histogram similarities between
  intervals of two versions.
  - Output-sensitive: a batch of q joins costs
    O((n+L+q)^(18/13+ε)·polylog H), where L sums the Hamming distances
    between consecutive selected snapshots. The exponent uses ω = 9/4.
  - Polylogarithmic updates. A frozen-anchor variant supports adaptive
    online queries.
- [`BranchOrderJoin_research_2026-12-03/`](range-query-indexes/BranchOrderJoin_research_2026-12-03/paper.tex):
  **BranchOrderJoin**: persistent range comparisons with fast transactional
  updates.
  - Supports subarray inversion counts and the three comparison outcomes
    between two ranges.
  - Õ(√n) single assignments and range queries.
  - A batch of n assignments costs O(n^((13−√7)/8)+ε) under the
    rectangular exponent, versus Õ(n^(3/2)) by path copying. Strassen alone
    still gives an unconditional saving.
- [`branchmode_research/`](range-query-indexes/branchmode_research/paper.tex):
  **BranchMode**, real-time persistent exact range mode.
  - Under the rectangular bounds, both operations take worst-case
    O(n^(τ+ε)), where τ = (62 − √977)/47 ≈ 0.6541. This is below the
    published 0.655994 for ephemeral dynamic range mode.
- [`branch_jaccard/`](range-query-indexes/branch_jaccard/paper/branch_jaccard_paper.tex):
  **BranchJaccard**: cross-version range set intersection, union,
  symmetric difference, inclusion and Jaccard similarity between the sets
  of values in two ranges of two versions.
  - These are not bilinear, so they don't follow from the join indexes.
  - A 4D first-occurrence hyperrectangle difference array computes all
    block-span intersection counts between checkpoints, and a dirty-colour
    correction handles the boundary blocks.
  - O(n^(3/4)) amortized updates and O(n^(3/4)·log n) worst-case queries.
  - Purely combinatorial and unconditional: no fast matrix multiplication
    and no imported theorem.
- [`forkdistinct_research_2026-12-03/`](range-query-indexes/forkdistinct_research_2026-12-03/paper.tex):
  **ForkDistinct**, frequency-threshold range intersections: the number of
  distinct keys shared by two ranges of two versions, each with its own
  minimum frequency. Also supports key-interval restriction, rank selection
  and clipped multiset intersection.
  - A local predecessor-layer difference turns the nonlinear threshold
    predicate into a signed vector sum.
  - Unconditionally: Õ(√N) amortized assignments, Õ(√N) worst-case
    queries and Õ(N) space, for a fixed frequency cap.
  - A real-time variant reaches O(N^(η+ε)) worst case for edits and queries,
    with η = (5+2√11)/19 ≈ 0.6123, under the rectangular exponents.
    Exponent 13/21 follows from the square exponent alone, and 2/3 from an
    elementary variant.
- [`branchorder_research_2026-12-03/`](range-query-indexes/branchorder_research_2026-12-03/paper.tex):
  **BranchOrder**, persistent range-order statistics with atomic bulk
  patches.
  - Supports range inversion counts, plus strict dominance and equality sums
    between two ranges of any versions.
  - A signed histogram polarization identity rebuilds the block-pair table
    with two rectangular products. Under OpenAI family 379, a patch of
    k ≤ n^κ positions (5/8 ≤ κ ≤ 1) costs O(n^(θ(κ)+ε)), which is
    n^((13−√7)/8) at k = Θ(n).
  - Õ(√n) queries and point updates, and cross-version dominance in
    Õ(√n + min(d_I, d_J)) regardless of history depth.

## Catenable sequences

Persistent sequences whose distinguishing operations are concatenation
and splitting: finger trees, catenable deques and ropes. ActedFusionSpineDeque
is a synthesis of the first five, and LogLogFusionDeque parameterizes it.
SpliceTrace keeps a fixed set of records and compares the orders of two
versions. All fifteen are unconditional and include tested reference
implementations, and most build on structures of the Durable7 suite.

A comparative review of the first fourteen, delivered on 4 December 2026,
is in
[`reports/catenable_sequences_review/`](catenable-sequences/reports/catenable_sequences_review/review.pdf).
It reruns their supplied tests, adds cost probes, and names the claims
that its probes or arguments do not support.

- [`acted_persistent_finger_tree/`](catenable-sequences/acted_persistent_finger_tree/paper/apft_paper.tex):
  the **Acted Persistent Finger Tree** (APFT), a persistent sequence.
  - It combines the O(1) amortized endpoint operations and O(log min)
    concatenation of 2–3 finger trees with lazy monoid-action range updates,
    including non-invertible ones, and range reversal.
- [`spine_finger_tree/`](catenable-sequences/spine_finger_tree/spine_finger_tree.tex):
  **SpineFingerTree**, a persistent measured catenable deque. It stores
  the finger-tree spines inside measured finger trees.
  - Catenation drops from O(log min(n₁,n₂)) to O(log log min(n₁,n₂))
    amortized, and O(1) worst case when heights match. Iterating the
    construction k times gives O(log^(k)).
  - Keeps O(1) amortized push and pop, O(1) worst-case measure and
    reverse, and O(log min(i, n−i)) finger search.
  - Zero-dependency Haskell and Rust implementations, delivered separately,
    are in [`implementations/`](catenable-sequences/spine_finger_tree/implementations/README.md).
- [`fusion_spine_deque/`](catenable-sequences/fusion_spine_deque/fusion_spine_deque.tex):
  **FusionSpineDeque**, a persistent catenable deque whose indexed access
  matches the cell-probe lower bound.
  - Combines B-ary Fredman–Willard fusion nodes, B = Θ(log^(1/5) n), with
    SpineFingerTree's compound nodes.
  - O(log min(i, n−i)/log log n) worst-case indexing, O(1) amortized
    deque operations, and O(log^(1/5) n) amortized concatenation, on a
    word RAM.
- [`content_defined_fingerprint_rope/`](catenable-sequences/content_defined_fingerprint_rope/paper/cdfr_paper.tex):
  the **Content-Defined Fingerprint Rope** (CDFR), a persistent string.
  - Keeps O(log n) edits and indexing, and adds history-independent O(1)
    equality (error probability at most n·2^−92).
  - O(log n) substring-equality and palindrome checks, O(log n) expected
    LCP and lexicographic comparison, and O(d·log n) expected
    shift-invariant diffs across d edited regions.
- [`prism_sequences_research_artifact/`](catenable-sequences/prism_sequences_research_artifact/paper/prism_sequences.tex):
  **Prism Sequences**: persistent catenable sequences of labelled records
  with a bulk relabel-and-erase operation.
  - A table f : Σ → Σ ∪ {⊥} is applied to the whole sequence: labels
    change, records mapped to ⊥ disappear, and the surviving order is
    kept.
  - Stable projections are maintained for a family of r label sets
    closed under inverse images. Bulk relabeling costs O(qr), split and
    edits O(qr·log(n+2)), and indexing O(log(n+2)).
- [`ResidualRope_research_2026-12-03/`](catenable-sequences/ResidualRope_research_2026-12-03/paper/residual_rope.tex):
  **Residual Ropes**, constant-time stateful filtering in persistent
  editable sequences. It extends Prism Sequences from one relabeling to
  erasing sequential transformations.
  - Covers a finite family of q erasing transductions closed under
    composition, where consuming a symbol permutes their residuals.
  - A whole-string transformation is one pointer lookup. Indexing costs
    O(log(n+2)), and split, concatenation and edits O(q²·log(n+2)), all
    worst case under branching.
  - The key step is an inverse-residual split rule: splitting every cached
    image at its prefix-output length yields all suffix images, up to a
    permutation.
- [`acted_fusion_spine_deque/`](catenable-sequences/acted_fusion_spine_deque/acted_fusion_spine_deque.tex):
  **ActedFusionSpineDeque**, a synthesis of the five designs above in one
  word-RAM structure.
  - Fusion nodes plus APFT's dualized summaries and involutive actions give
    O(log n/log log n) worst-case indexing and range queries over
    arbitrary noncommutative, non-invertible monoids.
  - O(1) whole-sequence measure, reverse and action. With CDFR's
    fingerprints, O(1) equality and O(log n/log log n) substring
    equality.
  - O(1) amortized push and pop, and O(log^(1/5) n) amortized concat. Also
    speeds up Prism Sequences' endpoint updates.
  - Zero-dependency Haskell and Rust ports, delivered separately, are in
    [`implementations/`](catenable-sequences/acted_fusion_spine_deque/implementations/README.md).
- [`loglog_fusion_deque/`](catenable-sequences/loglog_fusion_deque/loglog_fusion_deque.tex):
  **LogLogFusionDeque**, a parametric family of acted fusion-spine deques
  with branching factor B between 4 and Θ(log^(1/5) n).
  - At B = Θ(log log n): O(1) amortized push and pop, O(log log n)
    amortized concat, and O(log n/log log log n) worst-case indexing,
    range queries and substring equality.
  - Split and range edits cost O(log n·log log n/log log log n). At B = 4
    every fusion router fits in one 64-bit word.
- [`SeamDeque_research_2026-12-03/`](catenable-sequences/SeamDeque_research_2026-12-03/paper.tex):
  **SeamDeque**, a persistent catenable deque whose pieces are signed
  intervals of branchable ancestry paths. A piece grows at its writable
  end even from historical versions.
  - An exact fragmentation theorem: versions built without catenation
    have at most two pieces, under any branching, slicing and reversal.
  - Catenation costs O(log min(b_A, b_B)) amortized for b pieces, so
    long deque-built versions catenate in O(1). Indexing and splitting
    cost O(log b + Q(M)) for ancestry-query cost Q(M).
- [`SpliceTrace_research/`](catenable-sequences/SpliceTrace_research/paper/splicetrace.tex):
  **SpliceTrace**, fully persistent permutations of n stable record IDs
  under block reversals and adjacent-block transpositions (cut and paste),
  with an exact comparison index between any two versions.
  - The path between two versions, of k recorded edits, is replayed on a
    virtual identity order of signed intervals, without visiting records.
    The relative permutation has at most min(n, 1+3k) runs, however
    fragmented the common history.
  - The index builds in O((k+1)·log(k+2)). Kendall distance, LCS length,
    footrule and Hamming count then take O(1); position translation,
    displacement quantiles and top-t overlap take O(log(r+2)) for r runs.
    Edits take O(log(n+2)); forks and whole-order reversal take O(1).
- [`direct_sparse_deque/`](catenable-sequences/direct_sparse_deque/direct_sparse_deque.tex):
  **DirectSparseDeque**, the opposite trade-off to FusionSpineDeque: it
  accepts sub-linear updates to step around the Ω(log n/log log n)
  cell-probe bound on queries.
  - Updates take O(n^(1/d)·log n) for any constant d ≥ 2.
  - O(1) worst-case indexing, noncommutative range products, palindrome
    and substring-equality tests, measure, reverse and whole-sequence
    actions.
  - Uses persistent acted leaf chunks, a direct-address block directory,
    and two-level disjoint sparse tables.
- [`CascadeSeq_research/`](catenable-sequences/CascadeSeq_research/cascadeseq.tex):
  **CascadeSeq**, catenable persistent sequences with constant-time
  cumulative transforms that have bounded normalized descriptions.
  - Whole-sequence transforms and reversal take O(1). Indexing, point
    assignment, split, concatenation and interval transforms take
    O(log n), however many transforms came before.
  - Two instances: prefix and suffix scans over a commutative idempotent
    monoid (running min and max, bitwise AND and OR), and exact
    lower-triangular polynomial transforms in the prefix-sum operator
    (prefix sums, higher integrals, resets).
- [`GaugeChain_research_2026-12-03/`](catenable-sequences/GaugeChain_research_2026-12-03/paper/gauge_chain.tex):
  **GaugeChain**, persistent sequences of matrix transitions with
  polynomial frame changes A_i ← H(i)^(−1)·A_i·H(i+1), applied without
  visiting the factors.
  - H is upper unitriangular with deg H_ab ≤ r(b−a), a budget closed under
    multiplication, inversion and translation, so any history of frame
    changes compresses into a fixed-size tag.
  - Whole-sequence actions take O(1). Interval actions, products, edits,
    split and concatenation (including self-concatenation) take
    O(log(n+2)). Factors may be singular.
- [`FrameDeque_research/`](catenable-sequences/FrameDeque_research/paper/pcd_paper.tex):
  **FrameDeque**, a confluently persistent catenable deque for numerical
  sequences.
  - Constant amortized push, pop and catenation, and constant worst-case
    reversal.
  - Positional transformations x_i ← A·x_i + p(i), with A possibly
    singular, and exact cached moments Σ i^j·x_i.
  - Built on Okasaki's implicit catenable deque with coordinate-aware
    views.
- [`Saturation_Cost_Tree/`](catenable-sequences/Saturation_Cost_Tree/paper.tex):
  the **Saturation Cost Tree**, a persistent event sequence for clipped
  processes x_i = clip(a_i·x_{i−1} + b_i, ℓ_i, u_i) with holding,
  shortage and overflow costs.
  - The accumulated cost for any initial state takes O(log(n+2)).
  - Point edits, split, concatenation and block reversal take
    O(log²(n+2)). Whole-history reversal and forks take O(1).
  - The key observation: a block's accumulated cost is affine wherever
    its terminal state still depends on its input.

## Persistent collections

These extend classical persistent structures from the Durable7 suite with
operations those structures lack. All nine are unconditional (they import
no theorem) and include tested reference implementations.

- [`persistent_klee_gap_interval_tree/`](persistent-collections/persistent_klee_gap_interval_tree/paper/pkgit_paper.tex):
  the **Persistent Klee–Gap Interval Tree** (PKGIT), a persistent interval
  set over arbitrary online coordinates.
  - O(log n) worst-case insertion, deletion, stabbing, windowed Klee
    measure, peak overlap, longest free gap and first-fit slot search.
  - O(1) global aggregates.
- [`elastic-interval-map/`](persistent-collections/elastic-interval-map/paper/elastic-interval-map.tex):
  the **elastic interval map**, a persistent interval set on a coordinate
  line that is itself edited, as in text editors, spreadsheets, genome
  browsers and timelines.
  - Opening or closing a gap costs O(log n) worst case, however many
    intervals straddle the edit (interval trees pay Ω(s) for s straddlers).
  - Interval insertion and removal cost O(log n) plus order-maintenance
    insertions. Stabbing and overlap queries report k answers in
    O(log n + k).
  - The key observation: a coordinate edit changes distances but no order
    among endpoints. Distances are stored as path-local gaps, and order as
    handles in an order-maintenance arena.
- [`monotone_psq/`](persistent-collections/monotone_psq/paper/monotone_psq_paper.tex):
  the **Persistent Monotone-Action Priority Search Queue** (MonotonePSQ),
  which unifies Durable7's keyed priority search queue with its
  monotone-action heap.
  - Supports order-preserving, possibly non-invertible priority actions,
    such as affine clamps.
  - O(1) worst-case findMin and global transforms, and O(log n) keyed
    operations, range minimum and key-range transforms.
  - Batch threshold eviction of r entries costs O(r·log(n/r + 1) + 1).
- [`AffineMerge_research_2026-12-03/`](persistent-collections/AffineMerge_research_2026-12-03/paper.tex):
  **AffineMerge**, a persistent array with exact three-way merges.
  - A region stores an affine function of an immutable reference array,
    plus a few exceptional reference values. One exception can describe
    many scattered coordinates.
  - Closed under affine range updates, point assignments, copying and
    three-way merges. A merge and its conflict count cost
    O((P+E)·log(n+1)).
  - O(log(r+1)) worst-case updates and O(1) whole-array affine actions.
    Some arrays need n/2 regions with ordinary interval-affine maps but
    one region here.
- [`clampindex_research_2026-12-03/`](persistent-collections/clampindex_research_2026-12-03/paper/clampindex.tex):
  **ClampIndex**, a fully persistent fixed-length numerical array with the
  whole-array action x ← clip(a·x+b, lo, hi), a ≥ 0, either bound optional.
  - A positional tree carries a counted AVL histogram at each node. A clip
    splits the ordered histogram at up to two boundaries and coalesces the
    discarded tails into endpoint multiplicities.
  - With L = log(n+2), worst case: whole-array actions O(L), point
    replacements O(L²), global quantiles O(L), range sums, sums of squares
    and threshold counts O(L²), range quantiles O(L³). Forks take O(1).
- [`BoundaryPatch_research_2026-12-03/`](persistent-collections/BoundaryPatch_research_2026-12-03/paper/paper.tex):
  **BoundaryPatch**, a persistent fixed-length array with range
  assignment, restoration to a fixed reference and aligned copying, which
  maintains exact mismatches against the reference.
  - O(log(n+2)) worst-case interval edits, independent of length and of
    the number of dirty runs created. Whole-array paint, restore or copy
    take O(1).
  - Exact mismatch count, mismatch rank and select, and all r dirty runs
    in Θ(r+1). Boundary trees of the reference's q runs total exactly
    2(q−1) boundaries.
- [`drifttree_research_2026-12-03/`](persistent-collections/drifttree_research_2026-12-03/paper/drifttree.tex):
  **DriftTree**, persistent numerical arrays stored as an initial value, an
  initial slope and an interned tree of second differences.
  - For two arrays differing in k curvature coordinates: an affine-drift
    certificate, exact Hamming, L1 and squared L2 distances, inner product
    and barycentric blends cost O(1 + k·log(1+n/k)).
  - Pointwise min and max and a conflict-detecting three-way merge
    produce editable versions in O(1 + (k+1)·log(1+n/(k+1))). Adding an
    affine function of the index takes O(1).
- [`prefixfold_research/`](persistent-collections/prefixfold_research/paper/prefixfold.tex):
  **PrefixFold**, fully persistent bitvector sets with exact bulk
  coarsening: keep the first d bits of every element, zero the rest, and
  deduplicate.
  - A counted coarsening costs O(log(D+2)), where D counts distinct
    critical bit positions, with no traversal of the keys. Insertions and
    deletions continue normally afterwards.
  - Uses capped references to immutable Patricia nodes plus one
    persistent histogram of branch positions. The histogram also picks the
    finest resolution fitting a cardinality budget.
- [`bitatlas_persistent_bitvector_sets_2026-12-03/`](persistent-collections/bitatlas_persistent_bitvector_sets_2026-12-03/paper/bitatlas.tex):
  **BitAtlas**, exact persistent sets of variable-length bitvectors,
  including the empty vector and vectors that are prefixes of others.
  - Combines a canonical dyadic DAG of packed words with a canonical
    treap of identifiers.
  - Editing one bit of an M-word member of an n-element set costs
    O(log(2+M) + log(2+n)) expected amortized. Set operations touch only
    identifiers, and vector and set equality take O(1).

## Persistent distributions

These keep persistent weights on a fixed ordered support (a fixed tree
for CanopyBridge), with O(log n) point assignments and interval
multiplications. They compare,
sample or couple versions in time proportional to the edits separating
them, not to the support size. All are unconditional, and RefreshTree
reuses RatioBridge's certificate code. LikelihoodDAG compiles a pair of
versions once for all likelihood thresholds. The two CDFBridge directories are
independent write-ups of one design, which overlaps PrefixTransport.

- [`scale_sample_tree/`](persistent-distributions/scale_sample_tree/paper/scale_sample_tree_paper.tex):
  **ScaleSampleTree**, persistent key-ordered weighted sampling.
  - O(1) total weight and global scaling, and O(log n) lookup, upsert,
    delete, range weight, single sampling and key-range scaling.
  - Exact batch sampling of m draws with r distinct keys costs
    O(r·log(n/r + 1) + 1) expected time, via binomial and Poisson splits.
- [`RatioBridge_2026-12-03/`](persistent-distributions/RatioBridge_2026-12-03/paper/ratio_bridge.tex):
  **RatioBridge**, edit-sensitive comparison and maximal coupling of two
  versions of a persistent discrete distribution.
  - Point assignments and interval multiplications take O(log(n+1)). A
    scalar handle certifies proportionality of rescaled subtrees.
  - Two versions k edits apart yield a sufficient quotient of at most
    2k+1 proportional runs in O(1 + k·log(1+n/k)).
  - The quotient gives exact total variation, overlap and separable
    divergences. A maximal coupled draw costs O(log(n+1)).
- [`likelihooddag_research_2026-12-03/`](persistent-distributions/likelihooddag_research_2026-12-03/paper/likelihooddag.tex):
  **LikelihoodDAG**, reusable likelihood-threshold queries between two
  persistent distributions P and Q on n = 2^H coordinates.
  - The pair compiles once into its S distinct normalized comparison
    states, in O(S·log(S+1)). Then H(t) = Σ max(P_i − t·Q_i, 0) costs
    O(log(T+1)) for T terminal states, and an exact sample from the
    residual costs O(log(T+1) + H), for any new threshold t.
  - S = O(1 + r·log(1+n/r)) for r proportional pieces, and repeated
    patterns can make it far smaller: alternating arrays have n runs but
    H+2 states. Point assignments and interval scalings take O(H+1).
- [`prefix_transport_research_2026-12-03/`](persistent-distributions/prefix_transport_research_2026-12-03/paper.tex):
  **PrefixTransport**, exact distribution distances between versions:
  Wasserstein-1, Kolmogorov–Smirnov, squared CDF L², energy and
  absolute-difference queries.
  - O(log(n+1)) persistent point and interval edits, and O(1) forks,
    totals and whole-vector scaling.
  - Two versions k edits apart are compared, with an optimal transport
    dual certificate, in O(1 + k·log(1+n/k)). No common ancestor or edit
    log is needed.
- [`RefreshTree_research_2026-12-03/`](persistent-distributions/RefreshTree_research_2026-12-03/paper/refreshtree.tex):
  **RefreshTree**, drift-sensitive maintenance of a pool of M independent
  samples from an evolving distribution.
  - A refresh couples each old sample maximally to its replacement and
    lists the changed IDs without testing all M. Tree work is
    O(F + r·log(M+1) + K·(log(n+1) + log(M+1))) for r certificate runs
    and K changed slots.
  - The output pool has law Q^⊗M, and K ~ Binomial(M, TV(P,Q)), the
    smallest possible expected number of changes.
- [`rank_transport_reservoirs/`](persistent-distributions/rank_transport_reservoirs/paper/paper.tex):
  **Rank-Transport Reservoirs**, persistent uniform samples of s distinct
  records under bulk population changes. This is the
  without-replacement counterpart of RefreshTree.
  - A bridge between two population trees pairs exclusive records by
    rank. A refresh costs O(F + K·(1 + log U)) for comparison frontier F
    and K replaced records, with F = O(1 + r·log(1+U/r)) for r changed
    runs.
  - Preserves uniform sampling without replacement, minimizes the
    expected number of replacements, and maximizes the chance that the
    sample stays unchanged.
- [`cdfbridge_research/`](persistent-distributions/cdfbridge_research/paper/cdfbridge.tex)
  and [`cdfbridge_research_2026-12-03/`](persistent-distributions/cdfbridge_research_2026-12-03/paper/cdfbridge.tex):
  **CDFBridge**, exact transport and stochastic orders between persistent
  distributions, building on RatioBridge's scalar handles.
  - O(log(n+1)) persistent point and interval edits, and O(1) forks.
  - Two versions k edits apart are compared in O(1 + k·log(1+n/k)).
    Returned: Wasserstein-1, Kolmogorov–Smirnov, total variation, CDF L²
    distance, first-order, increasing-convex and convex order, and an
    optimal Kantorovich potential with O(min(n, k+1)) pieces.
  - The 2026-12-03 version allows unequal support gaps. The other ships
    more code and experiments.
- [`cdfmerge_research_2026-12-03/`](persistent-distributions/cdfmerge_research_2026-12-03/paper/cdfmerge.tex):
  **CDFMerge**, persistent Wasserstein medians and other consensus
  distributions built without scanning the support.
  - For a fixed number of inputs, k edits from one retained ancestor: the
    weighted pointwise CDF quantile, or any ordered weighted average of the
    CDFs, costs O(1 + k·log(1+n/k)). At quantile 1/2 this is a Wasserstein
    median, and its minimum W1 objective comes at the same cost.
  - The output is an ordinary scalar-tagged weight tree, so later edits
    and queries stay logarithmic regardless of merge depth.
- [`CanopyBridge_research_2026-12-03/`](persistent-distributions/CanopyBridge_research_2026-12-03/paper/canopybridge.tex):
  **CanopyBridge**, exact transport between persistent distributions on a
  fixed weighted tree, the tree analogue of CDFBridge.
  - Vertex assignments and subtree multiplications (including by zero)
    take O(log²(n+1)) worst case. Forks and scalings take O(1).
  - Exact Wasserstein-1 between any two versions, independently
    normalized, costs O(min{n, 1 + k·log²(n+1)}) for k edits from a
    common ancestor, with no ancestor or edit log needed.
- [`QuotaBridge_research_2026-12-03/`](persistent-distributions/QuotaBridge_research_2026-12-03/paper/quota_bridge.tex):
  **QuotaBridge**, persistent exact fixed-size (conditional-Poisson)
  weighted samples with local resizing.
  - After O(nR) preprocessing, changing a retained sample's quota by d
    costs O(1 + d·log(1+n/d)), with exactly d membership changes. An
    adjacent resize costs O(log n).
  - Log-concavity makes split quotas interlace, so changes propagate only
    toward entering and leaving records. An O(k+1) bridge repairs a
    sample after one cohort is reweighted.

## Tree-structured counting

- [`psci_dynamic_sat_model_counting_2026-12-03/`](tree-structured-counting/psci_dynamic_sat_model_counting_2026-12-03/paper.tex):
  **persistent separator-contraction indexes** for clause insertions and
  deletions on a fixed tree of variable bags.
  - Assumes AF-E01.
  - Worst-case updates in 2^o(B)·log(m+1), and constant-time satisfiability
    queries at any retained version.
  - Further compilers maintain counts modulo a prime, or exact counts when
    the interfaces are small (the latter assuming OpenAI family 107).
- [`persistent_tree_overlays/`](tree-structured-counting/persistent_tree_overlays/paper.tex):
  **exact partition queries on a persistent tree with temporary edges**.
  - Versions of a weighted finite-state tree are edited persistently.
  - A query adds temporary pair interactions and unary observations, and
    returns the partition sum modulo a chosen integer or saturated at a
    threshold.
  - Uses the Boolean tensor-contraction theorem of OpenAI family 378.
- [`sparse_tree_inference/`](tree-structured-counting/sparse_tree_inference/paper.tex):
  **sparse changes in exact inference on trees**: factor edits and one- or
  two-site marginals on a fixed tree.
  - O(log(k+2)) time per operation at a fixed number of states, where k is
    the number of currently changed factors.
  - A two-state reduction to dynamic prefix products gives a matching lower
    bound.
  - Unconditional. The catalogued ω = 9/4 only improves the dependence on
    the number of states d.
- [`patchforest_2026-12-03/`](tree-structured-counting/patchforest_2026-12-03/paper.tex):
  **PatchForest**, the fully persistent version: any retained version with
  k current factor deviations is edited, or queried for a one- or two-site
  marginal, in deterministic worst-case O(log²(k+2)) time at a fixed
  number of states.
  - O(1) forks and partition-function reads, and O(log²(k+2)) cells per
    edit, independent of the other versions.

## Subgraph counting

Both maintain small-subgraph counts of a graph on a fixed vertex set under
edge edits applied to any retained version.

- [`branchclique_research_2026-12-03/`](subgraph-counting/branchclique_research_2026-12-03/paper.tex):
  **BranchClique**: four-clique counts and the induced four-vertex census.
  - Under the rectangular bound: O(n^(25/16)+ε) worst-case updates and
    potential-edge queries, O(1) clique count, and O(n³ + T·n^(23/16))
    space.
- [`ForkCycle_research/`](subgraph-counting/ForkCycle_research/paper.tex):
  **ForkCycle**: four-cycle counts and four-relation cyclic join sizes.
  - Also counts cycles shared by two independently edited versions, and
    hence the cycles created and destroyed between them.
  - With ω ≤ 9/4 and the Assadi–Shah algorithm: Õ(M^(11/17)+η) worst-case
    updates and constant-time counts. The exponent 11/17 ≈ 0.6471 is below
    the published ephemeral 0.6569.

## String indexes

These compare substrings, windows or editable point sequences chosen at query
time: exactly, up to an affine or projective change of frame, or up to a
renaming of symbols. ContextDelta compares the outputs of a stateful
annotator on two versions.

- [`affine_tracks/`](string-indexes/affine_tracks/affine_tracks.tex):
  **affine equivalence in editable point sequences**: do two samples have
  the same shape up to one invertible affine map?
  - Each point is encoded by its coefficients in the most recent
    independent frame of its past. Concatenation changes exactly as many
    code symbols as the dimension of the intersection of the two
    homogeneous spans.
  - Persistent O(log) edits and O(1) whole-version shape comparison in fixed
    dimension. The edit bound matches a cell-probe lower bound.
  - A static index answers affine longest-common-extension queries in O(1)
    with linear space. Bounded-outlier registration is also supported.
  - The core is unconditional. One consequence uses the catalogued
    almost-linear edit-distance approximation (OpenAI 121.1).
- [`mobius_rope_research_2026-12-03/`](string-indexes/mobius_rope_research_2026-12-03/paper/mobius_rope.tex):
  **MobiusRope**, the projective analogue: exact comparison of persistent
  sequences under an unknown map x ↦ (ax+b)/(cx+d) on the projective line.
  - Each point is encoded by the three most recent distinct values, so a
    concatenation changes at most three tokens of the right operand.
  - On an exact dynamic-string backend: logarithmic edits, splices and
    slice comparisons, and O(1) whole-version equivalence and
    transformation recovery.
  - A frozen linear-space index answers a projective LCE with at most
    three ordinary LCE queries.
- [`persistent_renaming_index/`](string-indexes/persistent_renaming_index/paper.tex):
  a **persistent index for substring equality under renaming**: compare
  windows of edited token sequences up to a consistent bijective renaming
  of parameter symbols, with literal tokens fixed.
  - O(n·log n) initialization, then O(log² n) worst-case substitutions
    and window comparisons, independent of the number of parameter
    symbols. Whole versions compare in O(1).
  - Uses predecessor encoding plus a persistent weighted range index.
    Equality is a one-sided Monte Carlo test, and every reported mismatch
    has a constant-size exact witness.
- [`contextdelta_research_2026-12-03/`](string-indexes/contextdelta_research_2026-12-03/paper/contextdelta.tex):
  **ContextDelta**, exact change queries for stateful annotations of
  persistent sequences, produced by a letter-to-letter transducer with s
  states.
  - Each source-tree node stores its transition function and, for every
    pair of incoming states, the number of differing outputs. An unchanged
    block is consumed in O(1) even when its contexts disagree.
  - For versions at Hamming distance k: the exact annotation Hamming
    distance costs O(1 + k·log(1+n/k)). Mismatch rank and select cost
    O(log(n+1)), and changed intervals are reported output-sensitively.

- [`substring_hamming_oracles/`](string-indexes/substring_hamming_oracles/paper.tex):
  **exact Hamming distance oracles for arbitrary substrings** of two fixed
  strings.
  - Under the rectangular integer-product bound: O(n^(2/7)) worst-case
    queries and O(n^(12/7)) retained words, at an Õ(n^(7/4)) build budget.
  - A second index uses a compressed selected-entry product (AF-F14,
    AF-F16). OrbitRope compares its preprocessing with this oracle.
- [`window_substring_index/`](string-indexes/window_substring_index/window_substring_index.tex):
  **counting shared substrings in two text windows**: the number of distinct
  length-ℓ words common to two intervals, and their matching occurrence
  pairs.
  - Also returns a longest common substring, quantiles of window-clipped
    common extensions, and a lexicographically selected common word.
  - With AF-F14: Õ(n²/t^(937/437)) preprocessing and Õ(t) queries for
    t = n^τ, 0 < τ ≤ 437/18437. Majdoddin's refinement (AF-F12) gives the
    denominator exponent 898/403.

## Path indexes

These preprocess fixed weighted graphs, DAGs or trees so that exact path
quantities can be queried below the cost of recomputing them. BranchPath
also accepts edge insertions and weight decreases on any version.

- [`geodesic_group_index/`](path-indexes/geodesic_group_index/geodesic_group_index.tex):
  **subcubic queries for exact group betweenness**: the fraction of
  shortest-path traffic, under arbitrary demands, that visits a query set
  of k vertices. All k leave-one-out scores come at the same cost.
  - A finite inverse in the distance algebra sums ordered chains of marks
    without counting a path twice.
  - For positive polynomial integer lengths: O(k^2.9981532·polylog n)
    deterministic queries with the catalogued weighted-equality algorithm
    (AF-F16). Õ(k^2.999773929) holds for positive real lengths. The
    classical bound is O(k³).
- [`tree_distance_oracles/`](path-indexes/tree_distance_oracles/tree_distance_oracles.tex):
  **exact distance queries in products of weighted trees**: each record
  names one vertex in each of d trees, and a query returns the summed tree
  distance between two stored records.
  - A tree-distance matrix factors as rank O(B) plus a correction with
    O(N²/B) entries. The factorization is unconditional.
  - With AF-F14, for 2 ≤ d ≤ N^(1/40): O(N²/d^0.06) words and O(d^0.424)
    worst-case queries. The same index answers exact tree-transport queries
    between stored histograms.
- [`BranchPath_research_2026-12-03/`](path-indexes/BranchPath_research_2026-12-03/paper.tex):
  **BranchPath**, a real-time persistent exact distance oracle under
  directed edge insertions and weight decreases, with negative weights
  allowed.
  - Each insertion is one immutable tropical outer product. Dense distance
    checkpoints are tiled and filled in lazily by later edits.
  - With s^(3−δ) min-plus multiplication: Õ(n^(2−2δ/3) + n^(5/3))
    worst-case edits and O(n^(2/3)) queries. Liu's catalogued min-plus
    bound (C11) gives Õ(n^1.994418) edits; AF-F11 gives a smaller
    integer saving.
- [`marked_path_histograms/`](path-indexes/marked_path_histograms/marked_path_histograms.tex):
  **marked-path histograms**: for two endpoints and k marked vertices in a
  weighted DAG, the exact histogram of routes by the number of marks they
  cross, plus all k single-mark sensitivities.
  - With h bins, h = Θ(k^ρ): at most the cost of a k×k by k×k^ρ
    product, with a matching reverse reduction.
  - Under the rectangular law the first Θ(√k) bins have exponent 2. The
    full profile uses ω = 9/4 (OpenAI family 107).

## Transport networks

Both price a small change to a min-cost transport problem on a sparse
network exactly, without re-solving it.

- [`cactus_transport_sensitivity/`](transport-networks/cactus_transport_sensitivity/paper.tex):
  **exact transport after sparse changes on cactus networks**.
  - O(n·log n) preprocessing, then any balanced k-vertex supply change costs
    O(k·log³ n) worst case. An edge of one optimal flow takes O(log² n).
  - Cycle costs compile to convex piecewise-linear functions, and a weighted
    median handles cycles with several changed branches.
  - Periodic rebuilding gives O(√n·log² n) worst-case updates.
  - The main index is unconditional. A corollary for dense named
    scenarios across disjoint regions uses AF-F14.
- [`shortcut_transport/`](transport-networks/shortcut_transport/paper/shortcut_transport.tex):
  **pricing new links in a transport tree**.
  - O(n·log n) preprocessing. A proposed link is tested for strict savings
    in O(1), and its exact new cost, optimal link flow and tree exchange
    take O(log n).
  - Two links take O(log² n) even with overlapping cycles. Larger proposals
    reduce to a graph linear in the number of changed sites.

## Convex regression

These maintain exact solutions of one-dimensional convex estimation problems
under persistent edits. Each stores a polyline as relative edge vectors, so
that edits which shift whole suffixes cost polylogarithmic time. All three
are unconditional.

- [`fenchel-tree/`](convex-regression/fenchel-tree/paper/fenchel-tree.tex):
  the **Fenchel tree**, persistent piecewise linear-quadratic convex
  functions of one variable, as used in isotonic regression, the slope
  trick and series-parallel flows.
  - Stores the subdifferential graph as a persistent polyline with
    linear-map-equivariant subtree summaries.
  - O(1) conjugation, quadratic addition, Moreau envelope and scaling.
    O(log n) evaluation, kink edits and domain cuts.
  - Sum and infimal convolution cost O(m·log(n/m + 1) + log n).
- [`minorant_tree/`](convex-regression/minorant_tree/minorant_tree.tex):
  **MinorantTree**, fully persistent dynamic isotonic regression (weighted
  L2, and every separable Bregman divergence).
  - Persistent AVL hull chains with translation-invariant edge vectors and
    lazy positive-affine actions.
  - O(n) build. O(log² n) worst-case insertion, deletion, point update,
    split, concatenation, subrange regression and range affine
    transforms.
- [`taut_tree/`](convex-regression/taut_tree/taut_tree.tex):
  **TautTree**, fully persistent dynamic 1D total-variation denoising and
  weighted fused lasso.
  - Persistent visibility hourglasses over relative polyline edge
    vectors. An Abel-summation identity gives the optimal objective in
    O(1).
  - O(log² n) worst-case edits, penalty updates and subrange solves.
    O(log n) point queries, and all m segments in O(m).

## Sparse-deviation indexes

All preprocess an immutable baseline once, then pay only for the k
records that currently differ from it. They pin the changed endpoints, keep
their LCA closure, and run a dynamic-tree backend on the compressed forest.
PatchOrbit and DeviationForest have fully persistent O(log²(k+2))
variants. AnchorForest is persistent by design. SeparatorPatch applies the
same pinning to the bags of a tree decomposition, and SchurPatch to the
off-diagonal tree of an SPD matrix. All five are unconditional;
SeparatorPatch cites the classical worst-case top-tree theorem.

- [`patchorbit_research_2026-12-03/`](sparse-deviation-indexes/patchorbit_research_2026-12-03/paper.tex):
  **PatchOrbit**, exact function iteration after sparse online rewiring of a
  preprocessed function f₀ : [n] → [n].
  - Costs depend on k, the number of changed successors. After
    O(n·log n) preprocessing, f^t(v), first hitting time, and orbit
    transient, period and entry vertex take O(log(k+2)) worst case.
  - A branching-persistent variant costs O(log²(k+2)) per edit, with O(1)
    forks. Unconditional.
- [`DeviationForest_2026-12-03/`](sparse-deviation-indexes/DeviationForest_2026-12-03/paper.tex):
  **DeviationForest**, dynamic forests parameterized by current changes: a
  large tree that is cut, relinked and reweighted while staying close to
  a baseline.
  - After O(n·log n) preprocessing, O(k+1) mutable words. An edge edit,
    restoration, connectivity query or ordered path-monoid query costs
    O(log(k+2)) worst case.
  - Restorations immediately lower k, and old edits do not accumulate.
    A static noncommutative path oracle needs no inverses.
- [`anchorforest_research_2026-12-03/`](sparse-deviation-indexes/anchorforest_research_2026-12-03/paper/anchorforest.tex):
  **AnchorForest**, fully persistent forests measured by their current
  changes.
  - After O(n·log(n+1)) preprocessing, a version with k deleted, inserted
    or relabeled edges supports edge edits, connectivity and ordered
    path-product queries in O(log²(k+2)) worst case.
  - O(1) forks and component counts. Restorations remove deviations, and
    neither version age nor other branches enter the bound.
- [`SeparatorPatch_research/`](sparse-deviation-indexes/SeparatorPatch_research/paper/paper.tex):
  **SeparatorPatch**, exact shortest paths in sparse persistent scenarios
  of a fixed directed graph with a tree decomposition of N bags of size at
  most b, where k counts the arc weights that currently differ from the
  baseline.
  - Clean regions are replaced by complete distances among their separator
    ports, so paths may cross a separator repeatedly. A dynamic
    contraction tree handles the O(k+1) pinned bags.
  - After O(b³·N·log(N+2)) preprocessing: arc edits and exact distances
    between arbitrary terminals cost O(b³·log(k+2)) mutably or on a path
    decomposition, and O(b³·log(k+2) + log²(k+2)) fully persistently.
    Forks take O(1).
- [`schurpatch_2026-12-03/`](sparse-deviation-indexes/schurpatch_2026-12-03/paper/schurpatch.tex):
  **SchurPatch**, exact persistent covariance and effective-resistance
  queries for an SPD matrix whose baseline off-diagonal pattern is a tree,
  where k counts the entries that currently differ from the baseline.
  - Elimination leaves a core of at most 4k+1 vertices. Editing an entry,
    or a block on two vertices, costs O((k+1)²); any inverse entry or
    contrast costs O(log(k+2)), and the determinant O(1).
  - For a graph with q conductance changes from a positive weighted tree:
    exact effective resistances, voltages and edge currents in
    O(log(q+2)), and the weighted spanning-tree count in O(1).

## Top-k indexes

Three designs for one problem: keep a persistent top-k set over a
key-ordered universe while increasing affine actions change the priorities
of whole key intervals. The cost depends on the members that actually enter
or leave. With fixed exponential clocks, all three give coordinated
weighted samples without replacement, and for a common-factor cohort
reweight the coupling minimizes the expected number of replacements. All are
unconditional.

- [`cohortcut_research_2026-12-03/`](top-k-indexes/cohortcut_research_2026-12-03/paper/cohortcut.tex):
  **CohortCut**, persistent top-k maintenance after bulk reweighting.
  - A batch of q increasing affine score actions on key intervals returns
    the new version and exactly the entering and leaving IDs, in
    O(1 + q·log(n+1) + K·log(1+n/K)) for K membership changes.
  - With scores E_i/w_i and retained exponential E_i, this gives
    coordinated weighted samples without replacement. For common-factor
    cohort reweights, the coupling minimizes the expected number of
    replacements.
- [`TurnoverTree_2026-12-03/`](top-k-indexes/TurnoverTree_2026-12-03/paper/paper.tex):
  **TurnoverTree**, a persistent lazy tournament with a selected and
  unselected partition.
  - A deterministic batch repair costs
    O(log(n+1) + (c+1)·log(1+n/(c+1))) per interval update, for c
    entering records, via linear-time heap selection and doubling.
  - O(1) forks and whole-universe affine actions.
- [`turnover_research_2026-12-03/`](top-k-indexes/turnover_research_2026-12-03/paper/turnover.tex):
  **Turnover**, a transaction-based version using two persistent AVL
  trees with lazy positive-affine actions.
  - A transaction of b actions that replaces d members costs
    O(1 + (b+d)·log(n+2)) worst case. Temporary churn inside a
    transaction costs nothing.

## Expiring aggregators

Both report the commutative-monoid sum of the values still alive, where
each value's expiry instant is fixed on insertion. Escapement extends
the Hourglass and reuses its code. Both are unconditional.

- [`hourglass-aggregator/`](expiring-aggregators/hourglass-aggregator/paper/hourglass.tex):
  **Hourglass aggregation**: the commutative-monoid sum of values that
  expire at instants fixed on insertion.
  - Without known lifetimes, Ω(log n) monoid operations are unavoidable.
    With them, the Hourglass uses an amortized 2h+3 operations per value,
    where h = O(log K) is bounded by the clock width.
  - First-in-first-out expiry (sliding windows: Two-Stacks, DABA) is the
    O(1) special case. Unconditional.
- [`escapement-aggregator/`](expiring-aggregators/escapement-aggregator/paper/escapement.tex):
  **Escapement aggregation**, the same problem on a clock that ticks, in
  inverse-Ackermann monoid operations.
  - The order-k Escapement uses at most 2k+1 operations per insertion and
    τ_k(W)+2 amortized per tick. With k ≈ α(W) both are O(α(W)), which
    matches the Ω(α) lower bound.
  - It is the transpose of the Yao and Alon–Schieber range-product
    schemes, run in time order. Dropping commutativity forces
    Ω(n·log n) even off-line.

## Designs without a family

- [`dynamic_hamming_shells/`](dynamic_hamming_shells/hamming_shells.tex):
  **dynamic Hamming shells**: weights on the d-dimensional Boolean cube,
  N = 2^d. An update adds weight by Hamming distance from a center, and a
  query returns the total weight at every distance from another center.
  - Õ(N^α) worst-case updates and queries with Õ(N) space, where
    α = log₂(1+√29)/6 ≈ 0.4458, below the Õ(√N) of a balanced split.
  - Unconditional. A companion result repairs missing rows and columns of a
    group-invariant linear transform.
