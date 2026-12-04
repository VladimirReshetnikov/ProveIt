# PatchOrbit: sources and scope of the contribution

Access date: **3 December 2026**, using the client's America/Los_Angeles
date. Repository commit identifiers below pin the inspected content.
`sources.json` gives machine-readable roles, exact paths, URLs, available
Git blob identifiers, and the limits of the review.

The paper makes a scoped construction claim: maintain an exact weighted
functional graph on the currently necessary endpoints of a sparse change
set, with constant structural recourse when marks appear or disappear.
It does not claim worldwide priority or global optimality. No conjectural
fast matrix-multiplication input is needed for the result.

## 1. Primary literature and the role of each source

| ID | Source and status | Role in PatchOrbit |
| --- | --- | --- |
| `direct_dps` | Erik D. Demaine, Nathan Pinsker and Jon Schneider, **Fast Dynamic Pointer Following via Link-Cut Trees** (2014), [arXiv:1405.3739](https://arxiv.org/abs/1405.3739). Primary research preprint. | Direct logarithmic ambient-size comparator and the rooted-tree/omitted-cycle-edge reduction. Its general lower bound is not presented as a matching lower bound for every sparse-support word model. |
| `top2005` | Stephen Alstrup, Jacob Holm, Kristian de Lichtenberg and Mikkel Thorup, **Maintaining Information in Fully Dynamic Trees with Top Trees**, ACM TALG 1(2):243-264 (2005). [DOI](https://doi.org/10.1145/1103963.1103966), [primary text](https://www.cs.uoi.gr/~loukas/courses/grad/Data_Structures_and_Algorithms/papers/p243-alstrup.pdf). Published theorem. | Theorem 2.1 gives the dynamic-forest interface and linear storage; Lemma 2.5 gives weighted path length; Section 3.3 covers ancestor operations. The worst-case realization in Section 6 supports the separate worst-case and persistent constructions. |
| `bfc2004` | Michael A. Bender and Martin Farach-Colton, **The Level Ancestor Problem simplified**, TCS 321(1):5-12 (2004). [DOI](https://doi.org/10.1016/j.tcs.2003.05.002), [primary text](https://www3.cs.stonybrook.edu/~bender/newpub/2004-level.pdf). Published theorem. | Section 3.4, Theorem 8: one power-of-two jump and one extended-ladder lookup give constant-time level ancestors after O(n log n) preprocessing. This is the supplied static implementation; the paper's linear-preprocessing refinement is not implemented here. |
| `abt2020` | Daniel Anderson, Guy E. Blelloch and Kanat Tangwongsan, **Work-Efficient Batch-Incremental Minimum Spanning Trees with Applications to the Sliding-Window Model**, SPAA 2020. [DOI](https://doi.org/10.1145/3350755.3400241), [primary text](https://www.cs.cmu.edu/~guyb/papers/3350755.3400241.pdf). Published theorem and prior art. | Section 3, particularly Lemma 3.3 and Theorem 3.5, establishes small compressed path trees and their batch construction. The general compression principle is established work; the batch builder is not being relabeled as an online routine. |
| `dsst1989` | James R. Driscoll, Neil Sarnak, Daniel D. Sleator and Robert E. Tarjan, **Making Data Structures Persistent**, JCSS 38(1):86-124 (1989). [DOI](https://doi.org/10.1016/0022-0000(89)90034-2), [author-hosted text](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf). Published theorem and background. | Classical persistence terminology and transformations. PatchOrbit proves the elementary logical-memory-map simulation it uses; it does not assume constant-overhead persistence for arbitrary cyclic pointer structures. |
| `st1983` | Daniel D. Sleator and Robert Endre Tarjan, **A Data Structure for Dynamic Trees**, JCSS 26(3):362-391 (1983). [DOI](https://doi.org/10.1016/0022-0000(83)90006-5), [author-hosted text](https://www.cs.cmu.edu/~sleator/papers/dynamic-trees.pdf). Published theorem. | Foundational dynamic-tree methods. The supplied mutable splay code is assigned O(Q log(K+2)) graph work over Q operations of peak live support K, rather than a worst-case guarantee. |
| `sacha_offline2026` | Sacha, **Auxiliary Trees for QlogQ offline queries about Dynamic Forest**, [Codeforces tutorial](https://codeforces.com/blog/entry/150984), 2026. Author-written offline tutorial; not a peer-reviewed theorem. | A close informal precedent explicitly applies stable-path contraction to functional graphs. Its divide-and-conquer uses edge lifetime intervals known in advance. It prevents claiming that stable-path contraction itself is new. |
| `errichto_sqrt` | Errichto, **Square Root Techniques**, [Codeforces tutorial](https://codeforces.com/blog/entry/96713), especially P9 and its discussion. Author-written offline/block-method tutorial. | Further precedent for stable and unstable transitions in functional graphs. Contextual prior art, not a mathematical premise of the new bound. |

For the direct pointer-following paper, an additional inspected
[full-text mirror](https://citeseerx.ist.psu.edu/document?doi=e5a0f90e1af0ba6f3a1e33b8598a771e1e733c43&repid=rep1&type=pdf)
is recorded because the arXiv landing page was intermittently unavailable.
No external paper full texts or repository source copies are distributed
inside this package.

## 2. Durable7 snapshot

Repository: [VladimirReshetnikov/Durable7](https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c)

Commit: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

The review covered the current collection and frontier catalogs plus
selected proposals. Exact reviewed paths are:

- `README.md`
- `docs/reference/data-structure-catalog.md`
- `docs/reference/frontier-structure-catalog.md`
- `docs/proposals/persistent-delta-map-2026-07-25.md`
- `docs/proposals/persistent-run-delta-vector-2026-07-29.md`
- `docs/proposals/persistent-ancestral-connection-forest-2026-07-29.md`
- `docs/proposals/contextual-rank-sequence-2026-07-25.md`
- `docs/proposals/new-data-structures-2026-07-09.md`
- `docs/proposals/benchmark-independent-next-structures-2026-07-14.md`

These are reviewed implementation catalogs or internal design documents,
not imported new mathematical axioms. The ancestral connection forest
concerns insertion-only connectivity along a version history. It does not
provide arbitrary successor replacement and fast iteration of the
resulting function. This is an interface distinction, not a criticism of
that structure or a claim about uninspected future repository content.

## 3. ProveIt snapshot and all 56 compared topics

Repository directory: [ProveIt data structure designs](https://github.com/VladimirReshetnikov/ProveIt/tree/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design)

Commit: `ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60`.

Index: `docs/design/README.md`; Git blob
`52fa3d39068d2ef53c432fbbb7e38e78d83d9651`.

The index describes **45 topics in 11 families**. Those topics were
compared using the catalog descriptions. Another **11 ZIP packages** at
the directory root were retrieved and their README files, abstracts,
and/or relevant paper sections inspected. This is not a claim of a full
proof audit or formal verification of all 56 papers. Every indexed paper
path and every archive path is pinned in `sources.json`.

### Indexed topics

All family paths below are relative to `docs/design/`.

| Family | Count | Topics |
| --- | ---: | --- |
| `linear-algebra/` | 7 | BranchInverse; BranchWood; midpoint inverse forests; SpectralJet; dynamic pseudoinverses; BranchRank; RankLens |
| `inner-product-indexes/` | 7 | landmark Gram index; BranchGram; sparse-bridge range Gram; pooled persistent product measure; AnchorTensor; Persistent Mosaic Gram; OrbitRope |
| `weighted-product-indexes/` | 3 | hot-endpoint compressed snapshots; compressed weighted-intersection indexes; LagRange |
| `polynomial-products/` | 3 | BranchConv; ForkConvolve; dynamic elementary symmetric functions |
| `quantile-indexes/` | 2 | weighted pair-sum quantiles; orthogonal path queries and bottleneck quantiles |
| `range-query-indexes/` | 8 | ForkJoin (persistent range-join design); ForkJoin (compressed pair-selection design); Versioned Range Join Index; BranchOrderJoin; BranchMode; BranchJaccard; ForkDistinct; BranchOrder |
| `persistent-collections/` | 5 | Acted Persistent Finger Tree; Content-Defined Fingerprint Rope; Persistent Klee-Gap Interval Tree; elastic interval map; MonotonePSQ |
| `tree-structured-counting/` | 3 | persistent separator-contraction indexes; persistent tree overlays; sparse tree inference |
| `subgraph-counting/` | 2 | BranchClique; ForkCycle |
| `string-indexes/` | 3 | affine tracks; substring Hamming oracles; shared-window substring index |
| `distance-indexes/` | 2 | geodesic-group betweenness index; products of weighted-tree distance indexes |

### Additional archive topics

All archive paths below are relative to `docs/design/`. Their exact Git
blob identifiers and byte sizes appear in `sources.json`.

| Archive | Topic compared |
| --- | --- |
| `BranchPath_research_2026-12-03.zip` | Persistent monotone exact directed distances |
| `RangeInverse_2026-12-03.zip` | Rectangle matrix updates and inverse block sums |
| `cactus_transport_sensitivity.zip` | Sparse balance changes in fixed cactus transport networks |
| `dynamic_hamming_shells.zip` | Radial additions and shell queries on a Boolean cube |
| `fenchel-tree.zip` | Persistent convex piecewise linear/quadratic functions |
| `forkflow_research.zip` | Persistent acyclic-network path sums and temporary changes |
| `marked_path_histograms.zip` | Histograms of marked vertices encountered by paths |
| `panelpatch_research_2026-12-03.zip` | Selected inverse panels and coordinate sandboxes |
| `patchforest_2026-12-03.zip` | Persistent sparse fixed-tree inference and PatchFold monoid overlays |
| `scale_sample_tree.zip` | Persistent weighted sampling and range scaling |
| `shortcut_transport.zip` | Hypothetical added links in fixed transport trees |

These are reviewed internal research designs. Their existence does not
independently certify their theorems. PatchOrbit does not rely on their
claimed fast matrix exponents. PatchForest/PatchFold is the closest
internal conceptual comparison: it already uses the number of live
changes and baseline sharing, while keeping the underlying inference or
sequence topology fixed.

## 4. Novelty boundary and evidence status

The proposed contribution is the combination proved in this paper:
current override sources and targets, cycle anchors, online LCA closure
with constant recourse, restoration that shrinks the state, temporary
query refinement, and exact weighted orbit navigation. The result
replaces dependence on the entire preprocessed state count by dependence
on the live deviation count in the stated interface.

The constituent ideas are credited: functional-graph decomposition,
dynamic trees, virtual-tree compression, static level ancestors and
generic persistence are established. The offline functional-graph
tutorial is a close precedent. A finite search found no identical
maintained current-deviation interface, but that does not establish
historical priority or an optimal bound.

The supplied code implements the mutable, amortized link-cut version.
The worst-case top-tree and fully persistent versions are separately
proved constructions. The full top-tree/persistent adapters are not
shipped or empirically validated here. Exact differential tests validate
the executable algorithms and invariants; they do not replace the
asymptotic proofs, establish bit-complexity bounds, or constitute a formal
Lean/Rocq verification.
