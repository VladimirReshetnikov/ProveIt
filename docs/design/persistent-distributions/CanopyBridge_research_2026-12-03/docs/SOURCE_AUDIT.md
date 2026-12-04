# CanopyBridge: sources, comparisons, and contribution scope

Review date: December 3, 2026.

CanopyBridge was developed after reviewing the supplied Durable7 collection, ProveIt's recent data-structure designs, and relevant primary literature. This audit records what was inspected and what those sources establish. Exact repository file identities are recorded in [source_manifest.json](source_manifest.json).

## 1. Repository snapshots and inspection depth

The reviewed snapshots are:

| Repository | Commit | Commit timestamp, UTC |
|---|---|---|
| [VladimirReshetnikov/Durable7](https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c) | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` | 2026-08-09 03:45:37 |
| [VladimirReshetnikov/ProveIt](https://github.com/VladimirReshetnikov/ProveIt/tree/d5d8a0675624dd9426743641defe338727180e8e) | `d5d8a0675624dd9426743641defe338727180e8e` | 2026-12-04 03:30:34 |

The latter timestamp corresponds to December 3 in the review's Pacific time zone. All repository links below are pinned to these snapshots.

The **complete ProveIt design catalog** was read. The family table describes 76 indexed designs; ResidualRope and cdfmerge were additionally present as top-level archives. The catalog survey establishes the described operation territory, not the validity of every design. The source-paper inspection focused on the contracts and arguments identified below. Complete source files were retrieved where listed, but retrieval is not described as a complete independent proof verification.

The **ResidualRope archive README** was read in full. Selected sections of its paper were also inspected. For the other ProveIt papers below, the listed sections were inspected directly from their LaTeX sources. Sources considered only through the catalog are explicitly separated in Section 3.

Durable7's README and catalogs were reviewed together with selected proposal documents and implementation methods. The source-level checks were used to avoid comparing a new design with an artificially weak description of a shipped structure. The detailed files and scopes appear in the manifest.

## 2. Source-paper comparisons in ProveIt

### RatioBridge: the certificate representation being extended

Source: [docs/design/persistent-distributions/RatioBridge_2026-12-03/paper/ratio_bridge.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/persistent-distributions/RatioBridge_2026-12-03/paper/ratio_bridge.tex).

Inspected: abstract, main theorem, pair-index contract, source references, and the described scalar/core representation.

RatioBridge maintains nonnegative weights on a fixed ordered support under persistent point assignment and interval scaling. It separates a scalar multiplier from an immutable core, preserving exact proportionality certificates under whole-subtree scaling. Synchronized traversal of two retained roots constructs a quotient for related distributions in

$$O\!\left(1+k\log\left(1+\frac nk\right)\right).$$

Its readouts include total variation, overlap, separable divergences, likelihood-ratio information, and maximal coupling. CanopyBridge directly builds on this representation principle. Scalar/core separation, comparison of arbitrary retained roots, and skipping shared proportional subtrees are therefore not claimed as independent inventions here.

### CDFBridge: the closest line-transport design

Source: [docs/design/persistent-distributions/cdfbridge_research_2026-12-03/paper/cdfbridge.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/persistent-distributions/cdfbridge_research_2026-12-03/paper/cdfbridge.tex).

Inspected: abstract, main theorem, operation table, definitions of the CDF quantities, and contribution/scope discussion.

CDFBridge extends proportional sharing to an ordered line with unequal support gaps. It computes exact line Wasserstein-1, Kolmogorov-Smirnov and related cumulative quantities. A gap-weighted prefix moment supports integration on a shared proportional block, and a crossing-count argument avoids an extra logarithmic factor.

CanopyBridge shares the ideas of exact affine residual integration and charging only blocks that actually contain a sign crossing. Its new tree-specific representation stores **rooted subtree masses** in heavy-first preorder. A logical edit becomes subtree scaling together with chain-contained additions. The essential new invariant is that a segment spanning multiple heavy chains has no additive bias. A shared such segment is therefore integrable by proportionality, while a shared single-chain segment has monotone intrinsic masses whenever a positive effective multiplier exposes it. The proof controls sign changes through the endpoints of the primitive intervals on both branches.

This is an extension of the supplied distribution designs to the stated fixed-tree update/query interface. It does not replace the CDF-specific stochastic-order and hinge-loss operations of CDFBridge, and it does not claim to have invented monotone absolute-sum integration.

### Tree distance oracles: static catalog queries

Source: [docs/design/path-indexes/tree_distance_oracles/tree_distance_oracles.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/path-indexes/tree_distance_oracles/tree_distance_oracles.tex).

Inspected: abstract, principal theorem, operand definition, comparison scope, and references.

This source preprocesses fixed catalogs of records, each naming a vertex in each of several weighted trees. A query supplies two catalog IDs. Its low-rank-plus-sparse representation also supports comparisons of stored tree histograms, under the stated thin-product premise. The catalog size, dimension regime, and preprocessing tradeoff differ from CanopyBridge's online persistent updates. CanopyBridge does not improve that index's arbitrary named-pair query theorem; it serves branching distributions maintained by point and subtree edits.

### Cactus transport sensitivity: a different sparse-input interface

Source: [docs/design/transport-networks/cactus_transport_sensitivity/paper.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/transport-networks/cactus_transport_sensitivity/paper.tex).

Inspected: abstract, principal theorem, query contract, comparisons, and references.

The cactus index preprocesses one fixed graph and signed baseline supply vector. Each query supplies a balanced perturbation on $k$ vertices and is answered in $O(k\log^3 n)$ time after $O(n\log n)$ preprocessing. It also gives a dynamic consequence by rebuilding.

CanopyBridge's two operands are independently selected retained distributions. A single subtree scale can change a linear number of local weights, and normalization can change every positive probability. Thus the useful small parameter is a structured edit history, not necessarily sparse support of a signed vertex perturbation against one fixed baseline. Conversely, the cactus result permits cycles; CanopyBridge's main theorem fixes a tree. The cactus paper's comparison lower bound is not transferred to CanopyBridge as an optimality result.

### Other inspected source papers

| Design | Source inspection | Relation to this work |
|---|---|---|
| [AffineMerge](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/persistent-collections/AffineMerge_research_2026-12-03/paper.tex) | Abstract, numerical merge contract, operation bounds, scope | Affine sharing for numerical three-way merging; its exceptional-anchor-value interface is different. |
| [MobiusRope](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/string-indexes/mobius_rope_research_2026-12-03/paper/mobius_rope.tex) | Abstract, operation contract, comparison scope and extension boundary | Projective-line sequence comparison with bounded encoding repair; no tree-mass transport operation. |
| [AnchorForest](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/sparse-deviation-indexes/anchorforest_research_2026-12-03/paper/anchorforest.tex) | Abstract, operation contract, main theorem | Current-deviation bounds for edited topology and edge labels. CanopyBridge fixes topology and permits dense subtree reweighting. |
| [PanelPatch](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/linear-algebra/panelpatch_research_2026-12-03/paper.tex) | Abstract and principal theorem | Selected inverse panels and persistent matrix sandboxes, using a different algebraic backend. |
| [RangeInverse](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/linear-algebra/RangeInverse_2026-12-03/paper.tex) | Abstract and principal theorem | Reduces rectangle matrix updates to point updates; no tree-transport comparison. |
| [ForkJoin](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/range-query-indexes/ForkJoin_research/paper.tex) | Abstract, range-join definition, principal theorem | Weighted equality/dominance joins between historical positional ranges. |
| [ForkDistinct](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/range-query-indexes/forkdistinct_research_2026-12-03/paper.tex) | Abstract, frequency-threshold definition, principal theorem | Nonlinear distinct/frequency intersections using predecessor layers. |
| [Shortcut transport](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/transport-networks/shortcut_transport/paper/shortcut_transport.tex) | Catalog operation summary and source references | Evaluates proposed new links for a fixed transport problem; changes a different input. |
| [ResidualRope archive](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/ResidualRope_research_2026-12-03.zip) | Full README; paper's main theorem, action algebra and split rule | Editable outputs of a fixed family of stateful erasing transformations; unrelated operation domain. |

Every linked path and its exact Git blob SHA are also listed in the machine-readable manifest. No imported theorem from the ProveIt matrix-multiplication catalog is an assumption of CanopyBridge.

## 3. Catalog-only comparisons

The following descriptions were used only as catalog-level context, rather than as independently examined source proofs:

* **PrefixTransport** and the other **CDFBridge** write-up: overlapping exact line-distribution comparisons.
* **ScaleSampleTree** and **RefreshTree**: persistent weighted sampling and coupling-based sample refresh.
* The remaining catenable-sequence designs, including **FrameDeque**, **ActedFusionSpineDeque**, and **Prism Sequences**.
* The other inverse, Gram, polynomial, range-query, convex-regression, sparse-deviation and counting entries in the design catalog.

Their source papers are not silently counted among the directly inspected papers in Section 2. The catalog review was used to choose a distinct operation target; it was not an exhaustive verification of all designs or their literature claims.

Catalog source: [docs/design/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/d5d8a0675624dd9426743641defe338727180e8e/docs/design/README.md).

## 4. Durable7: existing capabilities credited

Durable7 supplies persistent collections, measured sequences, lazy range actions, structural sharing, and exact change-oriented representations. These establish a strong engineering baseline. CanopyBridge does not claim that persistence, lazy affine tags, or shared-subtree skipping are new.

The directly inspected implementation methods also ruled out easy but misleading alternative novelty claims:

* [persistent_chunked_bit_set.py](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/persistent_chunked_bit_set.py) already uses a run-adopting hedge merge for Boolean set operations. A full two-stream scan would be an unfair description of its strongest implementation.
* [persistent_map_patch.py](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/hamt/persistent_map_patch.py) prunes shared CHAMP subtries when extracting changes.
* [persistent_relation.py](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/hamt/persistent_relation.py), [persistent_directed_graph.py](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/hamt/persistent_directed_graph.py), and [persistent_indexed_map.py](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/hamt/persistent_indexed_map.py) expose richer indexing and graph operations than an unaugmented map.

Documentation consulted includes the [README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md), [data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md), [frontier catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/frontier-structure-catalog.md), and the specific proposal paths listed in the manifest. The review did not run the entire Durable7 test suite or independently prove every documented complexity claim.

## 5. Primary literature

### Tree transport and its applications

1. **Steven N. Evans and Frederick A. Matsen.** *The phylogenetic Kantorovich-Rubinstein metric for environmental sequence samples.* Journal of the Royal Statistical Society, Series B 74(3), 569-592 (2012). [Primary manuscript](https://arxiv.org/abs/1005.1699); [DOI](https://doi.org/10.1111/j.1467-9868.2011.01018.x). Establishes the relationship between weighted UniFrac and Kantorovich-Rubinstein distance and the computable tree integral. The transport identity used here is classical.

2. **Tam Le, Makoto Yamada, Kenji Fukumizu, and Marco Cuturi.** *Tree-Sliced Variants of Wasserstein Distances.* NeurIPS 2019. [Official paper](https://proceedings.neurips.cc/paper_files/paper/2019/file/2d36b5821f8affc6868b59dfc9af6c9f-Paper.pdf). Proposition 1 gives the exact weighted absolute subtree-mass formula. The paper supplies application context for fixed tree metrics and averages over several trees.

3. **Yuki Takezawa, Ryoma Sato, Zornitsa Kozareva, Sujith Ravi, and Makoto Yamada.** *Fixed Support Tree-Sliced Wasserstein Barycenter.* AISTATS 2022, PMLR 151, 1120-1137. [Official proceedings](https://proceedings.mlr.press/v151/takezawa22a.html). Its stated baseline is linear-time tree-Wasserstein evaluation. The work targets barycenter optimization, not CanopyBridge's persistent edit interface.

4. **Makoto Yamada, Yuki Takezawa, Ryoma Sato, Han Bao, Zornitsa Kozareva, and Sujith Ravi.** *Approximating 1-Wasserstein Distance with Trees.* [arXiv:2206.12116](https://arxiv.org/abs/2206.12116), submitted June 24, 2022. Describes linear-in-tree-size evaluation and learning tree edge weights to approximate another ground metric. CanopyBridge fixes the selected metric tree.

5. **Catherine A. Lozupone, Micah Hamady, Scott T. Kelley, and Rob Knight.** *Quantitative and qualitative beta diversity measures lead to different insights into factors that structure microbial communities.* Applied and Environmental Microbiology 73(5), 1576-1585 (2007). [DOI](https://doi.org/10.1128/AEM.01996-06). The implemented branch-length normalized weighted-UniFrac ratio is explicitly documented in the [official ecodive reference](https://cmmr.github.io/ecodive/reference/normalized_unifrac.html), which cites this paper. This additional normalization is distinct from normalizing each sample to total mass one.

### Approximate and dynamic competitors

6. **Andrew McGregor and Daniel Stubbs.** *Sketching Earth-Mover Distance on Graph Metrics.* APPROX 2013. [Author paper](https://people.cs.umass.edu/~mcgregor/papers/13-approx1.pdf); [author's publication list confirming venue](https://people.cs.umass.edu/~mcgregor/research/research.html). Gives approximate tree-EMD sketches with polylogarithmic streaming updates, using a path decomposition. This prevents any claim that all dynamic EMD methods require linear scans. Its approximation and maintained-stream contract differ from exact comparison of chosen retained versions with subtree scaling.

7. **Megascale microbiome analysis with DartUniFrac.** Nature Biotechnology (2026). [Publisher article](https://www.nature.com/articles/s41587-026-03260-8); [DOI](https://doi.org/10.1038/s41587-026-03260-8). The retrieved publisher text describes approximate UniFrac through weighted MinHash, with pairwise work depending on sketch size. Its streaming mode computes blocks of a pair-distance matrix; it is not ordinary full persistence of edited distributions. CanopyBridge does not claim to beat these approximate methods in throughput or memory.

### Standard data-structure ingredients

8. **Daniel D. Sleator and Robert E. Tarjan.** *A Data Structure for Dynamic Trees.* Journal of Computer and System Sciences 26, 362-391 (1983). [Author paper](https://www.cs.cmu.edu/~sleator/papers/dynamic-trees.pdf); [DOI](https://doi.org/10.1016/0022-0000(83)90006-5). Heavy-path decomposition and path-update methods are established ingredients. CanopyBridge uses a static decomposition, not a new link-cut or top-tree theorem.

9. **James R. Driscoll, Neil Sarnak, Daniel D. Sleator, and Robert E. Tarjan.** *Making Data Structures Persistent.* Journal of Computer and System Sciences 38(1), 86-124 (1989). [Author page](https://www.cs.cmu.edu/~sleator/papers/Persistence.htm). Persistence and path copying are classical.

10. **Umut A. Acar, Daniel Anderson, Guy E. Blelloch, Laxman Dhulipala, and Sam Westrick.** *Parallel Batch-Dynamic Trees via Change Propagation.* ESA 2020, LIPIcs 173, 2:1-2:23. [Official proceedings](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2020.2). Gives expected batch work of the form $O(k\log(1+n/k))$ for a different dynamic-tree interface. The form of this bound and generic boundary-path counting are not themselves claimed as new principles.

## 6. The precise improvement and its limits

The proposed contribution is the following complete contract: retain branching distributions on one fixed weighted tree; update a vertex or rescale a rooted subtree; and select any two historical versions for exact transport comparison. The representation supports that contract by preserving affine common-core certificates for subtree masses. Its comparison bound depends on the primitive intervals separating the chosen versions, with a dense linear fallback.

The demonstrated comparison is against exact full-tree evaluation of the transport formula. After a single supported edit, that evaluation still visits all tree edges, whereas CanopyBridge takes $O(\log^2 n)$ on a general tree and $O(\log n)$ on a path or star. This can hold after a dense subtree reweighting and after normalization changes every positive probability. The tradeoff is maintaining the persistent index during edits; the paper accounts for that work and storage.

The search covered exact tree-Wasserstein/EMD evaluation, dynamic and streaming transport, persistent comparisons, normalized weighted UniFrac, and relevant repository designs. It did not locate the complete CanopyBridge interface and bound. This bounded search supports a research proposal, not a certification of worldwide priority. No lower bound against every possible data structure, no optimality theorem, and no production-speed superiority are asserted.

No third-party reference source code or reference paper is bundled in this package. The code, proof, experiments, and review documents supplied here describe the proposed construction; external material is identified by its source links and repository hashes.

