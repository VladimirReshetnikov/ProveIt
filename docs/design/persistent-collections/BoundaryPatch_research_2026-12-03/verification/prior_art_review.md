# BoundaryPatch: scoped prior-art audit

Reviewed 3 December 2026 (client date). This is a targeted comparison, not a worldwide novelty certification.

## Recommended contribution wording

BoundaryPatch is a proposed composition of persistent split/join trees, run-compressed Boolean masks, and a shared family of fixed-reference mismatch templates. Its contribution is the combined operation contract: literal range paint, baseline restoration, and aligned copy between retained versions, while maintaining exact mismatch counts, rank/select, and output-optimal dirty-run enumeration. The proved improvement is against specifically named unindexed or point-edit interfaces. Persistence, interval encodings, balanced-tree split/join, range copy, and dynamic rank/select are established techniques.

## Repository evidence

### Durable7 RunDeltaVector

Pinned commit: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

Source: https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-run-delta-vector-2026-07-29.md

Implementation path: `src/Python/src/durable7/finger_tree/persistent_run_delta_vector.py`.

The proposal gives O(log n) amortized point editing/reading, constant-time checkpoint/rollback, exact Theta(r) dirty-run enumeration, O(log(r+2)) dirty membership and run rank, and O(log n) acceptance/reversion of an already known dirty run independent of run length. It explicitly excludes length changes, unrelated-branch merge, range assignment, and arbitrary rebase. It explicitly identifies its interval component with Erwig's DIET and makes no historical priority claim.

Therefore BoundaryPatch must not claim to invent output-optimal dirty-run enumeration. The gain is adding dense paint/copy support with the stated exact indexing contract. Tradeoff: BoundaryPatch keeps one immutable reference, whereas RunDeltaVector can change checkpoints and accept dirty hunks.

### AffineMerge

Source: https://github.com/VladimirReshetnikov/ProveIt/blob/8bcb96da30e362e9fcdd67b23fad630a8f12b380/docs/design/persistent-collections/AffineMerge_research_2026-12-03/paper.tex

AffineMerge has constant descriptors (zero-slope affine maps), affine actions, fixed-coordinate copying, and three-way numerical merge over a common immutable anchor. Its conflict index is built by scanning the common positional refinement and exception dictionaries. It provides conflict membership, rank, and select; its prototype reports coordinates through successive select, explicitly not output optimally. The paper bounds c reported coordinates by O(c[log(P+1)+s_max log^2 n]). It does not maintain a canonical dirty-run boundary tree after each literal paint/copy.

BoundaryPatch specializes the update algebra and maintains the exact reference-comparison mask incrementally. It does not subsume AffineMerge's affine transformations or general three-way conflict semantics.

### Fresh repository additions

ProveIt current main fetched as `8bcb96da30e362e9fcdd67b23fad630a8f12b380`, commit timestamp 2026-12-04T03:22:16Z. Seven new ZIPs are not in the 69-entry catalog read earlier: FrameDeque_research, Saturation_Cost_Tree, acted_fusion_spine_deque, anchorforest_research_2026-12-03, cdfbridge_research, cdfbridge_research_2026-12-03, hourglass-aggregator.

AnchorForest was downloaded through GitHub fetch_file(base64) and inspected; it concerns sparse topology-changing forests around a static tree and does not overlap BoundaryPatch. Its source is saved beside these notes as anchorforest_anchorforest.tex.

## Established ingredients: primary sources

1. Martin Erwig, **Diets for Fat Sets**, Journal of Functional Programming 8(6), 1998. Author's page https://web.engr.oregonstate.edu/~erwig/diet/ and paper https://web.engr.oregonstate.edu/~erwig/papers/Diet_JFP98.pdf . The page describes a search tree whose nodes represent maximal adjacent integer intervals, with ML and Haskell implementations.

2. Guy E. Blelloch, Daniel Ferizovic, Yihan Sun, **Just Join for Parallel Ordered Sets**, SPAA 2016, DOI 10.1145/2935764.2935768. Author PDF https://www.cs.cmu.edu/~yihans/papers/join.pdf . Generic split and join2 plus AVL/red-black/weight-balanced/treap implementations, with logarithmic split/join costs.

3. Nicola Prezza, **A Framework of Dynamic Data Structures for String Processing**, SEA 2017, LIPIcs 75, article 11, DOI 10.4230/LIPIcs.SEA.2017.11. https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SEA.2017.11 . Implements searchable partial sums, gap-encoded bitvectors and run-length compressed strings. Run-length encoding includes global run boundaries plus per-character run lengths. This establishes that dynamic run-compressed rank/select is prior art; it does not supply the BoundaryPatch fixed-reference paint/copy interface.

4. James R. Driscoll, Neil Sarnak, Daniel D. Sleator, Robert E. Tarjan, **Making Data Structures Persistent**, JCSS 38(1), 1989, pp. 86-124, DOI 10.1016/0022-0000(89)90034-2. Author page https://www.cs.cmu.edu/~sleator/papers/Persistence.htm and PDF https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf . Persistence and path-copying are established, not new ingredients.

5. The DYNAMIC author's project repository https://github.com/xxsds/DYNAMIC explicitly documents gap bitvectors and RLE strings, with O(log r) operations for RLE.

## Important comparison boundaries

* Do not claim any array maintaining Hamming counts must scan the painted range. A lazy segment tree with static per-color rank support can update counts efficiently; sufficiently indexed bitvectors can lead to O(log n) paint bounds. BoundaryPatch's joint contract, linear-word templates and run-optimal reporting are what should be compared.
* Aligned persistent range-copy/reset itself is a standard subtree-sharing operation. We found an explicit author-written 2017 tutorial, but academic persistence/join sources are preferable for the manuscript.
* T_c uses the boundary positions of the predicate [B_i != c]. Every unequal adjacent baseline pair contributes to exactly two color templates. This is an elementary linear-space accounting identity, not a new interval compression theorem.
* An equivalent accounting argument builds complement-of-color interval sets: the mismatch mask for c has at most occ(c)+1 runs, summing to at most n+sigma. Boundary representation is useful for splicing and alternating-sum augmentation, rather than the only way to obtain O(n) templates.
* Charge color lookup: deterministic comparison-domain preprocessing and lookup are O(n log(sigma+1)) and O(log(sigma+1)); whole-array paint is O(1) after receiving a resolved template handle. Absent colors share one all-dirty template but retain their distinct actual payload values.
* Count allocation/logical work separately from garbage collection. Discarding a large interior subtree in O(1) means retaining/shared ownership or deferred reclamation, not immediate recursive destruction.

## Searches performed

Queries covered persistent arrays with range copy and reference differences; range assignment and Hamming mismatch maintenance; run-length compressed dynamic bitvectors; persistent interval encodings; and dynamic rank/select. No directly matching full interface was found in the inspected primary sources. Absence from this targeted search does not establish historical novelty.
