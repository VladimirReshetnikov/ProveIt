# Source review and novelty boundary

Review date: 3 December 2026. This is a bounded research review, not a
certification of worldwide priority. The paper supplies its own proofs for
the composition it proposes. Existing projection trees, virtual trees,
dynamic-tree backends, static LCA algorithms, and persistent-memory
simulations are credited rather than presented as new primitives.

## 1. Supplied repositories

### Durable7

Repository: <https://github.com/VladimirReshetnikov/Durable7>

Observed `main` commit: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.
The README, the data-structure book, the frontier catalog, and several
research proposals were inspected. The current book and README were used
in preference to stale implementation-status comments in older proposals.
The most relevant sources were:

- `README.md`
- `docs/book/durable7-data-structures.tex`
- `docs/reference/frontier-structure-catalog.md`
- `docs/proposals/new-data-structures-2026-07-09.md`
- `docs/proposals/benchmark-independent-next-structures-2026-07-14.md`
- `docs/proposals/contextual-rank-sequence-2026-07-25.md`
- `docs/proposals/persistent-ancestral-connection-forest-2026-07-29.md`

Relevant existing designs include PersistentDeltaMap and
PersistentRunDeltaVector, which already maintain exact changes relative to a
checkpoint. AncestralSliceQueue and BilateralAncestralDeque use append-only
ancestry. ContextualRankSequence supplies finite-state contextual sequence
summaries. PersistentMonotoneActionHeap supports lazy monotone transforms.
PersistentAncestralConnectionForest handles branching insertion-only union
histories, including first-connection queries.

These sources ruled out presenting checkpoint-relative state or a branching
union history as a new contribution. DeviationForest instead permits both
deletion and insertion of forest edges, arbitrary original query endpoints,
and restoration to the immutable baseline. It does not replace the general
persistent collection interfaces in Durable7.

### ProveIt design catalog

Repository path:
<https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/design>

Observed `main` commit: `14855a12f5fa1fc20d94e5198cd9a5e065275d6b`.
Catalog blob: `52fa3d39068d2ef53c432fbbb7e38e78d83d9651`.

The catalog describes 45 designs in eleven families. Its descriptions were
reviewed across all families; this does not assert a line-by-line proof audit
of every cataloged manuscript. The families are:

| Family | Catalog entries |
|---|---:|
| Linear algebra | 7 |
| Inner products | 7 |
| Weighted products | 3 |
| Polynomial products | 3 |
| Quantiles | 2 |
| Range queries | 8 |
| Persistent collections | 5 |
| Tree-structured counting | 3 |
| Subgraph counting | 2 |
| Strings | 3 |
| Distances | 2 |

The directory also contained eleven root ZIP packages, which were retrieved
and inspected. Their filenames and content identifiers are recorded in
`source_manifest.json`. Upstream ZIPs are not redistributed in this archive.

| Package | Main topic | Relationship to this proposal |
|---|---|---|
| BranchPath | Persistent directed shortest paths under monotone edits | Different graph and update model |
| RangeInverse | Rectangle matrix edits and inverse queries | Matrix transformations |
| Cactus transport sensitivity | Sparse balance changes on fixed cacti | Fixed topology and flow objectives |
| Dynamic Hamming shells | Radial updates and shell histograms | Different domain |
| Fenchel tree | Persistent piecewise linear-quadratic convex functions | Different representation and operations |
| ForkFlow | Persistent path sums in fixed-order DAGs | General directed paths and algebraic bounds |
| Marked-path histograms | Coverage histograms over terminal paths | Path counting rather than forest topology |
| PanelPatch | Selected inverse panels and hypothetical matrix patches | Matrix interface |
| PatchForest | Sparse current factor deviations on a fixed tree | Closest repository predecessor |
| ScaleSampleTree | Persistent weighted sampling and range scaling | Sampling interface |
| Shortcut transport | Fixed-tree transport under a few added links | Independent transport scenarios |

PatchForest already proposes a current-support index on a **fixed topology**,
a PatchFold specialization for sparse array monoid overlays, and a generic
live-memory persistence compiler. DeviationForest credits those ideas. Its
proposed additional contract maintains the **forest topology itself** under
cuts, links, reweightings, restorations, and queries at previously unseen
vertices. The persistent simulation is a supporting construction, not a
separate novelty claim.

The ProveIt catalog states that its delivered research designs are not
checked formalizations. This manuscript does not rely on recent conditional
matrix-multiplication bounds from that catalog.

## 2. Closest published antecedents

### Dynamic tree projections

Stephen B. Peckham, *Maintaining Tree Projections in Amortized O(log n)
Time*, Cornell TR89-1034, September 1989.

Institutional record:
<https://ecommons.cornell.edu/entities/publication/133df5d4-252a-42f9-8b44-dcc6a86e377b>
and permanent handle <https://hdl.handle.net/1813/6834>.

The institutional abstract describes links and cuts in a forest together
with mark/unmark operations maintaining the marked-node/LCA projection.
The full report could not be retrieved during this review. Its exact use
of the parameter `n` and its full interface were therefore not independently
verified. The abstract alone is enough to establish that dynamic marked-tree
projection is old. This manuscript makes no priority claim for that primitive.

### Dynamic terminal compression

Davide Bilò, Luciano Gualà, Stefano Leucci, and Luca Pepè Sciarria,
*Finding Diameter-Reducing Shortcuts in Trees*, JCSS 153 (2025), 103658.

DOI: <https://doi.org/10.1016/j.jcss.2025.103658>.
Full accessible preprint: <https://arxiv.org/pdf/2305.17385>.

Section 3.2 and Appendix C were inspected. The work stores a shrunk terminal
tree in a link-cut structure. Its three terminal-insertion cases append a
leaf, subdivide an edge, or subdivide at a newly exposed LCA and append a
leaf. The public operations include MakeTerminal, Shrink, SetAlpha, and
ReportFarthest. A full-baseline top tree supplies marked-ancestor searches,
charged O(log n), and the application uses rollback between source vertices.

This is direct prior art for a substantial part of the construction. The
paper's proposed contract uses a sparse preorder dictionary and static LCAs,
cleans up no-longer-needed terminals immediately, and maintains the edited
forest relative to a fixed baseline indefinitely. That combination is the
contribution being offered for review. The earlier work is not described as
having no dynamic operations: its auxiliary trees do perform links and cuts.

### Dynamic-tree and persistence foundations

- Sleator and Tarjan, *A Data Structure for Dynamic Trees*, JCSS 26(3),
  1983: <https://www.cs.cmu.edu/~sleator/papers/dynamic-trees.pdf>.
  This is the foundation for the prototype's link-cut approach. The prototype
  specifically uses splaying and provides amortized bounds.
- Alstrup, Holm, de Lichtenberg, and Thorup, *Maintaining Information in
  Fully Dynamic Trees with Top Trees*, ACM TALG 1(2), 2005:
  <https://arxiv.org/abs/cs/0310065>. This supplies the worst-case logarithmic
  backend used in the theorems. That backend is not implemented in this
  package.
- Bender and Farach-Colton, *The LCA Problem Revisited*, LATIN 2000:
  <https://www.ics.uci.edu/~eppstein/261/BenFar-LCA-00.pdf>. This supports the
  linear-space, constant-query LCA option. The prototype uses a simpler
  Euler-tour sparse table.
- Driscoll, Sarnak, Sleator, and Tarjan, *Making Data Structures Persistent*,
  JCSS 38(1), 1989: <https://doi.org/10.1016/0022-0000(89)90034-2>.
  This is historical context for persistence, not a claim that the paper's
  exact black-box simulation has constant overhead.

## 3. Comparators that prevent overbroad claims

- Ikram, Brady, Anderson, and Blelloch, *Parallel Batch Queries on Dynamic
  Trees: Algorithms and Experiments*, 2025:
  <https://arxiv.org/abs/2506.16477>. Its batch-size parameter differs from
  the number of active deviations. DeviationForest is not a replacement for
  its parallel batch guarantees.
- Berendsohn and Sokołowski, *Fast Decremental Tree Sums in Forests*, ICALP
  2026: <https://doi.org/10.4230/LIPIcs.ICALP.2026.26>. Deletion-only
  component sums admit stronger specialized bounds, including O(log* n)
  per operation in the stated setting. The paper does not claim to beat
  these restricted operations universally.
- Berendsohn, *Universally Optimal Decremental Tree Minima*, 2026:
  <https://arxiv.org/abs/2602.15977>. This further limits any claim of
  universal superiority for restricted decremental aggregates.

The standard O(log n) full-size dynamic-forest guarantee is an upper-bound
comparator. It is not a lower bound on every access of every competing data
structure. Self-adjusting implementations can exploit favorable sequences.

## 4. Claim that survives the review

The manuscript proves a concrete parameterized interface: after shared
preprocessing, fixed-baseline forest edge edits and arbitrary-endpoint path
queries take O(log(k+2)) worst-case time with O(k+1) mutable words, where `k`
is the current number of nondefault edge records. It explicitly handles
restoration, query cleanup, arbitrary directional monoids, component mass,
and two versioning tradeoffs.

No matching published interface was located in this review. That observation
does not establish that no earlier matching result exists. The design should
be evaluated as a proved research proposal assembled from classical
techniques, with publication priority still open. Obtaining and comparing
the complete Peckham report is a particularly useful next literature step.

