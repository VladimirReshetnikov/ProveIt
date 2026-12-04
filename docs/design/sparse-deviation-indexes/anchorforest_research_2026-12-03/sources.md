# Sources, provenance, and contribution boundary

Access date: **3 December 2026**. This file identifies the sources actually
reviewed for the design. It does not claim an exhaustive literature survey.

## Repository snapshots

The following branch heads were independently retrieved using the GitHub
connector's branch endpoint.

| Repository | Revision |
|---|---|
| [VladimirReshetnikov/Durable7](https://github.com/VladimirReshetnikov/Durable7) | 6ca5902dba08d1b8eab5892274f8fcdf875ca73c |
| [VladimirReshetnikov/ProveIt](https://github.com/VladimirReshetnikov/ProveIt) | 6e39309f71deb262cfc5d79848dfadee0de49544 |

Relevant retrieved files and blob identifiers:

| Repository path | Blob SHA | Role |
|---|---|---|
| Durable7/README.md | a8e25464f331843ffff78c4a2b03df86ef592d43 | Existing families and persistence semantics |
| Durable7/docs/reference/data-structure-catalog.md | 722fa3500e69f793480a4fc5226ca3a2f52b6a11 | Public collection interfaces |
| Durable7/docs/proposals/persistent-ancestral-connection-forest-2026-07-29.md | da968bbb3aa8dcfe0c59d7efa4cf1a9d5e2284eb | Existing insertion-only branching connectivity and historical first-connection queries |
| ProveIt/docs/design/README.md | 21da2d82f304b25d439a339e3768e3dfb88fe77c | Survey of existing design families |
| ProveIt/docs/design/tree-structured-counting/patchforest_2026-12-03/tree.tex | 0256e8d59da18d5e5784958c21760394533227f9 | Sparse virtual-tree accounting and temporary query exposure |
| ProveIt/docs/design/tree-structured-counting/patchforest_2026-12-03/discussion.tex | d3b5ddfb95cba70911448c429c969b8875a9b0de | Fixed-topology boundary and persistence/implementation qualifications |

The catalog review included the existing acted finger tree, fingerprint
rope, Klee-gap interval tree, elastic interval map, monotone priority-search
queue, batch weighted sampler, Fenchel tree, sparse tree inference,
PatchForest/PatchFold, and the matrix/range-query families. The complete
implementation of every Durable7 language port was not audited.

AnchorForest reuses PatchForest's current-support accounting, sparse
virtual-tree representation, temporary endpoint exposure, and live-address
persistence strategy. The new proposed interface lets the **active forest
topology change independently of the fixed base geometry**. Missing original
edges, arbitrary valid new links, and cycle-aware restoration require the
additional active-graph invariants in the paper.

## Primary research and code

### Dynamic trees

Stephen Alstrup, Jacob Holm, Kristian de Lichtenberg, and Mikkel Thorup,
*Maintaining Information in Fully Dynamic Trees with Top Trees*,
ACM Transactions on Algorithms 1(2), 243–264, 2005.

- [Journal paper](https://www.cs.uoi.gr/~loukas/courses/grad/Data_Structures_and_Algorithms/papers/p243-alstrup.pdf)
- [Preprint](https://arxiv.org/abs/cs/0310065)
- DOI: 10.1145/1103963.1103966

The journal's Theorem 2.1 supplies logarithmic time/height and linear
space; Section 6.2 gives the topology-tree realization, including arbitrary
degree. Section 6.3 distinguishes the simpler amortized version. The
AnchorForest theorem requires the deterministic worst-case realization.

### Compressed path trees

Daniel Anderson, Guy E. Blelloch, and Kanat Tangwongsan,
*Work-Efficient Batch-Incremental Minimum Spanning Trees with Applications
to the Sliding-Window Model*, SPAA 2020, 51–61.

- [Author PDF](https://www.cs.cmu.edu/~guyb/paralg/papers/AndersonBlellochTangwonsan20.pdf)
- [Preprint](https://arxiv.org/abs/2002.05710)
- DOI: 10.1145/3350755.3400241

Section 3 constructs O(number-of-marks)-size compressed trees preserving
heaviest edges on marked paths. Compressing a marked tree is established
prior art, not the new claim here.

Tom Tseng, Laxman Dhulipala, and Julian Shun,
*Parallel Batch-Dynamic Minimum Spanning Forest and the Efficiency of
Dynamic Agglomerative Graph Clustering*, SPAA 2022, 233–245.

- [Author PDF](https://jshun.csail.mit.edu/dynamic-msf.pdf)
- DOI: 10.1145/3490148.3538584

Sections 5.1–5.2 combine compressed tree copies and non-tree edges, and
maintain insertion/deletion buffers of net snapshot differences.
Cancellation and overlay compression individually already appear there.
The local compressed graphs may have parallel edges, a point that also
matters in AnchorForest's cycle-validation proof.

### Online virtual-tree maintenance

hitonanode, cplib-cpp, tree/auxiliary_tree.hpp.

- [Pinned introduction source](https://github.com/hitonanode/cplib-cpp/blob/f321e854371ccd538af76777a0685f7ffb1be4ae/tree/auxiliary_tree.hpp)
- [Introduction commit](https://github.com/hitonanode/cplib-cpp/commit/f321e854371ccd538af76777a0685f7ffb1be4ae)
- Commit date: 29 February 2024.
- Checked blob: fbbe29d48317c25e91b4424733a9851893832bbc.

Its activation/deactivation procedures already use constant local
virtual-tree changes. The AnchorForest artifact independently implements
and proves the needed Euler-neighbor/LCA refinement and suppression
rules. No third-party implementation is copied into the archive.

### Static monoid paths

Noga Alon and Baruch Schieber, *Optimal Preprocessing for Answering
On-Line Product Queries*, Technical Report 71/87, 1987.

- [Archived paper](https://arxiv.org/abs/2406.06321)

The paper includes arbitrary semigroup tree-path queries and observes the
need to preserve direction for noncommutative products. Its tree-query
discussion gives O(n log n) preprocessing/space with two precomputed
factors per query. The included centroid oracle is an elementary
implementation of a known static bound.

### Persistence

James R. Driscoll, Neil Sarnak, Daniel D. Sleator, and Robert E. Tarjan,
*Making Data Structures Persistent*, Journal of Computer and System
Sciences 38(1), 86–124, 1989.

- [Author PDF](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf)
- DOI: 10.1016/0022-0000(89)90034-2

Historical context. The particular elementary live-address map simulation
used here is stated and proved directly in the AnchorForest paper.

### Recent restricted comparators

Benjamin Aram Berendsohn and Marek Sokołowski,
*Fast Decremental Tree Sums in Forests*, ICALP 2026, LIPIcs 374,
26:1–26:23.

- [Official paper](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.26)
- DOI: 10.4230/LIPIcs.ICALP.2026.26

This studies edge deletions, vertex-weight changes, and component/subtree
sums. Its O((n+m) log* n) group-model total-time bound and stronger
restricted results are not arbitrary-link directed-path-product
full-persistence bounds.

Benjamin Aram Berendsohn, *Universally Optimal Decremental Tree Minima*,
2026.

- [Preprint](https://arxiv.org/abs/2602.15977)

This is another relevant chain-compression/decremental component-aggregate
result. It reinforces the need to avoid treating O(log n) as the best
known bound for every dynamic-forest problem.

## Defensible novelty claim

The paper establishes a **single immutable-baseline, fully persistent
forest-overlay interface with arbitrary directed monoid path queries and
deterministic worst-case dependence on current net support**, by a
composition of known tools and the active-forest correctness argument.

The reviewed sources did not state this exact interface and bound.
That observation supports a scoped design contribution; it does not
certify a first publication or an optimality result. The paper expressly
credits every underlying technique and the close repository ancestor.
