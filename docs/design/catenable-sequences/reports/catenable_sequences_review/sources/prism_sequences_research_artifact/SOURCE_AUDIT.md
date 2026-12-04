# Source and novelty audit

This audit records the repository snapshots and primary literature reviewed for the Prism proposal. The research date is December 3, 2026 in the user's Pacific time zone. The ProveIt snapshot's UTC timestamp falls on December 4. The scope is relevant source inspection and a targeted literature search, not a claim to have proved or exhaustively reviewed every cited implementation.

No source-code files from the reviewed repositories are redistributed in this artifact. The Python implementation and tests were written independently for this proposal.

## Pinned repositories

| Repository | Immutable revision | Snapshot date |
| --- | --- | --- |
| [Durable7](https://github.com/VladimirReshetnikov/Durable7/commit/6ca5902dba08d1b8eab5892274f8fcdf875ca73c) | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` | August 9, 2026 UTC |
| [ProveIt](https://github.com/VladimirReshetnikov/ProveIt/commit/9037d5e2053b5c5bdd513cf559944b01fa79e938) | `9037d5e2053b5c5bdd513cf559944b01fa79e938` | December 4, 2026 UTC |

### Durable7 sources inspected

- [Repository README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md)
- [Data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md)
- [Semantic contracts](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/semantic-contracts.md)
- [Python lazy measured sequence implementation](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/measured_sequence.py)
- [Python sequence facades](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/core.py)
- [Bilateral Ancestral Deque proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/bilateral-ancestral-deque-2026-07-25.md)
- [Contextual Rank Sequence proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/contextual-rank-sequence-2026-07-25.md)
- [Python Contextual Rank Sequence implementation](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/contextual_rank_sequence.py)

The measured core uses lazy Hinze–Paterson digits and 2–3 nodes, with memoized suspensions supporting persistent branching. The catalog already includes reversal, ropes, RRB vectors, range-update sequences, and cursors. Those capabilities are exclusions from Prism's novelty claim.

**Contextual Rank Sequence distinction.** The audited implementation stores the original input records with all-start-state transition and event-count summaries. Its query surface includes final-state evaluation, prefix event rank, and event selection returning an original input position and transition ordinal. Its ordinary sequence operations and iteration still refer to the original inputs. It does not expose an erasing transformation that returns a compact catenable output sequence. Prism's output has surviving-record coordinates and independently balanced surviving projections.

**Ancestral deque distinction.** The bilateral design represents two oppositely oriented ancestry intervals. It gives strong indexing/slicing guarantees under an optimal incremental-level-ancestor backend but deliberately excludes general concatenation and middle edits. The shipped simpler backend has different query bounds. Prism does not claim to invent the ancestry primitive or to replace that restricted ADT.

### ProveIt sources inspected

- [Design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/9037d5e2053b5c5bdd513cf559944b01fa79e938/docs/design/README.md)
- [Acted Persistent Finger Tree paper](https://github.com/VladimirReshetnikov/ProveIt/blob/9037d5e2053b5c5bdd513cf559944b01fa79e938/docs/design/persistent-collections/acted_persistent_finger_tree/paper/apft_paper.tex)
- [Content-Defined Fingerprint Rope paper](https://github.com/VladimirReshetnikov/ProveIt/blob/9037d5e2053b5c5bdd513cf559944b01fa79e938/docs/design/persistent-collections/content_defined_fingerprint_rope/paper/cdfr_paper.tex)

The Acted Persistent Finger Tree proposal already combines finger-tree operations with length-preserving lazy actions, noninvertible assignments, and reversal. Prism therefore does not claim that combination as new. Its erasing operation selects a compact projection first and only then applies a length-preserving total map. The strict AVL proof and implementation do not depend on accepting APFT's persistence-sensitive amortized analysis.

The fingerprint-rope proposal addresses equality, substring comparison, and differences. Those are different operations. Other catalogued exclusions include affine-shape comparisons and OrbitRope's specialized correlation operations. Their detailed proofs are not used as premises of Prism's main result.

## Primary literature and what it rules out

| Source | Relevant established result or boundary |
| --- | --- |
| Ralf Hinze and Ross Paterson, *Finger Trees: A Simple General-Purpose Data Structure*, JFP 16(2), 197–217, 2006. [Author page and correction](https://www.staff.city.ac.uk/~ross/papers/FingerTree.html), [DOI](https://doi.org/10.1017/S0956796805005769). | Constant amortized endpoint operations, smaller-piece logarithmic concatenation/split, and monoidal measurement. The author's correction makes preservation of laziness material to the analysis. |
| Haim Kaplan and Robert E. Tarjan, *Purely Functional, Real-Time Deques with Catenation*, JACM 46(5), 577–603, 1999. [DOI](https://doi.org/10.1145/324133.324139). | Constant-time catenation is established prior work; it cannot by itself be Prism's novelty claim. |
| Jules Viennot, Arthur Wendling, Armaël Guéneau, and François Pottier, *Verified Purely Functional Catenable Real-Time Deques*, 2026. [Journal page](https://lmcs.episciences.org/20020), [author PDF](https://cambium.inria.fr/~fpottier/publis/viennot-wendling-gueneau-pottier-verified-catenable-deques.pdf). | A recent verified account of the five real-time deque operations. The interface is different from category erasure plus indexed splitting. |
| Haim Kaplan, Chris Okasaki, and Robert E. Tarjan, *Simple Confluently Persistent Catenable Lists*, SIAM J. Comput. 30(3), 965–977, 2000. [DOI](https://doi.org/10.1137/S0097539798339430). | Constant amortized deque and catenation operations under functional persistence are known. |
| Gerth Stølting Brodal, Christos Makris, and Kostas Tsichlas, *Purely Functional Worst Case Constant Time Catenable Sorted Lists*, ESA 2006. [Author PDF](https://cs.au.dk/~gerth/papers/esa06trees.pdf). | Constant-time join and logarithmic search/update are known. The paper identifies efficient split as a separate difficulty; do not silently add a split bound to its interface. |
| Aleksandar Prokopec and Martin Odersky, *Conc-Trees for Functional and Parallel Programming*, LCPC 2015. [Author page](https://aleksandar-prokopec.com/publications/conc-trees/), [paper](https://aleksandar-prokopec.com/resources/docs/lcpc-conc-trees.pdf). | Balanced concatenation trees and equal-height joining are established. Prism's self-concatenation bound is inherited AVL behavior. |
| Phil Bagwell and Tiark Rompf, *RRB-Trees: Efficient Immutable Vectors*, 2011. [Report](https://infoscience.epfl.ch/record/169879/files/RMTrees.pdf). | Immutable vector concatenation and splitting with logarithmic bounds are established; fixed wider fanout alone is not an asymptotic improvement in sequence length. |
| Arthur Charguéraud and François Pottier, *A Catenable, Splittable, Transient Sequence Data Structure*, PACMPL 10(ICFP), 2026. [Author PDF](https://cambium.inria.fr/~fpottier/publis/chargueraud-pottier-sek.pdf), [DOI](https://doi.org/10.1145/3828706). | Modern transient and persistent sequence tradeoffs need explicit chunk-size and ownership assumptions. This is a different operation bundle. |
| Paweł Gawrychowski, Adam Karczmarz, Tomasz Kociumaka, Jakub Łącki, and Piotr Sankowski, *Optimal Dynamic Strings*, SODA 2018. [Proceedings](https://epubs.siam.org/doi/book/10.1137/1.9781611975031). | Dynamic concatenation/splitting and strong equality/LCP queries already exist; global erasing category maps with current-survivor navigation are the distinct target here. |

The paper also cites the official [`containers` documentation](https://downloads.haskell.org/~ghc/10.0.0.20261109/docs/libraries/containers-0.8.1/Data-Sequence.html) for the ordinary `Data.Sequence.filter` linear-time scan baseline. The artifact's experiment implements an explicit flat stable scan; it does not report measured performance for `containers` or Durable7.

## Search scope and responsible interpretation

The targeted search included combinations of:

- catenable sequence/list/deque with filtering or projection;
- rope projection and alphabet deletion;
- dynamic strings with erasing morphisms or global substitution;
- global relabeling and all-occurrence replacement;
- colored sequences with concatenation and splitting;
- persistent projection families and maintained filtered views;
- balanced grammars under erasing homomorphisms.

The inspected primary sources did not expose this same bundle: a coherent family of independently balanced projected subsequences, inverse-image routing for erasing relabelings, split reconstruction in current coordinates, and navigation bounded by current surviving length after arbitrary admitted operations.

This is a bounded negative search result. It does not prove first publication, patentability, or a universal lower bound. Maintained views, histograms, lazy total maps, persistent path copying, and balanced joins are established components. The proposed contribution is their specific coherent projection-family construction and the proved operation/space tradeoff.

The full-family exponential factor is not hidden. A standard symbol histogram alone does not store the needed survivor sequence, and a source-plus-mask view can retain historical navigation depth. Conversely, any prior structure already maintaining this same projection family would remove the novelty distinction under a different name.
