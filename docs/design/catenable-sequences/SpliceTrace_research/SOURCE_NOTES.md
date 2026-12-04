# Source review and contribution boundary

Reviewed on **December 3, 2026** (America/Los_Angeles). This file records the source state used for the design; remote repositories may subsequently change.

## Supplied repositories

| Source | Observed identity | What was used |
|---|---|---|
| [Durable7](https://github.com/VladimirReshetnikov/Durable7) | main commit `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` | Persistent sequence substrates, catalog contracts, and the emphasis on correctly accounting for branching persistence |
| [Durable7 README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md) | blob `a8e25464f331843ffff78c4a2b03df86ef592d43` | Library overview and sequence families |
| [Durable7 data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md) | blob `722fa3500e69f793480a4fc5226ca3a2f52b6a11` | Range-update sequences, reversible deques, ropes, and adjacent collection interfaces |
| [ProveIt](https://github.com/VladimirReshetnikov/ProveIt) | main commit `943cd274e3ec138f558a95716d32e98b5759ccf2` | Data-structure proposal inventory, used to avoid repeating an already catalogued interface |
| [ProveIt design index](https://github.com/VladimirReshetnikov/ProveIt/blob/943cd274e3ec138f558a95716d32e98b5759ccf2/docs/design/README.md) | blob `02afdd22b2b1ce6e70eab0427bafba0fcc719ad3` | Catenable sequences, fingerprint ropes, reference-difference arrays, sparse-deviation indexes, and cross-version distribution comparisons |

SpliceTrace does not import an unverified mathematical theorem from the ProveIt catalog. Its proofs use elementary permutation identities, balanced sequence operations, binary search, event sweeps, and Fenwick trees. No code was copied from either repository. The user-requested deliverable is this standalone research package, not a committed repository change.

## Primary literature inspected

### Persistent sequences

Ralf Hinze and Ross Paterson, *Finger trees: a simple general-purpose data structure*, Journal of Functional Programming 16(2), 197–217 (2006), DOI [10.1017/S0956796805005769](https://doi.org/10.1017/S0956796805005769).

[Author page with summary and corrections](https://www.staff.city.ac.uk/~ross/papers/FingerTree.html). Establishes a familiar persistent sequence substrate and efficient splitting/concatenation. SpliceTrace's proposed novelty is not a new asymptotic bound for those operations.

### Compressed permutations and strict runs

Jérémy Barbay and Gonzalo Navarro, *On compressing permutations and adaptive sorting*, Theoretical Computer Science 513, 109–123 (2013), DOI [10.1016/j.tcs.2013.10.019](https://doi.org/10.1016/j.tcs.2013.10.019).

[Author PDF](https://barbay.cl/Publications/2013-TCS-OnCompressingPermutationsAndAdaptiveSorting-BarbayNavarro.pdf), [arXiv record](https://arxiv.org/abs/1108.4408). Runs and contraction of strict runs are established. Do not present signed-run compression or direct/inverse access as new.

Jérémy Barbay, Travis Gagie, Gonzalo Navarro, and Yakov Nekrich, *Alphabet Partitioning for Compressed Rank/Select and Applications*, ISAAC (2010).

[Author manuscript](https://users.dcc.uchile.cl/~gnavarro/ps/isaac10.1.pdf), Section 4, especially Corollary 3. Explicitly discusses contiguous incrementing/decrementing runs and dual predecessor indexes for permutation and inverse access. This is a particularly close antecedent for the representation. The paper's O(log r) binary-search access bound does not supersede its word-RAM tradeoffs.

### Dynamic permutations

Zsuzsanna Lipták, Francesco Masillo, and Gonzalo Navarro, *Maintaining the cycle structure of dynamic permutations*, [arXiv:2306.04470](https://arxiv.org/abs/2306.04470) (2023).

Maintains cycle operations, application, inverse application, and iteration under item transpositions. Those are different queries from exact distances between arbitrary retained historical orderings. SpliceTrace is not a replacement for its dynamic cycle operations.

### Block deltas

Walter F. Tichy, *The string-to-string correction problem with block moves*, ACM Transactions on Computer Systems 2(4), 309–321 (1984), DOI [10.1145/357401.357404](https://doi.org/10.1145/357401.357404).

[Author institutional record](https://ps.ipd.kit.edu/english/176_594.php). Classical work on common-substring coverings and block deltas. Its notion of an optimal covering must not be confused with a shortest history path or with Ulam distance.

### LCS, move schedules, and numerical baselines

Matthew Piekenbrock and Jose A. Perea, *Move schedules: fast persistence computations in coarse dynamic settings*, Journal of Applied and Computational Topology 8, 301–345 (2024), DOI [10.1007/s41468-023-00156-3](https://doi.org/10.1007/s41468-023-00156-3).

[Primary article](https://link.springer.com/article/10.1007/s41468-023-00156-3). Relates permutation LCS to minimum single-item moves and uses an O(n log log n) explicit-input computation. The application concerns persistent homology, a different meaning of persistence.

Timothy M. Chan and Mihai Pătraşcu, *Counting Inversions, Offline Orthogonal Range Counting, and Related Problems*, SODA (2010), DOI [10.1137/1.9781611973075.15](https://doi.org/10.1137/1.9781611973075.15).

[Author manuscript](https://people.csail.mit.edu/mip/papers/invs/paper.pdf). Provides O(n sqrt(log n)) word-RAM inversion counting. It rules out calling the conventional O(n log n) comparator a universal optimum. SpliceTrace's advantage is the k-dependent historical representation, not a new fastest algorithm for every explicit-input permutation.

## Search scope and novelty statement

Targeted searches used combinations of persistent permutations, edit histories, block moves/reversals, Kendall distance, strict-run compression, compressed LIS, rank displacement, and historical sequence comparison. Independent searches and repository review did not locate the exact combined interface.

The proposed contribution is **query-local compilation of a recorded version path into a small relative permutation, followed by a reusable exact comparison index**. The proofs establish its upper bounds. They do not establish exhaustive literature-wide priority or a lower bound against every earlier data structure. The paper explicitly credits established building blocks and distinguishes the claimed interface.

The manuscript's claims and all artifacts can therefore be evaluated independently of novelty: even if an equivalent prior historical compiler is found, its formulas, complexity statement under the recorded-path parameter, and implementation remain checkable.
