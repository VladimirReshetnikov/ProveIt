# Sources, provenance, and claim boundaries

Research snapshot: **December 3, 2026**. This is an AI-assisted research
manuscript and executable reference artifact prepared for Vladimir Reshetnikov.
The mathematical claims are proved in the manuscript under its stated model;
the accompanying Python tests are executable checks, not mechanized proofs.

## The supplied repositories

The review used the GitHub connector to inspect the following pinned snapshots.
No repository was modified. The original source copies used during review are
not redistributed in this archive.

| Repository | Inspected commit |
| --- | --- |
| [Durable7](https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c) | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` |
| [ProveIt](https://github.com/VladimirReshetnikov/ProveIt/tree/080019946c7fbda1ad0ad6fb81b1fda2da331afd/docs/design) | `080019946c7fbda1ad0ad6fb81b1fda2da331afd` |

The deque-relevant Durable7 materials included:

- `docs/proposals/bilateral-ancestral-deque-2026-07-25.md`
- `src/Python/src/durable7/finger_tree/core.py`
- `src/Python/src/durable7/finger_tree/measured_sequence.py`
- `src/Python/src/durable7/finger_tree/bilateral_ancestral_deque.py`
- `src/Python/src/durable7/finger_tree/incremental_ancestor.py`
- `src/Python/src/durable7/finger_tree/measures.py`

The deque-relevant ProveIt materials included:

- `docs/design/README.md`
- `docs/design/persistent-collections/spine_finger_tree/spine_finger_tree.tex`
- `docs/design/persistent-collections/spine_finger_tree/spine_finger_tree.py`
- `docs/design/spine_finger_tree_hs_rs.zip`
- `docs/design/fusion_spine_deque.zip`
- `docs/design/persistent-collections/acted_persistent_finger_tree/paper/apft_paper.tex`

Durable7's bilateral ancestral deque is the immediate conceptual starting point:
its two signed ancestry arms remain compact under branching endpoint updates.
SeamDeque extends this representation to arbitrarily many normalized signed
intervals and arbitrary catenation, with a conserved structural parameter.
The ProveIt designs were reviewed to distinguish this contribution from spine
bootstrapping, fusion routing, and acted persistent finger trees. Their stronger
claimed complexity bounds are not imported as lemmas in this paper.

## Primary literature

The full bibliographic entries are in `bibliography.tex` and `references.bib`.
The following source-to-claim mapping is intended to make the dependency clear.

| Source | What the manuscript uses |
| --- | --- |
| [Hinze and Paterson, *Finger trees* (2006)](https://www.staff.city.ac.uk/~ross/papers/FingerTree.html) | The standard lazy measured 2–3 finger-tree substrate and its amortized endpoint/catenation/split analysis. The author page's correction about measured-constructor laziness informs the implementation. |
| [Kaplan and Tarjan, *Purely functional, real-time deques with catenation* (1999)](https://collaborate.princeton.edu/en/publications/purely-functional-real-time-deques-with-catenation/) | Constant-time catenation and endpoint operations are classical. SeamDeque does not claim to improve their general catenation bound. |
| [Kaplan, Okasaki, and Tarjan, *Simple confluently persistent catenable lists* (2000)](https://epubs.siam.org/doi/10.1137/S0097539798339430) | Prior memoized confluently persistent catenation with amortized constant bounds. |
| [Viennot, Wendling, Guéneau, and Pottier, *Verified purely functional catenable real-time deques* (2026)](https://lmcs.episciences.org/20020) | Modern OCaml/Rocq realizations of the classical line of work. This is a prior-art boundary, not a backend used by the artifact. |
| [Myers, *An applicative random-access stack* (1983)](https://publications.mpi-cbg.de/Myers_1983_6328.pdf) | The concrete dynamic ancestry provider: constant link work on insertion and logarithmic ancestor lookup. |
| [Alstrup and Holm, *Improved algorithms for finding level ancestors in dynamic trees* (2000)](https://link.springer.com/chapter/10.1007/3-540-45022-X_8) | The theoretical constant-time incremental leaf-insertion/level-ancestor provider. It is not implemented here; its storage is left as a provider parameter. |
| [Boehm, Atkinson, and Plass, *Ropes: an alternative to strings* (1995)](https://research.google/pubs/ropes-an-alternative-to-strings/) | Prior use of shared tree structure for variable-length sequences. |
| [Crowley, *Data structures for text sequences* (1998)](https://www.cs.unm.edu/~crowley/papers/sds.pdf) | Prior piece tables, source intervals, and text-sequence representations. |
| [Lyu, *Text buffer reimplementation* (2018)](https://code.visualstudio.com/blogs/2018/03/23/text-buffer-reimplementation) | A practical balanced piece tree with source-buffer intervals and positional metadata. |
| [Acar, Charguéraud, and Rainey, *Theory and practice of chunked sequences* (2014)](https://www.andrew.cmu.edu/user/mrainey/chunkedseq/chunkedseq.html) | Prior chunked measured sequence structures; piece-count sensitivity alone is not claimed as new. |

## Original work and inherited components

The proposed new contribution is the signed branchable interval algebra,
one-boundary-fusion normalization, the exact seam-conservation identities,
the sharp fragment-rearrangement bound, and the resulting adaptive operation
bounds. The sharp general defect is `min(2(p-1), p+1)` for a permutation of
`p` nonempty fragments, with each fragment used once and arbitrary individual
reversals. Ordinary block moves have defect at most three, and subrange
reversals at most two, including empty exterior blocks.

The code in `code/` was written for this artifact. It implements these new
layers and the credited classical finger-tree/Myers algorithms; it does not
vendor the supplied repositories. The code uses immutable logical payload
references, append-only ancestry topology, and shared memoized tree suspensions.
Caller-owned payload objects are not deep-frozen.

Novelty is a proposed synthesis and theorem, not a claim of exhaustive priority
or peer-reviewed publication. The main comparison is with an ordinary
element-leaf Hinze–Paterson finger tree. SeamDeque itself uses that same
balancing structure over a different leaf algebra.

## Evidence in this archive

- `paper.tex` / `paper.pdf`: definitions, algorithms, proofs, comparisons,
  applications, limitations, and a claim ledger.
- `results/verification.json`: 337,572 integration assertions, including exact
  seam identities, sharp examples, boundary cases, persistent branches, and
  ancestry-call budgets.
- `results/backbone_verification.json`: independent exhaustive, randomized,
  weighted-split, persistent-replay, lookup-allocation, and compressed-sharing
  checks of the outer tree.
- `results/benchmark.json` and the CSV files: deterministic structural counters.
  The catenation comparison uses fully evaluated inputs and the same tree
  implementation for both representations. These are not timings or a lower
  bound for all possible finger trees.
- `results/operation_counts.pdf` / `.png`: figures generated from those counts.
- `provenance.json`: machine-readable snapshot and environment metadata.
- `SHA256SUMS.txt`: hashes of the delivered files except the checksum file itself.

All complexity bounds assume the manuscript's sequential unit-cost model,
word-sized lengths and pointers, and the chosen ancestry-provider contract.
The seam parameter counts logical piece occurrences, including repeated shared
occurrences. It is not a count of unique heap nodes, unique catenation calls,
or credits available to spend repeatedly along persistent branches.
