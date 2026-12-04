# Source audit and claim boundary

Report date: December 3, 2026 (America/Los_Angeles).

## Repository snapshots

The live ProveIt repository changed during this investigation. The final
comparison uses the later pinned snapshot, not the earlier catalog that
still listed BoundaryPatch as a ZIP archive.

| Repository | Pinned commit | Materials inspected |
| --- | --- | --- |
| Durable7 | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` | README, data-structure catalog, relevant sequence and proposal contracts |
| ProveIt | `c37de182ae20350dabf76c87b55deb6bc39e5d48` | Full design catalog; APFT and FrameDeque sources; closest design families, including the newly extracted proposals |

The APFT paper's content blob SHA was
`20ecd1cfaa230de67be01776efcee0868d0cb8ea`; FrameDeque's was
`11f6a455e0405e10de5bcd0ff0b286456d4c96c8`. The final design catalog's
content blob SHA was `02afdd22b2b1ce6e70eab0427bafba0fcc719ad3`.

Primary repository links:

- [Durable7](https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c)
- [ProveIt design catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/c37de182ae20350dabf76c87b55deb6bc39e5d48/docs/design/README.md)
- [APFT paper](https://github.com/VladimirReshetnikov/ProveIt/blob/c37de182ae20350dabf76c87b55deb6bc39e5d48/docs/design/catenable-sequences/acted_persistent_finger_tree/paper/apft_paper.tex)
- [FrameDeque paper](https://github.com/VladimirReshetnikov/ProveIt/blob/c37de182ae20350dabf76c87b55deb6bc39e5d48/docs/design/catenable-sequences/FrameDeque_research/paper/pcd_paper.tex)

APFT's explicit acted-monoid definition uses the same tag on both children.
GaugeChain instead needs the right tag shifted by the left child's length.
FrameDeque's operation-scope discussion excludes arbitrary position-dependent
matrix multipliers because polynomial degrees can grow. The structured
triangular group used here supplies a concrete closed exception. Neither
observation implies a fundamental barrier to extending those frameworks.

## Established ingredients

| Source | Fact used |
| --- | --- |
| [Driscoll, Sarnak, Sleator, Tarjan, 1989](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf) | Full persistence and immutable/path-copying design context |
| [Hinze and Paterson, 2006](https://www.cs.ox.ac.uk/ralf.hinze/publications/FingerTrees.pdf) | Measured persistent sequences and classical sequence-operation tradeoffs |
| [Blelloch, Ferizovic, Sun, 2016](https://www.cs.cmu.edu/~blelloch/papers/BFS16.pdf) | Join/split balanced-tree algorithms and height-sensitive join analysis |
| [Laaksonen, Handbook, 2018, printed pp. 260-261](https://cses.fi/book/book.pdf) | Polynomial lazy propagation and shifting child coordinate origins |
| [Schollwöck, 2013, Eq. (8)](https://www.cond-mat.de/events/correl13/manuscripts/schollwoeck.pdf) | Matrix-product gauge freedom through adjacent inverse cancellation |

The report proves its own closure, semantics, complexity, and optional moment
claims. It does not import unverified recent matrix-multiplication exponents,
new lower bounds, or results from ProveIt's theorem catalog.

## Search scope

Targeted primary-source searches included combinations of:

- data structure, gauge transformations, matrix sequence;
- segment tree, matrix product, polynomial conjugation;
- unitriangular, segment tree;
- persistent, telescoping, matrix, rope;
- polynomial, noncommutative, lazy propagation.

The review found standard gauge cancellation and polynomial lazy propagation,
but did not locate this complete editable persistent interface with the
weighted-degree group and stated bounds. This is a limited search result,
not proof of historical priority.

Sequence BDDs were also examined before selecting the final direction;
their established residual-language sharing made a simple bitvector-set DAG
an unsuitable novelty claim. The final ProveIt snapshot also includes
PrefixFold. Those structures are outside GaugeChain's problem.

## Claim ledger

| Claim | Status and evidence |
| --- | --- |
| Weighted-degree tags stay bounded under unlimited composition | Elementary proof in the paper; independent algebra checks |
| Whole action O(1), local operations O(log n) at fixed parameters | Persistent AVL proof plus structural operation probes |
| Core implementation matches eager semantics | Independent deterministic tests, exact logs in `artifacts/` |
| Exact factor products with singular factors | No data-factor inverse in any operation; tested examples |
| Linear-to-constant separation | Proven for representations explicitly rewriting changed factors |
| Improvement over every known specialized structure | **Not claimed** |
| Historical priority of full combination | **Not established** |
| Graded moments | Proved and algebraically tested; no AVL moment API shipped |
| Reverse-and-adjoint | Proved and algebraically tested; no reversal API shipped |
| Formal verification or production readiness | **Not claimed** |
