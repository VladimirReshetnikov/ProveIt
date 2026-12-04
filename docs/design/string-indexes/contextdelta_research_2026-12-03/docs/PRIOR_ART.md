# Prior-art and source audit

Audit date: December 3, 2026, in the user's America/Los_Angeles time zone.
Repositories and primary publications were read through GitHub and web access.
This is a bounded literature review, not a historical-priority certificate.

## Repository observations

Durable7 was inspected at commit
`6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.

- [Contextual-rank proposal](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/contextual-rank-sequence-2026-07-25.md),
  blob `55220a73e840bffd9de21289b8291d5318ded809`.
  Its lifted summary has outgoing state and event count for each incoming
  state. It establishes the most direct starting point for this design.
- [Python implementation](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/contextual_rank_sequence.py),
  blob `e57899b522d92a183fe376df2449c29581203ce1`.
  `_ContextualSummary` stores `count`, `next_states`, and `event_counts`.
  The inspected API does not include a cross-version output-disagreement
  matrix or prepared mismatch view.
- [Durable7 catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md)
  documents the broader collection family and the distinction between
  semantic persistence and complexity guarantees.

The [ProveIt design index](https://github.com/VladimirReshetnikov/ProveIt/blob/cbb387758f53609d2eacd9caac2e8d222bb13683/docs/design/README.md)
was read at blob `184b2122d1429522cf1a598d6f776be763b2c2aa`; observed repository
commit `cbb387758f53609d2eacd9caac2e8d222bb13683`. The reviewed index includes
affine merges, distribution comparisons, contextual and transformed sequence
designs, and many algebraic indexes. These were considered when selecting a
distinct question. No entry in the inspected index describes the complete
ContextDelta interface. This statement concerns that snapshot and index; it
does not assert exhaustive absence from every file or later commit.

## Primary publications

| Source | Established contribution relevant here | Difference from ContextDelta |
|---|---|---|
| [Driscoll, Sarnak, Sleator, Tarjan: Making Data Structures Persistent (1989)](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf) | General persistence techniques | Persistence itself is not new |
| [Hinze, Paterson: Finger Trees (2006)](https://www.staff.city.ac.uk/~ross/papers/FingerTree.html) | Persistent monoid-measured sequences and search | The proposed comparison is an additional pair-state query interface |
| [Frandsen, Miltersen, Skyum: Dynamic Word Problems (1993 report)](https://tidsskrift.dk/daimipb/article/view/6755) | Dynamic finite-monoid products and prefixes | Storing transition products is established |
| [Amarilli, Jachiet, Paperman: Dynamic Membership for Regular Languages (ICALP 2021)](https://doi.org/10.4230/LIPIcs.ICALP.2021.116) | Generic and algebraically refined dynamic membership bounds | Its generic word-RAM update bound is already sublogarithmic; no update-optimality claim is made here |
| [Mohri: Weighted Finite-State Transducer Algorithms (2004 manuscript)](https://cs.nyu.edu/~mohri/pub/fla.pdf) | Weighted transducers and product/composition constructions | The pair-state algebra is an established construction |
| [Filliâtre, Conchon: Type-Safe Modular Hash-Consing (2006)](https://usr.lmf.cnrs.fr/~jcf/publis/hash-consing2.pdf) | Exact maximal sharing of immutable terms | Canonical interning is credited, not claimed as new |
| [Liljenzin: Confluently Persistent Sets and Maps (2013)](https://arxiv.org/abs/1301.3388) | Canonical persistent trees, equal-subtree skipping, change-sensitive set operations | Here an equal source block can have nonzero contextual output discrepancy |
| [Wagner, Graham: General Incremental Lexical Analysis (revised 1999 manuscript)](https://harmonia.cs.berkeley.edu/papers/twagner-lexing.pdf) | Persistent lexical state/dependency reuse for a richer lexer model | ContextDelta answers compressed positional impact queries for synchronous finite machines |
| [Hansson, Hugo: A Generator of Incremental Divide-and-Conquer Lexers (2015 thesis)](https://hdl.handle.net/20.500.12380/219083) | Finger-tree incremental lexing with logarithmic updates | Logarithmic incremental annotation is not first achieved by this delivery |
| [Dartois, Héam, Jecker, Vescovo: Hamming Distance Between Finite Transducers (MFCS 2026)](https://doi.org/10.4230/LIPIcs.MFCS.2026.47) | Comparing transducers over all possible inputs | The stored-version problem here concerns two particular source words |

## Search scope and novelty assessment

Searches used combinations of persistent sequences, contextual rank/select,
dynamic finite automata, transducer Hamming distance, state-pair summaries,
incremental lexing, hash-consing, canonical tree differencing, and changed
annotation reporting. The closest primary documents above were inspected.
Independent mathematical reviews checked the canonicality proof, semantic
source-distance bound, and navigable view; a separate implementation review
identified and prompted fixes to public handle validation and machine
immutability.

The defensible originality statement is a **proposed new synthesis and ADT**:
canonical fully persistent source versions, same-source pair-state output
discrepancy summaries, comparisons bounded by semantic source Hamming distance,
and compressed mismatch rank/select/interval reporting. We found no exact
matching published interface in this search. Earlier or differently named
instances may exist.

The proved asymptotic comparison is with explicitly specified literal replay
and eager one-word-per-position annotation storage. It is not a universal
lower bound, a claim of a best-known update exponent, or a claim to supersede
general incremental lexers. In particular, the two-state benchmark can also
be handled by an index specialized to parity. The generic finite-machine
construction and its exact query contract are the contribution evaluated here.
