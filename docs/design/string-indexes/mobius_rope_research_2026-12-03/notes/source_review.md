# Source review and scope of the contribution

Review date: December 3, 2026. This note records the repository comparisons
used in the research, the boundary of the novelty claim, and the distinction
between the proven construction and its executable implementations.

## 1. Repository snapshots

| Repository | Inspected commit | Principal entry points |
|---|---|---|
| Durable7 | `6ca5902dba08d1b8eab5892274f8fcdf875ca73c` | [README](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/README.md), [data-structure catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/data-structure-catalog.md), [frontier catalog](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/frontier-structure-catalog.md) |
| ProveIt | `ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60` | [design index](https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/README.md), [Affine Tracks manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/string-indexes/affine_tracks/affine_tracks.tex) |

The ProveIt catalog and the additional design archives were reviewed in
parallel with the Durable7 proposals. This project makes no claim about
changes made after these snapshots.

## 2. What Durable7 already provides

Durable7 is a substantial collection library, not merely a collection of
research sketches. Its catalog describes persistent maps, sequences,
priority queues, intervals, authenticated collections, and specialized
version-aware indexes across nine languages. Several features that might
look like new directions are already explicit in its designs.

### Persistent ropes and range actions

The normative range-action contract is
[`src/Python/docs/range-update-sequence.md`](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/docs/range-update-sequence.md).
Related source files are
[`range_update_sequence.py`](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/range_update_sequence.py)
and [`rope.py`](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/Python/src/durable7/finger_tree/rope.py).

The range-update sequence already uses path copying, constant-size
composable lazy tags, and cached summaries. A whole-sequence action costs
constant time; a proper interval action, split, join, and positional edit
cost logarithmic time. The present project does **not** claim to improve
these update bounds, invent lazy propagation, or invent a persistent rope.
Its coordinate tree uses this established approach.

The new query is whether one *unknown projectivity* explains every aligned
pair in two tracks, and where that explanation first fails. A coordinate
rope with lazy tags does not acquire this query merely by storing the
coordinates and pending actions. The invariant-code index supplies the
additional information.

### Other existing specialized indexes

| Durable7 proposal | Existing capability | Difference from this project |
|---|---|---|
| [Contextual Rank Sequence](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/contextual-rank-sequence-2026-07-25.md) | Finite-state event rank/select using summaries for every incoming automaton state | The projective encoder has a constant number of stored points but an unbounded field-valued state space. It is not an all-states finite transition table. |
| [Persistent Monotone-Action Heap](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-monotone-action-heap-2026-07-29.md) | Constant-time whole-heap normalized monotone actions while preserving heap operations | Our sequence keeps its supplied order and compares shapes; it is not a priority queue and does not improve heap bounds. |
| [Ancestral Slice Queue](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/ancestral-slice-queue-2026-07-25.md) and [Bilateral Ancestral Deque](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/bilateral-ancestral-deque-2026-07-25.md) | Very fast restricted sequence operations through a shared incremental ancestor service | Our interface includes unrelated concatenation, arbitrary splicing, and interval actions, which are outside those restricted algebras. We make no better endpoint/indexing claim. |
| [Persistent Delta Map](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-delta-map-2026-07-25.md) and [Persistent Run-Delta Vector](https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-run-delta-vector-2026-07-29.md) | Exact checkpoint-relative net changes and changed runs | Two projectively equivalent tracks may differ at every coordinate. Shape equality is different from coordinate-wise checkpoint change enumeration. |

These are functional distinctions, not claims that the projective structure
dominates all the listed collections. They solve different abstract data
types and retain their own advantages.

## 3. The closest prior repository design: Affine Tracks

The most important comparison is ProveIt's
[`docs/design/string-indexes/affine_tracks/affine_tracks.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/ddb1723a2ab4317ff2fa8bebdb4c9888a2130e60/docs/design/string-indexes/affine_tracks/affine_tracks.tex),
whose inspected blob is `eac5b4cea54e9081242b65214935341d4b8c035c`.

That manuscript already gives exact matching under an unknown invertible
affine map, a recent-basis canonical code, a bounded number of changes at a
join, persistent dynamic-string integration, constant-time frozen LCE,
aligned piece partitions, and bounded-outlier registration. Its future
questions explicitly include projective transformations, where a separate
homogeneous scale may occur at each position.

Accordingly, the correct relationship is an extension of that program to
the projective line. It would be inaccurate to describe exact affine
matching, the use of a changing frame, sparse join repair in general, or
the high-level dynamic-string reduction as first introduced here.

The new algebraic ingredient developed here is a complete code for
`PGL_2(F)` acting on `P^1(F)`, including infinity, repetitions, and tracks
with fewer than three distinct values. The encoder keeps the three most
recent distinct points. A repeated point records its cache rank. An
unseen point before a full frame emits `NEW`; a later unseen point records
its normalized cross ratio. On a join, only the first appearances of the
right operand's first three distinct values can change.
More precisely, if `r(X)=min(3, number of distinct values in X)`, then the
exact number of changed tokens is `r(A)+r(B)-r(AB)`. Only `NEW` tokens can
change, and the number of new discoveries after the left operand is
`r(AB)-r(A)`. The exhaustive seam checks also verify this identity.

This is more general than an affine transformation of a scalar coordinate:
a non-affine Möbius transformation can have a pole and send a finite point
to infinity. It is also more restricted than arbitrary projective geometry:
the construction is for `P^1`, not for general point configurations in a
projective plane or higher-dimensional projective space.

## 4. The defensible asymptotic comparison

The baseline used for the explicit improvement is exact frame fitting
followed by pointwise verification on aligned intervals of length `m`.
Such a scan takes `Theta(m)` time on successful long matches, counting
constant-cost field operations. A raw-coordinate rope can perform this
scan while retaining cheap edits. Fixed-first-frame canonical coordinates
also support a one-off comparison, but an early frame edit can alter
linearly many stored coordinates.

The projective code changes this tradeoff:

- With the published exact dynamic-string backend, whole-version
  projective equality and LCP use constant-time string queries; arbitrary
  slice queries and supported edits use logarithmically many field/word
  operations, with the backend's probabilistic runtime guarantee.
- After frozen preprocessing, arbitrary-offset projective LCE is
  deterministic and constant time. The implemented adapter uses at most
  three ordinary LCE calls and three exceptional comparisons, independent
  of the matching interval's length.
- Interval projectivities can change every raw point while leaving the
  isolated interval's complete code unchanged. Only its boundaries need
  repair after reinsertion.

The linear scan is a specified comparison algorithm, **not** a lower bound
for every possible projective-matching data structure. This review does
not establish historical priority over all geometric pattern-matching,
invariant-indexing, or dynamic-string literature. In particular, cross
ratios and projective frame normalization are classical, and a negative
search is not a proof of novelty. The concrete result is the proved
degeneracy-safe encoding, its three-symbol join theorem, and the resulting
data-structure interface.

There is a further finite-field qualification. If the field has a fixed
constant cardinality, its projective group is a constant-size set. Keeping
an ordinary string index for every group-transformed track, and trying
every group element in a query, already gives the same asymptotics as a
function of track length alone. For `F_p` that approach uses
`p(p^2-1)` transformations. The present construction is uniform in the
field: its cache size, token length, and join recourse do not grow with
`p`, and the algebra also applies over infinite fields. Word-sized fields
whose cardinality grows with the history, or the exact algebraic model,
therefore express the contribution more accurately than a constant-field
claim considered only as a function of `n`.

The comparison also excludes approximate equality and unspecified
floating-point tolerances. Correspondences follow the supplied order;
the query does not discover an arbitrary permutation matching two point
sets. A bounded-outlier extension discards aligned pairs rather than
solving unrestricted geometric correspondence search.

## 5. Published infrastructure and implementation boundary

[Gawrychowski, Karczmarz, Kociumaka, Lacki, and Sankowski, *Optimal Dynamic
Strings*](https://arxiv.org/abs/1511.02612) provides the ordinary string
collection used by the dynamic theorem. Its split/concatenation updates
are logarithmic with high probability, and whole-string comparisons and
LCP are constant-time queries. The paper here inherits the backend's
runtime and operation-sequence conditions; it does not reprove or
reimplement that machinery. Persistent-version terminology is standard;
see [Driscoll, Sarnak, Sleator, and Tarjan, *Making Data Structures
Persistent*](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf).

Three separate implementation statements must be kept distinct:

1. `projective.py` is an exact semantic reference over the rationals and
   prime fields. Its encoder and direct witness/LCP routines are linear
   scans.
2. `rope.py` realizes immutable AVL coordinate and token trees, logarithmic
   sparse-repair edits, lazy projectivities, and reversal. Its supplied
   `TokenBackend` compares exact tokens by iteration. Whole-version LCP
   therefore takes `O(log(n+2) + ell)` time for a matching prefix of length
   `ell`, except for its constant-time identical-root fast path. It does
   **not** realize the theoretical constant-time dynamic LCP bound.
3. `static_index.py` implements its claimed fast query algorithm: exact
   token ranking, suffix sorting, LCP construction, and a blocked
   constant-time range-minimum structure. No random fingerprints are used.

For a static collection with `n` points and `t` track handles, the retained
metadata and separator tape occupy `O(n+t)` words. Writing this as `O(n)`
requires nonempty tracks, `t=O(n)`, or a convention that already includes
handle metadata in the input size.

The unit-cost algebraic bounds require field operations and represented
symbols to fit the stated model. Exact rational numerators and denominators
can grow, so the executable's rational running time is not a constant-bit
cost realization. Likewise, a retained version history is not bounded in
space solely by the length of its newest version. Dynamic space and word
size must account for the operation history and maximum expanded lengths.

Coordinate reads in the prototype push lazy tags by constructing temporary
immutable nodes; they are not allocation-free. This affects allocation
constants, not logical persistence or the stated logarithmic field-operation
bound for a point read.

## 6. Independent implementation review

The independent review checked AVL join/split reconstruction, orientation
tags, projectivity/reversal commutation, first/last-distinct summaries,
contextual seam repair, and preservation of retained versions.

One real persistence defect was found and fixed before packaging: an
unmodified caller-owned list of matrix coefficients could initially be
stored as a lazy tag. Mutating that list later changed a retained version.
The implementation now normalizes matrices to immutable canonical tuples
before storing them, and the caller-mutation regression passes.

A targeted sharing test repeatedly self-concatenated a seven-point period,
producing a logical track of 7,340,032 points while retaining its 21 build
versions. It then checked 132 short slices after lazy projectivity and
reversal against independent flat oracles, and sampled old-version point
reads. Values, codes, and AVL invariants agreed. This is implementation
evidence for the paths exercised, not a replacement for the asymptotic
proof.

The separate algebra tests exhaustively compare the code's equivalence
classes with the complete projective groups of small finite fields. They
also test arbitrary incoming cache states, so the join theorem is checked
against contexts beyond the particular concatenations generated by the
rope test. Full reproduction commands and recorded results are included
elsewhere in the archive.
