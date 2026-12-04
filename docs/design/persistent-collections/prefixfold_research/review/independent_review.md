# Independent mathematical and implementation review

This review covers the Python prefix-XOR specification and the C++ packed-key
zero-suffix specialization. It is a manual proof and code review supplemented by
executable oracle tests, not a machine-checked proof or a security certification.

## Outcome

No unresolved semantic defect was identified in the reviewed core operations.
The transformation composition, lazy Patricia exposure, insertion/deletion after
coarsening, and global branch-depth histogram agree with the proposed invariant.
The C++ implementation performs one packed-key comparison per membership/point
update and constant work per visited branch. The independent Python audit passed
127,064 version/structure checks, including every nonzero-offset transformation
of every three-bit set followed by every point insertion and deletion, and
12,000 operations in deeper mixed histories with forks to old versions.

Two implementation observations raised during review were addressed:

1. Python histogram instrumentation originally omitted join-spine and pop-min
   visits. Those visits are now included; a search-path-only bound is no longer
   presented as a count of all profile traversal.
2. C++ Patricia insertion originally recursed on trie height. It now records and
   rebuilds an explicit path, avoiding a native-stack limit proportional to a
   potentially very large bitvector width.

## Core invariant

Every exposed nonempty handle denotes a full binary Patricia tree: an internal
node's split is the first differing coordinate among its keys, its left and right
children have zero and one respectively at that coordinate, and child split
depths increase strictly. Every representative belongs to its semantic subtree.

For the Python action `T(k,c)(x) = (x & M(k)) XOR c`, composition is

`T(k2,c2) o T(k1,c1) = T(min(k1,k2), (c1 & M(k2)) XOR c2)`.

A split at `j < k` survives, with child order exchanged if `c[j] = 1`; a split at
`j >= k` and its whole subtree collapse to one transformed representative. This
establishes the exposed invariant after a bulk operation without descending into
the trie. The C++ cap representation implements the special case `c = 0` with
constant-size references to immutable packed keys.

### Blind descent followed by one comparison

Let `y` be the candidate reached by following the query bits of `x`, and let
`d = LCP(x,y)`. If the keys differ, `d` cannot equal a traversed split: the search
selected the branch containing `x` at every such split, while `y` lies in that
same branch. Splits less than `d` remain on the common search path. At the first
split greater than `d`, every key in the encountered subtree shares `y`'s bit at
`d`, so one new branch at `d` correctly separates the entire subtree from `x`.
The same argument applies to virtual leaves formed by caps. Only one full key
comparison is necessary, although C++ insertion makes a second branch walk to
place and rebuild the splice.

Deleting a present key removes its leaf and exactly its parent branch, then
splices in the sibling. All other split depths remain unchanged.

## Global histogram and exact cardinality

Let `H[j]` count visible internal nodes at split depth `j`. For a nonempty set,

`distinct_prefixes(k) = 1 + sum(H[j] for j < k)`.

This follows from the leaf/internal-node identity for a full binary tree after
cutting at `k`. Inserting a new key adds precisely one histogram occurrence at its
new split; deletion removes precisely the eliminated parent's occurrence. Hence
there is no need to update a histogram at each copied ancestor. Coarsening simply
removes depths greater than or equal to its cutoff. XOR does not alter the depth
histogram. The code's profile operations implement exactly these changes.

The identity is also the familiar adjacent-LCP identity for lexicographically
sorted keys. It is elementary and should not itself be promoted as a discovery.

## Why AVL cutoff takes logarithmic total work

`take_less` follows one root-to-leaf search path. At a retained node it joins an
unchanged left subtree `L`, the current key, and the truncated right result `R'`.
The original AVL balance gives `height(R') <= height(L) + 1`. Thus expensive join
work is bounded by a constant plus

`max(0, height(L) - height(R'))`.

The resulting tree has height at least `max(height(L), height(R'))`, so this gap
is bounded by the increase in the accumulated result height. These increases
telescope along the bottom-up retained joins to at most the original tree
height. Discarded search nodes add only one unit of work each. Therefore cutoff
cost and new profile allocation are `O(log(D+1))`, not `O(log^2(D+1))`, where `D`
is the number of entries in the profile being split.

For eager versions the profile is physically trimmed, so `D` refers to the
current visible set. A lazy view may retain a larger backing profile with `D0`
entries: its count/freeze costs are `O(log(D0+1))`, even if the effective cutoff
leaves only a few entries. This distinction is essential.

## Precision selection and budgets

For nonempty sets, the minimum prefix length reaching at least `t >= 2` distinct
keys is one plus the `(t-1)`-st smallest split depth, counting multiplicities.
For a budget `1 <= B < n`, the largest prefix length whose cardinality does not
exceed `B` is the `B`-th smallest split depth. Equal-depth multiplicities cause
jumps, so the result can contain strictly fewer than `B` keys. Empty sets permit
budget zero; nonempty sets cannot be mapped to the empty set by coarsening.

## Complexity and ownership boundaries

- With `q = ceil(b/w)` packed words, C++ membership costs `O(h+q)` and a point
  edit costs `O(h+q+log(D+1))`, plus raw-input construction when applicable.
  Copies of `Key` share the packed buffer and do not copy all `q` words.
- Python uses large-integer masks and XORs at each exposed node. Its word-model
  bounds apply when keys and tags fit in a RAM word. For arbitrary Python widths,
  a safe primitive-operation bound is `O((h+1)q+log(D+1))` for point edits; the
  additive packed-key bound belongs to C++, not this Python specification.
- The trie height is at most `min(b,n-1)` for a nonempty semantic tree; it need
  not be logarithmic in cardinality.
- Both managers retain historical trie allocation; the C++ arena also retains
  profile nodes and associated packed backing arrays for its lifetime. Logical
  shrinkage does not imply immediate physical reclamation.
- A structural compaction design could copy the visible trie into a fresh arena
  in linear visible-node work while sharing selected packed buffers. That
  operation is not implemented. C++ `materialize(LazyView)` only trims the
  profile and caches cardinality; it is not a reclamation operation.
- Set-algebra methods are explicitly reference fallbacks that enumerate one
  operand and perform point updates. They have no merge-optimal guarantee.
- No semantic constant-time equality guarantee is supplied. C++ `same_handle`
  tests handle identity, not extensional equality of arbitrary versions.
- Mutable instrumentation counters and mutable manager arenas are not a
  concurrent-update implementation. Cardinalities in C++ use 64-bit counters.

## Optimality and novelty scope

The constant-time lazy view operation is optimal as an operation that returns a
handle. A comparison-only prefix-count query on a profile with `D` occupied
depths has `D+1` distinct answers and requires `Omega(log(D+1))` comparisons in the
worst case. This is not an unrestricted word-RAM lower bound. Persistent
dictionaries with different interfaces can offer different lookup/update bounds.

The candidate contribution is the combination of exact noninjective bulk
updates, persistent future point updates, and a cheaply maintained split-depth
spectrum. Lazy views, path copying, Patricia tries, and the LCP identity are
established ideas. Targeted searches did not identify a direct match for this
complete API, but they do not establish priority over every prior publication.

Relevant primary anchors include:

- Morrison, *PATRICIA*, JACM 1968, DOI
  <https://doi.org/10.1145/321479.321481>.
- Okasaki and Gill, *Fast Mergeable Integer Maps*, 1998:
  <https://ku-fpg.github.io/papers/Okasaki-98-IntMap/>.
- Official `containers` source documents the Patricia `O(min(n,W))` bound:
  <https://downloads.haskell.org/~ghc/10.0.1-alpha2/docs/libraries/containers-0.8.1/src/Data.IntMap.Strict.html>.
- Gan et al., *XBDD: A Highly Optimized ROBDD with Per-Edge Variable-Flip Maps*,
  2026: <https://arxiv.org/abs/2609.36778>. This is especially relevant against
  an unqualified novelty claim for XOR-aware decision diagrams. PrefixFold's
  noninjective coarsening interface is the more distinctive proposed component.

## Reproduction

Run `python3 review/independent_python_audit.py` from the package root. Its report
is written beside the script as `independent_python_audit.json`. The package's
main Python and C++ suites provide broader API, boundary, budget, and sanitizer
coverage. The independent review does not replace those tests.

## Final paper audit

The complete `paper/prefixfold.tex` was subsequently checked against the current
implementations and recorded CSV/JSON results. The cut-count identity,
one-occurrence update lemma, lazy reference invariant, blind-search splice,
telescoping AVL cutoff proof, budget order statistics, transformation monoid,
comparison-model lower bound, raw-input probe lower bound, and `O(n+1)` key-view
enumeration claim are consistent with the reviewed code and stated models.
The numerical benchmark descriptions agree with the CSV data.

Two substantive presentation corrections identified during this audit were
applied: the history storage formula now refers to the packed C++ representation
and separately charges arbitrary-width Python integer tags/representatives; and
the benchmark description now accurately says that its eager result cardinality
is checked, while the main suites compare exact member sets. The revised formula
also charges lazy profile conversion against its backing profile size. The
abstract's depth-count bound handles the empty set, and the word model explicitly
includes a first-set-bit primitive.

No unresolved material mathematical or complexity-claim defect was found in the
final text reviewed. This conclusion remains a bounded manual review, not proof
of worldwide novelty, a machine-checked correctness certificate, or a guarantee
about allocator latency and production performance.
