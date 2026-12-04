# Proof and implementation review

Review date: 3 December 2026.

The manuscript and implementation received separate AI-assisted proof,
prior-art, and differential-testing reviews. No blocking correctness issue
was found in the final manuscript under its stated assumptions. This is
neither independent human peer review nor formal machine verification.

## Exact invariant

Let `T` be the immutable baseline, `F` the current forest, and `k` the
number of edge records where they differ. Pin the root and both endpoints
of every such record. Maintain the exact LCA closure `A` of those pins in
`T`. Without temporary query pins, `|A| <= 4k+1`.

Two objects must remain distinct:

1. The virtual baseline tree, which retains the rooted geometry of `T`.
2. The edited kernel, which removes deleted baseline edges, changes labels,
   and adds present nonbaseline edges.

All LCA, preorder, and virtual-parent operations refer to the first object.
Every edited edge has retained endpoints. A changed baseline edge is always
a single original edge between retained vertices; it cannot be hidden
inside a compressed path. Every component after baseline cuts contains the
root or a retained child endpoint of a cut, so no current component is lost.

## Local insertion and deletion

For a new pin `x`, let `p` and `q` be its predecessor and successor in the
preorder of retained vertices. The deepest of `LCA(x,p)` and `LCA(x,q)` is
the deepest attachment point. The predecessor exists because the baseline
root is always retained. Rooted subtrees are preorder intervals, so an
interval containing `x` and an existing point contains an immediate neighbor
of `x`. This proves the neighbor rule without a search in an n-vertex tree.

If the attachment point is absent, all old retained descendants below it
lie in one branch, since `A` was LCA-closed. Thus insertion splits just one
old virtual edge and optionally attaches one new leaf. It adds at most two
vertices and replaces at most one edge by three.

On deletion, an unpinned vertex with at least two virtual children remains
a necessary branching LCA. A unary unpinned vertex is suppressed. A leaf is
removed and may leave its unpinned parent unary; that parent is suppressed
once. There is no further cascade, since suppressing a unary vertex preserves
its parent's child count. The remaining tree again has marked leaves and no
nonroot unmarked unary vertices, characterizing the exact minimal closure.

No operation scans a high-degree child list. An intrusive list and a cached
child count permit constant-time access to a sole child. This detail is
implemented in the prototype, including the high-degree star regression.

## Queries, cycle rejection, and restoration

Arbitrary original endpoints are pinned temporarily, queried, and unpinned.
The state does not retain old query endpoints. Permanent endpoint reference
counts prevent removing a vertex still needed by a different deviation.

Insertion is accepted only if it joins distinct components. In particular,
restoring a deleted baseline edge can be rejected after an extra link has
created an alternate route. The executable example demonstrates this case.
Rejected updates preserve the logical forest, although balanced-tree shapes
and counters may change.

In the splay prototype, cleanup reverses the semantic exposure operations
but retains splay rebalancing. Restoring old splay pointer arrangements could
repeatedly recharge the same amortized work and would invalidate the stated
history analysis.

## Generic ordered path oracle

In the centroid decomposition of `T`, store the ordered baseline products
`P(v,c)` and `P(c,v)` for each vertex and centroid ancestor. Let `c` be the
centroid-tree LCA of query vertices `u,v`. The original `u-v` path passes
through `c`: otherwise the centroid removal would leave both endpoints in
the same recursive component. Therefore the answer is `P(u,c) * P(c,v)`.

This construction requires O(n log n) total stored summaries and time and
one monoid operation per query after constant-time static LCA. It uses no
inverse, commutativity, or cancellation. The separate executable oracle was
tested with independent directional labels and singular noncommuting
matrices, rather than only with scalar sums.

## Component masses

For each retained vertex `a`, let its block be its baseline subtree minus
the baseline subtrees of its virtual children. These blocks partition all
original vertices and are connected. No changed edge is internal to a block.
If `W(a)` is the immutable baseline subtree weight, its mass is

    m(a) = W(a) - sum(W(c) for virtual children c).

The exact constant-work updates are:

| Structural operation | Mass change |
|---|---|
| Split `a-c` at `t` | `m(a) += W(c)-W(t)`; `m(t) = W(t)-W(c)` |
| Attach leaf `x` under `t` | `m(t) -= W(x)`; `m(x) = W(x)` |
| Suppress unary unpinned `x` between `a,c` | `m(a) += W(x)-W(c)` |
| Remove unpinned leaf `x` under `a` | `m(a) += W(x)` |

An edited kernel component's mass sum is exactly its original component's
weight. Sparse vertex-weight differences can be added at pinned vertices.
Subtraction requires an abelian group. The extension does not establish
arbitrary component minima or other noninvertible component aggregates.
Path-monoid products do not have this restriction.

The mass augmentation is proved and independently checked on finite cases;
it is not integrated into the supplied dynamic path-sum backend.

## Persistence

The persistent construction simulates the **worst-case** mutable algorithm
in a functional balanced address-to-record map. The map contains only the
current version's live mutable records; immutable baseline reads are direct.
O(log(k+2)) record accesses, each with O(log(k+2)) dictionary cost, give
O(log²(k+2)) worst-case time and allocation.

Queries may use and discard a temporary map because the simulated backend
does not require amortization credits. Deallocation removes a key, avoiding
a dictionary whose size is the number of historical allocations. Version
descriptors carry a fresh-address counter. Coinciding addresses on different
branches are resolved in their respective maps. Over U operations,
Omega(log(n+U+2))-bit words suffice up to constant factors.

The total-space statement includes retained handle objects and sums over
all performed modifying operations, including ancestors whose handles were
discarded. It does not mistakenly charge only the support of the final
retained version. The alternative whole-state-copy construction has O(k+1)
updates and O(log(k+2)) queries with the same worst-case backend.

The supplied `clone()` is an independent mutable copy of a sparse splay
state. It does not implement the persistent memory simulator. An arbitrary
copied splay state may carry an initial-potential term; amortization credits
are not transferred across clones.

## Executed evidence

The main implementation checks compare exact answers with a separate full
forest reference. They cover 40,000 randomized operations, 120,000 random
path/connectivity pairs, cycle rejection, restoration, adversarial shapes,
and independent clones. The independent structural checker imports no
implementation code and enumerates all 1,442 labelled trees on one through
six vertices, every root-containing marked subset, and every baseline cut
subset. It checks closure changes, represented components, and signed block
masses. The monoid oracle tests 120,683 all-pairs matrix queries on 63 trees.

The JSON files contain exact counts and seeds. These tests establish finite
evidence, not asymptotic complexity. The lemmas and backend guarantees supply
the general proof.

## Scope retained in the final claims

- Worst-case bounds belong to the top-tree construction. The executable
  dynamic backend uses splaying and has amortized bounds.
- Python dictionary and arbitrary-precision arithmetic costs apply to the
  prototype. Its shrinking policy avoids retaining historical table capacity
  but does not turn hashing into a deterministic worst-case dictionary.
- For a scenario begun empty, a conservative dynamic-work bound is
  O(q log(K+2)), where K is maximum simultaneous support in the history.
- A strict time improvement over the standard O(log n) guarantee occurs
  when log(k+2) = o(log n). Fixed-power support k = n^alpha does not give
  a strict asymptotic time improvement.
- Shared baseline preprocessing is charged separately. Arbitrary cyclic
  graphs, changing vertex universes, bulk path actions, and baseline rebasing
  are outside the proved public interface.
- The benchmark records both favorable and unfavorable measurements. It
  demonstrates independence from unchanged baseline subdivisions, not a
  general practical-speed advantage.
- Novelty remains bounded by the documented search. Classical components
  and the closest repository predecessor are explicitly credited.

