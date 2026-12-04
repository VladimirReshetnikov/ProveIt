# PatchOrbit implementation audit

Access date: 3 December 2026 (America/Los_Angeles client date).

Reviewed `code/patchorbit.py`, `code/link_cut.py`, `code/ordered.py`, and
the final `code/child_list.py`, plus the independently developed static
baseline implementation. No unresolved correctness defect was found in
the reviewed core. This is a code/proof review supported by exact
differential tests, not a machine-checked formal verification.

## Local compression and recourse

- `_insert_terminal` considers neighbours in the current LCA-closed
  virtual-node order. `_neighbor` correctly rejects neighbours from a
  different baseline component. The deepest of the two LCAs locates the
  insertion point.
- If that LCA is absent, `_split_at` is valid: the first retained
  descendant in preorder is the unique virtual child under this absent
  branching point. Two distinct child branches would already force the
  LCA into the old closure.
- Insertion adds at most two vertices and retargets at most one surviving
  virtual child. The second vertex is a new LCA, if needed.
- `_prune` is written as a loop, but the invariant prevents a long
  cascade. It removes at most the released terminal and one newly unary
  LCA. Splicing the latter preserves its parent's number of children.
- Reference counts cover sources and replacement targets with
  multiplicity. This protects high-in-degree override destinations from
  removal. Cycle anchors stay protected until component deactivation.
- `_change_parent` refreshes an actual edge only through `_refresh_arc`,
  which correctly leaves a patched source's actual edge independent of
  its baseline virtual parent.
- Component deactivation removes only the two anchors (one for a
  self-loop), after all non-anchor terminals and unnecessary LCAs have
  been removed. No component scan occurs.
- The completed-state bound `live_nodes <= 8*support` is valid. If m is
  the number of distinct source/target terminals and c the number of
  active baseline components, LCA closure with root and cycle-head
  anchors has at most 2m+2c vertices. Since m<=2k and c<=m, this is <=8k.
  Temporary query arguments add a constant to that bound.
- The final implementation uses a linked child list. Its
  `first()` operation reads the head directly. The earlier use of
  `next(iter(a_set))` was removed because a Python set can retain a sparse
  table after many deletions, making the first-child operation depend on
  old capacity. The replacement closes that implementation-level gap in
  the live-support analysis.

## Link-cut and weighted functional graph

- `access` leaves detached preferred children with path-parent pointers,
  as required by the standard representation. `root` and weighted
  `ascend` both splay the node found by their tree search.
- In `ascend`, reverse inorder is the orbit from the starting vertex
  toward the represented root. Each node stores the weight of its
  outgoing parent edge; right-subtree totals therefore represent the
  first part of this reverse-inorder walk. The exact-boundary cases return
  the destination vertex. Interior points return an arc tail and a
  strictly smaller offset than the arc weight.
- A selection search is not left as an unsplayed potentially linear
  walk. Splaying its found node gives the usual amortized search charge.
  The weights determine the search path, but the splay access lemma can
  still use unit node weights.
- `set_arc` distinguishes an omitted cycle-closing edge at a represented
  root from a represented parent edge. After cutting a parent edge, it
  promotes the old omitted edge exactly when its destination is in the
  new component rooted at the cut vertex. This restores a forest with a
  missing outgoing edge only at the edited vertex.
- `orbit` uses LCA(start, closure_target) for the first cycle vertex.
  Tail length is the difference of root distances; period is closure-edge
  weight plus the closure target's root distance.
- `first_hit` correctly distinguishes a target on the initial ancestor
  path, a target reached after the omitted cycle edge, and an unreachable
  off-cycle branch.
- All compressed arc weights are positive. Zero weights would invalidate
  the weighted selection/cycle arithmetic contract and are rejected by
  assertions in the backend.

## Independent executable evidence

`code/test_weighted_kernel.py` follows raw positive-weighted successor
dictionaries until repetition. It uses no link-cut parent pointers,
auxiliary trees, or omitted-edge choices from the implementation. The
executed run covers:

- 5,000 random weighted edge replacements on graphs up to 97 vertices;
- 10,000 exact weighted pointer jumps, including 80-bit step counts;
- 10,000 exact tail/period/entry triples;
- 10,000 exact first-hit distances;
- isolated vertex removal/reintroduction and high incoming-degree cleanup.

All pass. The static module's separately recorded suite covers 3,585
graphs, including every function on up to five vertices, a 20,000-vertex
chain and a 4,097-cycle. It performs 208,778 ancestor checks, 519,989 jumps,
134,423 LCAs and 131,923 ancestry-predicate checks. End-to-end compression
validation is recorded separately in the package's test outputs.

## Guarantees and limitations

1. **Amortization:** this executable uses splay trees and is mutable.
   Its guarantee is amortized. The manuscript proves separate worst-case
   and fully persistent constructions; those backends are not implemented
   in this package.
2. **Current support versus peak support:** the manuscript assigns the
   splay realization O(Q log(K+2)) graph work over Q operations of peak
   live support K. It does not assert a pointwise sum of log(k_t+2) for
   this code. The separate worst-case top-tree theorem uses current k
   (or the larger before/after support for an edit).
3. **Python dictionaries:** most live-state tables use ordinary Python
   dictionaries. Child access uses the linked list described above.
   The deterministic theoretical construction can
   replace them by balanced maps, adding O(log k) to a constant number of
   outer lookups; link-cut rotations operate on direct node pointers.
   This does not add a factor inside each rotation. The Python runtime
   itself is not a certified deterministic RAM implementation.
4. **Deletion precondition:** `FunctionalKernel.remove_node` requires a
   truly isolated vertex. Its local auxiliary-pointer assertions alone do
   not detect nonpreferred incoming tree children. The PatchOrbit outer
   caller satisfies the stronger precondition by terminal protection and
   child retargeting. The final code explicitly documents the precondition;
   no linear scan was introduced into normal deletion.
5. **Assertions:** core invariant checks use `assert`, so disabling
   assertions removes misuse diagnostics. Public invalid vertex/step
   inputs still raise exceptions. This is acceptable for a research
   implementation with documented internal interfaces.
6. **Online dependence on n:** no normal wrapper/backend method loops
   over baseline vertices. `check_invariants` is intentionally expensive
   and explicitly outside operation guarantees. Static preprocessing
   diagnostics likewise are not online queries.
7. **Bit complexity:** arithmetic on arbitrarily large Python step
   counts is exact but has nonconstant bit cost. RAM time assumes counts,
   labels, and path lengths fit a word with constant-time division and
   highest-set-bit operations.

No blocking fix remains. The final package documents the isolation
precondition, uses constant-work access to the first virtual child, and
separates the implemented amortized guarantee from the theoretical
worst-case and persistent guarantees.
