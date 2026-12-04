# PatchOrbit mathematical and claim audit

Date: 3 December 2026. Scope: `paper.tex` and `persistence.tex`, together
with the canonical-cut construction and an inspection of the mutable
implementation. This is an independent reasoning review within the
research task, not a proof-assistant formalization or external peer review.
The experiment-results section was still being finalized during this review;
the numerical experiments are covered by the separate implementation audit.

## Verdict

The main deterministic worst-case theorem is supported by the stated
reduction to a worst-case top-tree backend. The sparse kernel, constant
structural recourse, exact weighted navigation, and full-persistence
simulation are mathematically consistent under the word-RAM assumptions
given in the paper. I found no counterexample to the exact-expansion or
inactive-component arguments. The manuscript distinguishes the implemented
amortized mutable backend from the unimplemented worst-case and persistent
instantiations, and makes an appropriately qualified novelty claim.

The source ingredients remain substantial: static level ancestors,
virtual-tree/LCA compression, dynamic pointer following, top trees, and
persistence are not new. The proposed contribution is the maintained online
current-deviation kernel and its combination with this exact query interface.

## Main theorem checks

### 1. Canonical-cut preprocessing

Cutting one edge r -> s from the unique cycle of each baseline functional
component produces a rooted tree containing the entire original component.
Every remaining successor is the tree parent. The original baseline cycle
has length depth(s) + 1. Equation (basejump) correctly handles all of:

- a query stopping before or exactly at r;
- a residual zero after reducing modulo the cycle length;
- a positive residual, which first traverses r -> s;
- self-loops and a query starting on the cycle;
- large step counts represented in one machine word.

The constant-time static primitive is essential. The paper explicitly uses
a jump-pointer plus extended-ladder index and Euler RMQ, rather than
hiding an O(log n) binary-lifting loop in each dynamic query. Its
O(n log(n+2)) preprocessing budget suffices for these simple structures.

### 2. Sparse size bound

For a component with t >= 1 actual endpoint terminals, close these
terminals together with s under LCA and then add r. This gives at most
2t + 2 retained vertices. If T is the number of distinct actual terminals
and c the number of active baseline components, then T <= 2k and c <= T;
hence the total is at most 2T + 2c <= 8k. Query endpoints add at most four
retained vertices each by the same bound.

This is the correct counting argument. There can be 2k active baseline
components and 4k anchors, so an argument assuming at most 4k total
terminals-plus-anchors would be invalid. The manuscript uses the sharper
root-specific argument and avoids that error.

### 3. No hidden overlap or repeat

Each ordinary kernel arc goes from a retained vertex to its nearest
strict retained ancestor in the baseline cut tree. If two such paths met
in their interiors, their first meeting would be the LCA of their retained
sources and hence retained. If one path passed through another path's
retained source, nearest-ancestor adjacency would fail. Thus interiors
of distinct ordinary shortcuts are disjoint. Canonical r -> s arcs have
length one and no interior.

All changed sources are retained, so a shortcut interior contains no
overridden transition. All replacement targets are retained, so a changed
arc cannot enter an unrepresented shortcut interior. Consequently an
expanded kernel walk is exactly a current-function walk and no first
meeting or repeat is hidden.

A possibly subtle case is the first cycle entry for a query vertex in an
unchanged branch. Temporarily protecting the query vertex forces the LCA
where its baseline path joins a represented cycle path into the closure.
For an unchanged baseline cycle this is already enforced by the protected
anchor s. For a cycle formed by rewiring, all relevant new entry endpoints
are protected replacement targets. The first cycle-entry vertex therefore
really is a kernel vertex, as required by the orbit-profile answer.

### 4. Inactive baseline components are safe to omit

An ordinary baseline transition never leaves its baseline weak component.
A current transition can enter a different baseline component only through
an override, and every override target has a terminal reference. That target
activates its destination baseline component. Therefore a walk starting at
a retained vertex cannot unexpectedly enter a wholly omitted component.

If the query itself starts in an inactive component, the temporary query
reference activates that component and its two anchors. This uses only
constant kernel insertions, even if the original component is large.
There is no need to scan or index a zero-terminal component dynamically.
This also handles cases where a former active component becomes inactive
after the final incoming override is removed.

### 5. Online insertion and deletion

For absent x, the deepest LCA with a retained vertex is attained by its
retained DFS predecessor or successor. If that LCA w is absent, the LCA
closure invariant implies that all retained vertices below w lie beneath
one topmost retained vertex z. The first retained preorder successor of w
is z. Inserting w splits exactly the virtual edge above z; inserting x
then adds a leaf unless x = w. At most two vertices are created.

Removing a final terminal role either keeps a branching LCA, suppresses
one unary vertex, or removes a leaf and possibly its newly unary parent.
Suppression leaves the next parent's degree unchanged, so an unbounded
cascade cannot occur. An unprotected vertex cannot be the target of an
override; thus arbitrary indegree does not cause an unbounded number of
current arcs to change during suppression.

The manuscript correctly keeps potential baseline parents separate from
actual outgoing overrides. Splitting a virtual edge out of a changed
source updates its baseline parent for future restoration without changing
the active overridden arc. Reference multiplicities and the ordering
'protect new target; replace edge; release old target' avoid dangling
targets, including self-overrides and shared targets.

### 6. Weighted functional-graph formulas

The current functional decomposition is separate from the baseline cut
trees. Remove one current cycle arc R -> S of weight e. Root distances
d(.) in the remaining directed tree give:

- cycle length e + d(S);
- cycle entry LCA(x,S);
- transient length d(x) - d(LCA(x,S));
- the two first-hit cases stated in the manuscript;
- weighted iteration by one path selection before R, or one cycle reduction
  and at most one path selection afterward.

Testing whether y is an ancestor of x before testing whether y lies on the
cycle is necessary and is done correctly. It avoids returning a time with
an extra lap. An interior positive integer offset can only belong to an
unchanged shortcut, since a changed arc has weight one. Constant-time
baseline jumping therefore decodes it exactly.

The edge-update algorithm has constant dynamic-tree recourse. On cutting
u from its represented parent, an omitted cycle edge crossing that cut is
promoted to a tree edge, leaving u as the root of an acyclic component.
The new outgoing edge either closes a cycle or links that component into
another one. Temporary sinks are allowed while an edge is absent.

### 7. Worst-case and amortized boundaries

The main instantaneous-k worst-case claim uses an established deterministic
worst-case top-tree realization. Root markers, path sums, LCA and weighted
selection are standard constant-size cluster augmentations or interfaces.
A splay backend is insufficient to prove that worst-case claim.

The implemented variant is described more conservatively by aggregate
O(Q log(K+2)) graph work for peak support K. Queries perform real local
insertions/deletions and retain the resulting splay representation; they do
not restore an old physical snapshot and replay unpaid amortization.
The code splays the node found by weighted selection, which is important
to the amortized argument.

## Full persistence audit

The independent theoretical simulation is valid:

1. Begin with a worst-case O(log(k+2))-access mutable machine on O(k+1)
   live records, not the splay implementation.
2. Encode every mutable field at a logical address in one persistent
   balanced dictionary. Back-pointers and cyclic logical references are
   ordinary word values, resolved through the selected version root.
3. A simulated read or write costs O(log(k+2)); a modifying access allocates
   that many persistent map nodes. The complete operation therefore costs
   O(log^2(k+2)) worst-case time and fresh words.
4. Forking copies a constant-sized version handle. Query writes are made
   against a temporary root and discarded; no mutable state leaks into an
   older version.

All mutable metadata must be inside this simulation, including secondary
indexes, root markers and allocation counters. The subsection states that
requirement. It also states word/address assumptions and separates the
O(k) live logical state of one version from aggregate retained physical
storage. A generic compiler is credited as such rather than claimed novel.

### Storage-accounting clarification made in this audit

I changed the definition of U in `persistence.tex`: it now counts **all
executed version-producing edits**, including intermediate version roots
that are later discarded. The physical-storage sum can safely be charged
to those edits. Counting only currently retained edit roots could undercount
physical nodes inherited through discarded intermediate roots. This is an
accounting clarification; the per-operation bounds are unchanged.

## Resolved implementation and presentation issues

- Historical Python-set tombstones could make retrieving the sole child
  depend on former degree. The implementation now uses `ChildList` with
  an explicit head; first-child access no longer scans hash slots.
- Python dictionaries can retain peak allocator capacity, and their lookup
  costs are not deterministic worst-case bounds. The manuscript now states
  these prototype limitations and reports logical live records separately
  from interpreter-resident bytes. The theorem uses balanced dictionaries
  and direct intrusive-list handles.
- Main worst-case, implemented amortized, and theoretical persistent
  guarantees are clearly separated in both the abstract and a bounds table.
- The explicit small example checks out: override 3 -> 9 on the descending
  chain gives Orbit(11) = (2,7,9), Jump(11,10) = 8, and Hit(11,4) = 7.
- The strict asymptotic comparison is correctly restricted: polylogarithmic
  support gives O(log log n), while k = n^0.01 still has the same
  Theta(log n) logarithmic order as the ordinary ambient-size bound.

## Source and novelty boundaries

The manuscript credits the correct direct baseline (Demaine--Pinsker--
Schneider), the worst-case dynamic-tree source (Alstrup et al.), the static
level-ancestor construction (Bender--Farach-Colton), compressed-path prior
art (Anderson--Blelloch--Tangwongsan), Sacha's explicitly offline
functional-graph contraction precedent, and the repository's fixed-topology
PatchForest/PatchFold designs. It does not claim to have invented virtual
trees, contraction, function decomposition, top trees, or persistence.

The claim of a new online combination remains a research-priority claim,
not something proved by the algorithmic analysis. The paper explicitly
qualifies its finite literature search and does not assert an unrestricted
dynamic-pointer-following breakthrough or a sparse-parameter lower bound.
The fixed baseline and its full preprocessing cost are visible in the
comparison. These boundaries are appropriate.

## Minor optional clarifications

No additional mathematical repair appears necessary. Two brief wording
clarifications could make the standalone exposition still easier to audit:

- State explicitly that initialization starts at f = f0 (an arbitrary initial
  patch set can instead be installed by successive assignments).
- In the backend edge-removal paragraph, say 'if the old omitted arc exists'
  when discussing intermediate acyclic components. The code and surrounding
  discussion already support this case; the main displayed algorithm
  describes the usual cyclic starting state.

These are clarity suggestions, not unresolved counterexamples. The
worst-case top-tree adapter and persistent variant remain unimplemented,
as the manuscript states; the mathematical audit does not substitute for
engineering or validation of those variants.
