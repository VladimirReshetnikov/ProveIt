# Independent mechanism and proof audit

Date: 2026-12-03. Prepared by a separate review agent in the same research
session. This is a mathematical and implementation review, not a machine-checked
proof or an independent certification of literature novelty.

## Scope reviewed

The baseline is one fixed connected tree. A live version is an undirected
forest on the same vertices. Its support consists of deleted or relabelled
base edges and added nonbase edges. Exact restoration removes an override.
The parameter `k` is the current number of these deviations, rather than
the number of operations in its history.

The proposed fast theorem concerns connectivity and scalar monoid aggregates
along a unique path, with single-edge edits and full persistence. Component
counts follow separately by counting edges. General subtree aggregates or
diameter queries do not follow merely by retaining path aggregates: omitted
pendant branches would need their own summaries.

## Compression and local changes

1. The endpoints of every deviating edge, together with the fixed root,
   form the terminal set. Its closure under lowest common ancestors has at
   most twice as many vertices minus one.
2. Every modified base edge has both adjacent endpoints in that closure.
   It is therefore one explicit virtual edge; no modified base edge is
   hidden inside a longer compressed corridor.
3. Every omitted original vertex belongs to an intact base-tree region
   attached to the retained hull. All endpoints of nonbase edges are
   retained. Temporarily retaining query vertices therefore recovers their
   exact connectivity and path aggregate in the full live forest, including
   queries in branches absent from the previously retained hull.
4. If `x` is inserted, let `p` and `s` be its cyclic predecessor and successor
   in terminal Euler order. The deeper of `LCA(x,p)` and `LCA(x,s)` is the
   attachment of `x` to the old rooted hull. There are at most two new
   virtual vertices: this attachment and `x` itself. A new attachment lying
   inside an old corridor is found through the first virtual descendant in
   Euler order, whose old virtual parent is the other end of the corridor.
5. Removing a terminal either keeps it as a branching Steiner vertex,
   suppresses a unary vertex, or deletes a leaf and possibly suppresses its
   now-unary parent. No further ancestor can lose a child after that
   suppression. The fixed root is never removed.

These arguments handle high-degree original and virtual vertices. Inserting
a vertex that would be the lowest common ancestor of two pre-existing
terminal branches cannot force wholesale reparenting: it would already have
been present in the old closure.

## Transaction ordering required by the fast backend

When an edge deviation is newly introduced, activate its endpoints against
the **old** graph, then perform the active-edge and deviation-map edit. When
a deviation disappears, perform the edge edit first and deactivate its
terminal references afterward. When support membership is unchanged, the
endpoints are already explicit.

In particular, restoring a deleted base edge can create a cycle because
nonbase edges may now bridge its former components. It requires the same
connectivity precheck as any insertion. Rejecting an insertion must publish
no new version. When splitting a corridor, cut its old active edge before
linking its replacement edges. When suppressing a vertex, cut the old
pieces before linking the replacement corridor.

The transparent implementation constructs its active adjacency graph only
after its logical maps and terminal closure are both updated. Its internal
order is therefore safe, but that order should not be copied mechanically
into a backend that updates the active forest incrementally.

## Static noncommutative aggregates

Binary lifting by itself does not provide constant-time arbitrary path
products. One explicit solution uses a centroid decomposition. For each
vertex and centroid level, store the products toward and away from that
level's centroid. The centroid-tree lowest common ancestor `c` of query
vertices `u,v` lies on their original path, so the answer is

`up[u, depth(c)] * down[v, depth(c)]`.

There are `O(n log n)` stored products. Constant-time LCA on the centroid
tree gives constant-time queries. Two orientations are essential for a
noncommutative monoid; inverses and commutativity are unnecessary. A general
monoid may lack efficient equality, so canonical semantic cancellation
also needs an equality operation at the stated cost, or an explicit reset
API and a syntactic-support convention.

## Persistence and complexity

The dynamic-tree backend must have worst-case logarithmic time, including
`expose`, rather than a splay-based amortized bound. Repeating queries or
edits from an old version invalidates the usual single-history amortization.
The applicable primary reference is Alstrup, Holm, de Lichtenberg and Thorup,
*Maintaining Information in Fully Dynamic Trees with Top Trees*,
[Theorem 2.1 and Section 6.2](https://www.cs.uoi.gr/~loukas/courses/grad/Data_Structures_and_Algorithms/papers/p243-alstrup.pdf).
Section 6.3 separately discusses an amortized realization.

Simulating `O(log(k+2))` worst-case accesses to constant-size live records
through a persistent balanced dictionary adds one factor `log(k+2)`.
Deleted records must be removed from the current dictionary: retaining all
historical record IDs in every version would change the parameter from
current support to history size. Old versions may of course retain their
own records. Temporary query states are discarded; their scratch allocations
are separate from retained update space. Word bounds must accommodate vertex
and record IDs; arithmetic and label-comparison costs must be stated.

Outputting a whole path needs a separate accounting. Under a literal
record-dictionary simulation, visiting `r` skeleton edges can incur
`O(r log(k+2))` dictionary work before expanding their static corridors.
An output-linear reporting claim does not follow automatically from the
scalar-query theorem.

## Exact additional invariant

Let `d` be the number of deleted base edges and `a` the number of added
nonbase edges. Every valid version has

`component_count = 1 + d - a`, and hence `a <= d`.

For a virtual closure with `s` vertices, its active skeleton has exactly
`s - 1 - d + a` edges. Thus it has the same component count as the full
forest, a useful check that discarded regions have lost no components.

## Executed independent checks

From the archive root:

```sh
python3 tests/verify_virtual_locality.py --max-n 6 --output results/virtual_locality.json
python3 tests/verify_centroid_monoid.py --output results/centroid_monoid.json
```

The first enumerated all 1,442 labelled trees on one through six vertices,
43,615 root-containing terminal sets, and 107,885 insertions together with
their reverse deletions. The local algorithm was compared with an independent
all-pairs-LCA closure oracle. The observed maxima were two inserted vertices,
one removed and three inserted edges; reverse deletion removed at most two
vertices and three edges and inserted at most one edge.

The second compared 110,700 ordered vertex-pair queries on 200 seeded trees
with a direct path traversal. Labels were arbitrary 2-by-2 matrices modulo
101, independently assigned in the two directions, with singular matrices
allowed. Both checks passed. They are finite evidence for the mechanisms,
not proofs for all inputs.

The main integer reference implementation deliberately uses an explicit
compressed-graph scan and DFS rather than the worst-case dynamic-tree
backend. Its successful tests support semantic correctness and locality;
they do not measure or certify the theorem's `O(log^2(k+2))` latency.

## Final consistency review

The final paper explicitly treats candidate compressed graphs as multigraphs
with distinct edge identities. A new nonbase link parallel to an intact
corridor creates a detectable two-edge cycle; the edges must not coalesce.
Rejected edits use the original version's support in their complexity bound.
The README, claim-status document, paper, and validation receipt agree on
the distinction between the proved fast construction and the executable
reference backend. PatchForest's temporary exposure and persistence ideas,
and the 2022 dynamic-MSF paper's net-difference buffers, are credited.
