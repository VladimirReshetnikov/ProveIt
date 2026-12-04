# Independent theory and interface review

Reviewed on December 3, 2026. This is a mathematical and source-code review,
not a Lean/Rocq formalization, peer review, or a certification of publication
priority.

## Conclusion

I found no blocking mathematical defect in the stated SeparatorPatch
construction under its explicit model. The paper gives a defensible
sparse-scenario tradeoff, with the following boundaries:

* The allowed directed graph and its supplied tree decomposition are fixed.
  Assignments may activate, deactivate, or reweight only predeclared arcs.
* Weights are nonnegative or positive infinity. The graph template is
  loop-free and has no parallel allowed arcs.
* The cost model counts exact additions, comparisons, and address-word
  operations. It is not a constant-bit-cost assertion for arbitrary
  rational numbers.
* General-tree logarithmic operations rely on the cited deterministic
  worst-case top-tree interface. The supplied general-tree validation code
  is not that implementation. The persistent path specialization is the
  implemented logarithmic data structure.
* The claimed improvement concerns current deviations from a shared
  baseline and includes increased shared preprocessing. It does not
  dominate every shortest-path tradeoff or every deviation density.

The review covered `paper/paper.tex`, `paper/introduction.tex`,
`paper/construction.tex`, `paper/persistence.tex`, and `paper/path.tex`,
together with `code/path_index.py` and `code/algebra.py`. The general-tree
validator's test author separately confirmed that the two negative controls
described below are implemented and pass. This review does not certify
future changes to the validator or claim that its static-oracle/backend
coverage goes beyond the artifact's own implementation statement.

## The algebra and graph reduction

### Port expansion

Giving each vertex occurrence in a bag a separate port is correct. The
running-intersection axiom connects the occurrences of one original vertex
by zero arcs along a tree. Original walks lift to port walks with the same
weight; port walks project back. This also prevents accidental identification
of internal vertices of pieces that are supposed to meet only at a bag.

### Complete boundary closure

The exact-elimination argument is valid for directed nonnegative networks,
including zero cycles and unreachable pairs. A walk may alternate between
pieces arbitrarily many times; its excursions can each be replaced by
their local boundary distance, and every finite summary arc can be
expanded back.

The full four-block linkage is essential. In the reviewed counterexample,
one piece contains `x -> a` and `b -> c`, and the other contains `a -> b`
and `c -> y`, all with zero weight. The union has distance zero from x to y,
but a single cross-block tropical multiplication returns infinity.
Keeping LL, LR, RL, and RR and closing the union resolves the problem.
The artifact includes this as an explicit negative control.

Gluing compatible linkage tables and eliminating the common interface is
associative. Both parenthesizations compute the same boundary distances in
the same union network. Padding with isolated dummy ports is harmless.
Reversing the presentation of a linkage exchanges the endpoint blocks on
both matrix axes; it does not transpose the distance relation or reverse
the original directed arcs.

### Restricted baseline messages

The postorder child-side messages are computed inside their own components.
This restriction is necessary. Global baseline bag distances might leave
the component and traverse an arc changed in the scenario, so they cannot
replace these messages. A corresponding negative-control test is present
in the general-tree validator.

Each downward factor includes its upper bag's owned arcs and off-path
child components, but excludes the lower bag's owned arcs. Consequently
the bridge `J(u,c) star F(c,v)` excludes both live endpoints. Local live
tables, bridge interiors, and their attached clean branches account for
the entire graph without omitting or duplicating an owned arc.

## Static centroid oracle audit

The construction in `construction.tex` is a valid constant-product static
oracle and does not hide an online logarithm of N.

1. Every centroid level traverses disjoint current components. Storing the
   two ordered endpoint-to-centroid products for every vertex therefore
   takes O(N log(N+2)) tables and compositions in total.
2. Let c be the LCA of x and y in the centroid tree. The endpoints lie in
   different components after deleting c, or one equals c. Hence c lies
   on their unique original-tree path.
3. For an ancestor-descendant request x <= y in the original rooted tree,
   c lies between them. Thus the two stored products are subwords of the
   desired downward factor word and have exactly its clean-strip meaning.
4. Tables are accessible by the depth of c in the centroid tree. Constant
   time centroid-tree LCA follows from the stated Euler-tour RMQ index.
5. Reverse traversals exchange boundary port order, without reversing arc
   directions. Prefix/suffix products are computed by ordered composition,
   never by division or inverse.
6. Products precomputed on other, nonmonotone paths need only be valid
   algebraic linkage products. The proof uses their graph-strip semantics
   only for the final monotone ancestor fragments.

The RMQ implementation uses the idempotence of minimum, which is
appropriate for RMQ. The linkage products themselves use no idempotence.

## Live-support locality and contraction

Marking all dirty bags and the root, then closing under LCA, yields at most
2k+1 retained nodes before temporary terminal pins. Every added unmarked
node has two marked descendant directions. Pinning two terminals changes
this by only a constant.

The entry/exit-event predecessor rule finds the deepest retained ancestor
of a newly marked node. The three insertion cases change at most two nodes
and constantly many edges. When a mark disappears, only deleting a leaf
can make its parent newly suppressible; suppression preserves the
grandparent's child count. There is no unbounded cleanup cascade.

Pendant edges give every local matrix a single edge owner. A top-tree
cluster has at most two boundary skeleton nodes, hence at most 2b ports.
A join closes on at most 3b ports, using O(b^3) arithmetic and O(b^2)
output entries. Root marking is a representation invariant and does not
require keeping the root externally exposed during a terminal query.
Exposing the two terminal home bags therefore suffices.

The classical top-tree theorem supplies O(log(k+2)) structural work and
joins/splits for every local dynamic-tree operation. A constant number of
these operations per public edit or query gives the mutable bound.
An amortized splay structure would not justify the stated per-branch
worst-case guarantee; the paper expressly selects the worst-case backend.

## Persistent complexity audit

The live-record simulation is a direct, valid construction. Each retained
version has an immutable AVL map from logical addresses to immutable
constant-field records. Structural pointers are logical addresses, so
cycles and unbounded incoming references do not require pointer repair.
Deletion removes the current binding and does not accumulate tombstones.

For L=log(K+2), the mutable operation has O(L) structural accesses,
O(b^3 L) direct numeric work, and O(b^2 L) new numeric payload cells.
Resolving structural accesses through the persistent AVL contributes
O(L^2). It does not multiply the numeric b^3 term, because matrix entries
are direct accesses to flat immutable payloads. The resulting time and
allocation bounds are therefore respectively:

    O(b^3 L + L^2)
    O(b^2 L + L^2).

The global fresh-address allocator requires address words large enough
for the execution, as specified in the model. Its numerical high-water
mark does not affect the live dictionary's search height. Numerical
payloads contain values rather than references to discarded input tables,
so the reachable state of one version is O((k+1)b^2), even though total
retained history may be much larger.

Storing the owned weights of a dirty bag as one flat immutable payload is
important. It avoids making b^2 separate persistent dictionary accesses
when rebuilding a local matrix. A raw weight edit costs O(b^2), which is
subsumed by the closure cost.

Queries start private simulations and discard their working roots after
reading the answer. No historical version is modified, and no amortized
potential is borrowed from other branches.

## Persistent path implementation audit

The augmented immutable AVL contains only dirty bags. Each cached product
includes the baseline gaps between its subtree's dirty factors. A rebuild
uses constantly many baseline sparse-table queries and linkage
compositions. AVL rotations therefore preserve both the semantic invariant
and O(b^3 log(k+2)) worst-case edit work.

The range query consumes fully included cached subtrees and explores only
the two interval boundary paths. It does not enumerate all dirty bags in
the requested interval.

Terminal queries correctly add the prefix's RR block and the suffix's LL
block to the middle linkage, then close. This permits excursions outside
the interval between the terminal home bags. The same-bag case is also
correct. The dummy final bag ensures that the final real bag's owned arcs
are not omitted. The implementation handles directed queries in both
orders by choosing the appropriate matrix entry, without reversing arcs.

### Executable paper example

The first draft used `index.assign`, whereas the implemented API provides
`index.set_weight`. This was reported and corrected in the paper. After
the correction, I extracted the Python listing directly from
`paper/path.tex` and executed it verbatim with `code` on `PYTHONPATH`.
All five assertions passed:

* baseline distance 12;
* modified-arc branch distance 9;
* independent deletion branch distance infinity;
* restoration removes the final deviation;
* restored distance 12.

No source-code or manuscript edits were made by this reviewer; the author
applied the API correction.

## Prior work and priority assessment

The direct published comparison is Gudmundsson and Sha, ISAAC 2023,
Theorem 22: a supplied bounded-width decomposition yields
O(b^3 log N) exact distance queries and arc-weight updates, with linear
shared preprocessing at fixed width. SeparatorPatch pays logarithmically
more shared preprocessing to replace the graph-size logarithm by current
deviation support, with a further persistence term on general trees.

The following primary sources were inspected during the review:

1. Joachim Gudmundsson and Yuan Sha, *Shortest Beer Path Queries in
   Digraphs with Bounded Treewidth*, ISAAC 2023.
   DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2023.35
   PDF: https://drops.dagstuhl.de/storage/00lipics/lipics-vol283-isaac2023/LIPIcs.ISAAC.2023.35/LIPIcs.ISAAC.2023.35.pdf
   Theorem 22 is the direct update/query comparator. Separator absorption
   and complete distance cliques are established techniques.
2. Stephen Alstrup, Jacob Holm, Kristian de Lichtenberg, and Mikkel Thorup,
   *Maintaining Information in Fully Dynamic Trees with Top Trees*,
   ACM Transactions on Algorithms 1(2), 243--264, 2005.
   DOI: https://doi.org/10.1145/1103963.1103966
   Author/teaching copy: https://www.cs.uoi.gr/~loukas/courses/grad/Data_Structures_and_Algorithms/papers/p243-alstrup.pdf
   Theorem 2.1 supplies the dynamic contraction interface.
3. David Eppstein and Denis Kurz, *K-Best Solutions of MSO Problems on
   Tree-Decomposable Graphs*, IPEC 2017.
   DOI: https://doi.org/10.4230/LIPIcs.IPEC.2017.16
   PDF: https://drops.dagstuhl.de/storage/00lipics/lipics-vol089-ipec2017/LIPIcs.IPEC.2017.16/LIPIcs.IPEC.2017.16.pdf
   Pages 2 and 4 and Section 4 explicitly use fully persistent dynamic
   bounded-treewidth graph optimization, with shortest simple paths among
   the applications. Their path copying and graph-size logarithmic
   branching costs precede this work. They do not establish the present
   current-deviation parameter or polynomial width bound.
4. Tuukka Korhonen, *Dynamic Treewidth in Logarithmic Time*, arXiv:2504.02790.
   https://arxiv.org/abs/2504.02790
   This broader topology-changing setting maintains a decomposition with
   2^{O(w)} log n amortized updates. It is a different contract from a
   fixed-template, baseline-relative, fully persistent distance index.
5. ProveIt's Sparse Tree Inference, PatchForest, DeviationForest, and
   AnchorForest designs. Their current-support virtual trees, static path
   summaries, gap-product path specialization, and persistent memory
   simulation are explicitly reused and should remain credited.

The proposed contribution is the particular compilation and interface,
including polynomial-size directed closures, repeated-separator-crossing
correctness, current-support locality, arbitrary terminals, and branching
persistence. Targeted primary-literature searches did not find the same
combination, but this does not prove worldwide novelty. The paper's
qualified priority statement is appropriate.

## Remaining limitations and follow-up work

There is no unresolved counterexample from this audit. The following are
scope limits or further work, not established capabilities:

* Implement and independently test the deterministic worst-case top-tree
  backend before advertising general-tree logarithmic runtime in software.
* A Lean/Rocq formalization would add a stronger correctness check than the
  present proof review and executable tests.
* Path reporting, negative weights/cycles, arbitrary new template arcs,
  decomposition updates, and merges of arbitrary scenarios need additional
  algorithms and proofs.
* Publication-level novelty review remains necessary. The current report
  makes a specific comparison, not a global lower-bound or priority claim.
* Large width can dominate the benefit through cubic closure work and
  quadratic tables. The paper correctly identifies fixed/small width and
  sparse scenarios as the intended regime.
