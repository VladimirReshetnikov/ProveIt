# BoundaryPatch: independent proof review

## Verdict

The fixed-baseline construction is correct. A constant number of persistent AVL splits,
joins, and endpoint repairs yields deterministic worst-case O(log(n+1)) time and fresh
nodes per nontrivial interval update, independent of the number of imported boundaries.
This relies on actual join-based AVL operations, not per-key insertion or flattening.

The important restrictions are a fixed baseline, aligned copy, constant-cost atomic
symbol operations, and a pre-resolved baseline-specific descriptor for constant-time
whole-array paint. A different baseline cannot be adopted with O(1) preprocessing.

## Definitions and update proof

Coordinates are 0,...,n-1. Let d_i = [X_i != B_i]. For n>0 store b=d_0 and
F={i: 1<=i<n and d_(i-1) xor d_i=1}. Then

    d_i = b xor (|F intersect [1,i]| mod 2).

For a literal c define

    T_c = {i: 1<=i<n and ([B_(i-1)=c] xor [B_i=c])=1}.

For paint [l,r), l<r, the new internal boundary set is exactly T_c intersect (l,r).
Delete old boundaries at l and r as well as the strict interior, preserve old
boundaries <l and >r, graft the strict template interior, and then insert:

* l, if l>0 and old d_(l-1) xor [B_l != c] is 1;
* r, if r<n and [B_(r-1) != c] xor old d_r is 1.

If l=0 the new initial bit is [B_0 != c]; otherwise it is unchanged.
An empty update returns the original version without endpoint reads.

Reset uses an empty interior and new interior endpoint bits 0. Aligned source copy
uses the source boundary set intersect (l,r), with source d_l and source d_(r-1)
for the new interior endpoint bits. All outer bits are from the old target.

The value tree must perform the same paint/reset/copy. A fixed-coordinate persistent
segment tree works: an aligned source subtree can be shared directly when wholly
covered, and only the two interval boundary paths need expansion. Uniform nodes may
be expanded in constant work per level. No chain of deferred copy descriptors is
needed or should be introduced.

## Sparse preprocessing

If B_(i-1)=B_i, edge i contributes no template boundaries. Otherwise it contributes
exactly one boundary to each of T_(B_(i-1)) and T_(B_i). Consequently

    sum_c |T_c| <= 2(n-1).

Scan coordinates in increasing order and append to the appropriate symbol's list;
each list is automatically sorted. Build all AVL trees in total O(n) time after
symbol resolution. Deterministic comparison-based symbol resolution costs
O(n log(sigma+1)); it is not generally linear. There are at most sigma<=n baseline
colors. A new raw literal is resolved in O(log(sigma+1)) time; every absent color uses
the empty boundary template and initial dirty bit 1. A descriptor can cache the
template root, baseline identity, and canonical baseline symbol ID (or absent flag).

An equality-only oracle does not itself provide deterministic O(n log n) interning.
Require ordered atomic symbols, pre-interned IDs, or explicitly state the hashing
expectation. Arbitrary-size strings also do not have unit-cost comparison by default.

## Alternating-sum augmentation

For sorted keys f_1<...<f_k, store k and

    A = f_1 - f_2 + f_3 - ... + (-1)^(k-1) f_k.

Concatenation is the associative monoid

    (k,A) * (j,C) = (k+j, A + (-1)^k C).

Thus rotations and node reconstruction update summaries in O(1). For a prefix
[0,p), take the summary of F intersect [1,p), let e=k mod 2, and compute

    dirty_rank(p) = b*p + (1-2*b)*(e*p - A).

The whole-array dirty mass uses the root summary, hence O(1). Prefix aggregation is
one search path, hence O(log(|F|+1)). Boundary p can also be included numerically
because its zero-length contribution cancels, but excluding it gives cleaner code.

For a subtree with inherited interval [a,z), entering dirty bit b, and all its
boundary keys strictly inside the interval, its dirty mass is

    mass(a,z,b,k,A) = b*(z-a) + (1-2*b)*((k mod 2)*z - A).

This formula avoids storing first/last coordinates in every node.

## One-descent select

To select zero-based dirty rank q, descend with interval [a,z) and entering bit b.
At node x with left child summary (k_L,A_L), calculate

    m = mass(a,x,b,k_L,A_L).

If q<m, recurse left with [a,x), b, q. Otherwise recurse right with

    [x,z), b xor ((k_L+1) mod 2), q-m.

At an empty subtree the entire interval is uniform. A valid select can reach this
base case only with b=1, and returns a+q. This is one AVL descent, not repeated
prefix queries, so it is O(log(|F|+1)), without an extra logarithm.

## Run reporting and run count

Scan sorted F once, starting from b and opening/closing intervals at flips; close
an open interval at n. For n>0, with k=|F| and e=k mod 2,

    r = (k + b + (b xor e))/2.

Thus k<=2r, while k>=2r-2. Whole-version maximal dirty-run enumeration costs
Theta(r+1), including the all-clean case. Creating an iterator can be O(1), but
the first in-order traversal step may build a logarithmic stack; the complete
enumeration still has the claimed bound. Restricted-range reporting should be
O(log n + r_range), not unqualified O(r_range).

## AVL splice complexity

The operation uses O(1) source/target splits at known integer cuts, O(1) ordered
concatenations, and at most two point insertions/deletions. Every tree has <=n-1
keys. Standard join-based AVL split is O(log n), with the costs of its nested joins
telescoping in height; ordered concat is also O(log n). Persistent path copying
allocates at most O(log n) new nodes across each operation. Updating the monoidal
summary changes only the constant cost per allocated node.

Primary reference: Blelloch, Ferizovic, Sun, Just Join for Parallel Ordered Sets,
SPAA 2016, Theorems 1-3. https://www.cs.cmu.edu/~blelloch/papers/BFS16.pdf
The split proof is explicitly O(log |T|); JOIN2 is logarithmic in the operands.

## Space

Static baseline, template roots, and all template nodes occupy O(n) words. One live
version has O(n) logical mask/value-tree storage in the worst case. Starting with
the baseline, u retained interval updates occupy O(n + u log(n+1)) total space,
plus O(u) version wrappers, under ordinary path copying and shared templates.
Whole resolved paint/reset/full aligned copy creates O(1) new structure. Importing
a large template subtree does not allocate its interior again.

Coordinates, counts, and alternating sums need O(log n) bits: because the sorted
alternating gaps are disjoint, |A|<=n. A standard word-RAM model suffices.
Destruction/reclamation costs are separate from the structural update bound.

## Adversarial examples and fair comparison boundaries

1. B alternates a,b. Painting all positions a changes a clean mask into Theta(n)
   alternating boundaries in O(1) with a resolved descriptor. A partial paint can
   import Theta(length) boundaries in O(log n). This is the strong sharing witness.

2. B=(a,b). Copy source position 0 to target position 1. Source dirty bit can be 0,
   yet destination dirty bit becomes 1. This disproves any unaligned-copy extension
   based only on transplanting/shifting source dirty masks.

3. B=(a), X=(b), Y=(c), b!=a and c!=a. X and Y have the same dirty mask but differ
   in actual values. Mask root identity is not a version-equality test.

4. Replacing B by the current version invalidates every literal template. Do not
   inherit Durable7's O(1) checkpoint claim; BoundaryPatch has one fixed baseline.

5. A conventional lazy range-assignment value tree already paints in O(log n).
   The contribution is the simultaneous exact dirty mask, O(log n) updates,
   linear aggregate literal templates, and output-optimal maximal dirty runs.
   Do not claim that arbitrary range paint itself was previously linear.

6. A standard dirty-count segment tree can prune uniform-clean/uniform-dirty
   subtrees, but conventional run discovery can visit Theta(r log(n/r)) nodes;
   one interior singleton already takes Theta(log n). This is a comparison to a
   specified traversal, not a lower bound for every existing structure.

7. Durable7 RunDeltaVector supports O(log n) point edits, O(1) checkpoint/rollback,
   Theta(r) dirty-run reporting, and O(log n) accept/revert of a known dirty run.
   It does not offer arbitrary literal range fills. Extending it by looping over
   L points costs O(L log n), but this is only a natural adapter baseline.

## Recommended meaningful tests

* Exhaust small arrays over a three-symbol alphabet, all intervals, all literals,
  all starting versions, and compare derivative/rank/select/runs to a plain model.
* Branch from the same predecessor repeatedly, importing alternating templates;
  verify old versions remain unchanged and allocation grows logarithmically.
* Copy masks and values from a source with a different AVL/segment-tree shape but
  the identical baseline; test empty, full, and endpoint-adjacent intervals.
* Distinguish absent literals sharing an all-dirty template but different values.
* Verify all AVL balance, key ordering, size, and alternating-sum invariants after
  large and tiny splice ratios, especially inserting huge template interiors into
  an empty or tiny mask.
* Measure allocated/visited nodes rather than relying on wall-clock timings.

No remaining mathematical gap was identified in the admitted fixed-baseline API.
