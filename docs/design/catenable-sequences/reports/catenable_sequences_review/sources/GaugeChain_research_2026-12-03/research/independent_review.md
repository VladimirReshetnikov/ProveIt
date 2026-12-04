# Independent design and prior-art review: GaugeChain

Review scope: algebra, persistence obligations, repository overlap, and test planning.
The repository comparison is pinned to ProveIt commit
`c37de182ae20350dabf76c87b55deb6bc39e5d48`, not to an earlier moving snapshot.

## Core algebra

For a sequence A_1,...,A_n, define
T_H(A)_i = H(i-1)^(-1) A_i H(i).
The product is H(0)^(-1)(A_1 ... A_n)H(n). No inverse of A_i is used.

If T_H is followed by T_K, the combined tag is H K, in that order:
K(i-1)^(-1)H(i-1)^(-1) = (H(i-1)K(i-1))^(-1).
The final implementation must not reverse this order.

For a right child beginning after a prefix of length ell, the tag is
shift_ell(H)(t)=H(t+ell). Applying H to both children without this shift is wrong.

Define the tag family by upper-unitriangular m x m polynomial matrices and
deg H_ij <= r(j-i) for i<j. This family is closed under multiplication:
a summand H_ik K_kj has degree at most r(k-i)+r(j-k)=r(j-i).
It is closed under inverse because H=I+N and
H^(-1)=I-N+N^2-...+(-N)^(m-1).
Every matrix entry in every summand obeys the same weighted bound.
Translation t -> t+c preserves degrees. No division is required.

The number of stored coefficients above the diagonal is exactly
C(m,r)=sum_{d=1}^{m-1}(m-d)(rd+1)
      =r*m*(m-1)*(m+1)/6 + m*(m-1)/2.
This is independent of sequence length and the number of updates.
Implementation may store a constant number of such tags per node.

For m=3 the tags have off-diagonal polynomials a=H_12, c=H_23
of degree at most r and b=H_13 of degree at most 2r. Multiplication has
b_new=b+b'+a*c'. This is a concrete noncommutative example and a useful test.
A construction using only m=2 shear tags would fail to exercise order bugs.

## Complexity obligations

The O(1) and O(log n) claims are algebraic-time claims for fixed m,r and
constant-cost ring operations. With variable m,r, all bounds must expose
matrix/polynomial arithmetic overhead. Exact unbounded integers do not
have constant-cost arithmetic.

A balanced binary sequence tree may store length, height, aggregate matrix,
two child pointers, and one lazy gauge tag. Whole-range application needs
only tag composition and endpoint correction. Split, join, insert, delete,
replace, proper-range action, indexed access and range product can therefore
have O(log n) structural work if ordinary AVL split/join are implemented
with their standard bounds. The implementation should count nodes/operations,
not use wall time alone as evidence for an asymptotic theorem.

Path copying is sufficient for full persistence provided no reachable node,
tag coefficient array, or matrix is mutated. Self-concatenation is legal:
the resulting object may be a DAG. A query must not force both copies
through a shared mutable tag. Logical length, rather than distinct-node count,
governs the height argument.

Historical tags are interpreted at application time. Splitting or inserting
later does not retroactively reindex already transformed matrix values.
A newly applied tag uses the current sequence's local positions.
The eager oracle should model this literally, never by reusing a tag history.

If O(1) global actions create wrapper stacks, queries can become proportional
to update history. Fixed-size composition at the root is required.
If a split peels a tag by rebuilding an entire subtree, the logarithmic bound
is lost. Propagate only one level and copy boundedly many nodes per level.

## Reversal scope

Plain reversal of matrix factors does not preserve the telescoping action
and should be excluded unless separately supported by a stronger summary.

An optional compatible operation is anti-adjoint reversal:
R(A)_i = A_(n+1-i)^dagger, with A^dagger=J A^T J and J antidiagonal.
The transformed tag is K(t)=(H(n-t)^dagger)^(-1).
This involution preserves upper triangularity and the weighted-degree bounds.
Ordinary transpose sends upper to lower triangular tags and therefore does not
preserve the selected family. The core implementation may omit reversal.

## Repository overlap and limits of the novelty claim

1. APFT:
   docs/design/catenable-sequences/acted_persistent_finger_tree/paper/apft_paper.tex

   Its algebra explicitly requires the same-tag homomorphism
   a.(m1 op m2) = (a.m1) op (a.m2) and a position-independent element action.
   Its conclusion lists position-dependent actions as future work.
   GaugeChain instead uses shifted tags on right children and telescoping
   boundary corrections. It is not a direct instance of that stated algebra.

2. FrameDeque:
   docs/design/catenable-sequences/FrameDeque_research/paper/pcd_paper.tex

   It treats x_i <- A x_i+p(i), constant A, positional moments, and
   finite-dimensional coordinate functions. Its operation-scope paragraph
   explicitly excludes arbitrary position-dependent multipliers A(i),
   because composition can increase degree. Its deque also does not supply
   logarithmic arbitrary split/index/middle edit.

   Weighted-degree unitriangular tags address this degree-closure issue for a
   concrete restricted but noncommutative family. The claim must not imply
   arbitrary polynomial GL(m) curves are supported.

3. BoundaryPatch:
   docs/design/persistent-collections/BoundaryPatch_research_2026-12-03/paper/paper.tex

   This concerns fixed-reference arrays, literal paints, restoration, aligned
   copying and exact dirty-run reporting. It does not supply matrix gauge actions.

4. The updated pinned catalog also includes DirectSparseDeque, CanopyBridge,
   CohortCut, and PrefixFold. They do not describe this matrix-chain interface.
   Earlier absence-based recommendations about weighted samples or bitvector
   coarsening are stale and should not be used.

The gauge telescope is established mathematics, as are balanced persistent
trees, polynomial lazy updates and unipotent matrix groups. The plausible
contribution is the exact combined data structure contract: closed,
position-dependent noncommutative gauge tags, application-time rebasing,
singular-factor matrix products, and fully persistent sequence surgery.

Do not assert that all existing lazy trees are unable to support gauge actions.
If a fixed-coordinate segment summary is augmented with its endpoints, then
P -> H(left)^(-1) P H(right) is compatible with concatenation of adjacent
intervals. Standard lazy propagation can be augmented accordingly.
The proposed refinement concerns a concrete closed tag algebra and its
integration with changing local coordinates under split and concatenation.

No historical-priority claim is established by this targeted literature search.
An honest asymptotic comparison is against ordinary unaugmented product trees
or explicitly eager factor-rewriting interfaces; it is not a lower bound for
all possible data structures for gauge changes.

## Primary sources inspected

- Hinze and Paterson, Finger trees: a simple general-purpose data structure,
  Journal of Functional Programming 16(2), 197-217 (2006).
  https://www.staff.city.ac.uk/~ross/papers/FingerTree.html
  The author page also contains corrections concerning forcing suspended
  computation when maintaining measurements.

- AtCoder Library, Lazy Segtree documentation.
  https://atcoder.github.io/ac-library/master/document_en/lazysegtree.html
  Gives identity, composition closure, and the endomorphism law required by
  its standard uniform-action interface. Explicitly multiplies operation
  bounds by the cost of the algebraic oracles.

- Ulrich Schollwoeck, The density-matrix renormalization group in the age of
  matrix product states, Annals of Physics 326, 96-192 (2011);
  arXiv:1008.3477.
  https://arxiv.org/abs/1008.3477
  Author PDF:
  https://homepages.physik.uni-muenchen.de/~Schollwoeck/annals.pdf
  Relevant for established gauge freedom and cancellation in matrix products,
  not for this persistent data structure's complexity.

- Laaksonen, Guide to Competitive Programming, segment-tree polynomial updates:
  https://www.inf.u-szeged.hu/~siket/Competitive_Programming.pdf
  Relevant as prior art for positional polynomial tags.

## Independent validation

The standalone script tests/independent_validation.py passed all seven tests.
It uses independent dense matrix multiplication, inverse by the finite nilpotent
sum, and direct per-leaf tag evaluation. It retains and rechecks old versions
after structural operations, including overlapping reuse and self-concatenation.
The run checked 432 algebra cases, 1,260 newly produced random versions,
6,808 retained versions, 35,463 range queries, 600 consecutive whole-chain
actions, and a shared DAG of logical length 2^20. It reported zero failures
and zero errors. The suite was rerun after the Horner-shift implementation
refinement; exact counts and run details are recorded in
artifacts/independent_validation_results.json and artifacts/validation_summary.json.
These are verification observations,
not proofs of asymptotic complexity.

Required cases:
- noncommuting m=3 tags in both orders;
- singular factors;
- empty and singleton sequences and empty updates;
- root product unchanged while interior factors change, using H(0)=H(n)=I;
- overlapping interval actions and actions after split/concat/splice;
- insertions/deletions after prior actions (application-time semantics);
- bounded coefficient storage after long action histories;
- all point and range-product queries against the eager oracle.



## Implementation inspection after the successful run

The code is a leaf-oriented deterministic AVL rope. All node and gauge records
are frozen dataclasses, and all matrix/coefficient payloads are tuples. The
Context has mutable instrumentation only. Applying a nontrivial gauge allocates
one replacement root and composes the old/new tags into a single bounded tag.
There are no action-wrapper chains. A leaf is updated directly without retaining
a tag. Exposing tagged children applies the parent tag to the left root and
its length-shift to the right root; at most two roots are copied.

Join follows a height-difference spine and performs constant-size local AVL
rebalancing. Split uses the standard recursive split-and-join algorithm.
Each gauge-aware primitive adds bounded algebraic work to a classical tree
primitive, so standard AVL join/split bounds apply. Range actions use two splits,
one root action, and two joins. They do not loop over the selected factors.

Read-only range queries combine node.lazy before the inherited later tag,
and shift the resulting tag for right children. They allocate no rope nodes,
but may create temporary matrices/gauges and use O(log n) recursion space.
Do not describe them as constant-auxiliary-space queries.

No implementation changes were made by the independent reviewer.
