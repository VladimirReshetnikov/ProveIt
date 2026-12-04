# DriftTree: internal adversarial design review

This note records an internal adversarial review of the proposed design. It is
not independent external peer review, a formal proof-assistant verification, or
a certification of novelty. The paper's mathematical arguments and executable
checks remain the evidence for its claims. This audit initially covers the
design specification; the final manuscript review is recorded below when done.

## Scope of the design

For a fixed length `n >= 2`, an array is represented by its first value `a`, its
initial first difference `v`, and the second differences

`e[i] = x[i] - 2*x[i-1] + x[i-2]`, for `2 <= i < n`.

A fixed-shape, exactly interned binary tree stores the second differences.
Published versions are immutable; the shared interning arena is mutable
representation metadata. The advertised semantic comparison parameter is the
number of unequal second differences, not the number of changed coordinates,
number of edits, version depth, or number of connected dirty intervals.

## Assumptions that must be explicit

1. **Shared arena.** Exact equality by node identity requires comparable roots
   to belong to one canonical interning arena. Arrays may be built independently
   inside that arena. Comparing arbitrary foreign node IDs is invalid; importing
   a foreign array incurs a separate normalization cost.
2. **Exact interning.** Hash collisions must be resolved by equality of complete
   keys. Hash values alone do not certify equality. Expected time is distinct
   from probabilistic correctness: the data structure's answers are exact.
3. **Dictionary cost.** A usual resizing hash table supplies expected amortized
   insertion cost. The worst-case structural bounds do not, by themselves,
   imply worst-case update time for that implementation. A deterministic ordered
   interning table adds a factor `O(log M)` per intern attempt, where `M` is the
   arena size; a stronger dictionary may be assumed if stated explicitly.
4. **Arithmetic model.** Arithmetic, scalar equality, scalar hashing, and
   integer division must be charged in the chosen model. Unbounded exact
   integers or rationals do not have constant bit cost. Constant-time detection
   of an integer zero or sign crossing of an affine span requires division and
   floor/divisibility, not merely ordered-field arithmetic.
5. **Fixed length and aligned copying.** The simple tree-splice proof applies
   when a copied interval retains its coordinate positions. Arbitrary insertion,
   deletion, concatenation, or copying to a different offset is not established.
6. **Canonical summaries.** If identical nodes can be shared at different
   positions, moment summaries use local indices. Cached absolute-index moments
   would require absolute position in the interning key.
7. **Small arrays.** Empty arrays and arrays of length one need canonical
   normalization of irrelevant external fields, especially the unused slope.
8. **Arena memory.** Space accounting must include the interning arena and all
   retained nodes. The prototype must not imply reclamation it does not perform.

## Theorem dependency checklist

The following are the required proof obligations, in dependency order. The
status descriptions concern the design argument, not formal verification.

| Obligation | Required argument | Design review |
| --- | --- | --- |
| Reconstruction | Initial value, slope, and second differences determine every coordinate uniquely | Checked algebraically |
| Canonical nodes | Equal fixed-shape curvature blocks have the same ID, and equal IDs have equal contents | Checked, conditional on exact shared interning |
| Query moments | Point access uses moments of degrees 0 and 1; range sum also uses degree 2, equivalently captured by the local transfer summary | Checked; the implemented transfer summary also supports squared sums |
| Boundary locality | A restricted affine-index addition changes at most four second differences | Checked, including overlapping boundary positions |
| Aligned copying | Interior source curvature is reused; at most four boundary cells and two external fields are repaired | Checked; short intervals need deduplication |
| Frontier bound | Paths to `k` unequal curvature leaves visit `O(1 + k log(1+n/k))` nodes | Checked by counting occupied nodes at each level |
| Affine spans | Between consecutive unequal curvature positions, the value difference is affine in the index | Checked by the recurrence |
| Span statistics | Hamming, sign counts, dominance, L1, squared L2, and Linfinity reduce to constant-size formulas per span | Checked under the arithmetic assumptions |
| Bulk selection | `q` switches between a constant number of sources require only `O(q)` curvature repairs; parallel traversal reuses uniform subtrees | Checked at the algorithm-design level |
| Min/max | An affine difference induces at most a constant number of source choices per span | Checked |
| Three-way merge | On a common affine span, each of `B-A`, `C-A`, and `B-C` has at most one isolated zero unless identically zero | Checked; conflict policy must be explicit |
| Barycentric interpolation | Coefficients summing to one permit reuse of equal curvature subtrees | Checked; does not cover arbitrary addition |
| Persistence | Every published node/version remains immutable; branching does not invalidate previous versions | Checked at the design level; prototype tests still required |

## Corrected traps and counterexamples

### A mismatch interval is not an affine span

A difference can be nonzero at every coordinate and still have a nonzero second
difference at almost every coordinate. Thus one connected dirty interval does
not imply constant-time comparison. State the curvature parameter directly.

### Comparison and constructing a minimum have different zero-break costs

When the second-difference roots agree, the entire difference is affine, so a
comparison summary takes constant time. That affine function may cross zero.
Constructing the pointwise minimum can then require a source switch and a
logarithmic number of new tree nodes. The minimum/maximum construction bound
must retain the `k+1` term or state the number of source switches separately.

### Repeated range copies do not establish the sharp bulk bound

Calling an `O(log n)` range-copy routine independently for `q` output pieces only
establishes `O(q log n)`. The sharper bound requires a simultaneous traversal of
the source roots and the ordered switch/repair positions. Boundary coordinate
values likewise require a batched multipoint traversal, not `q` independent
point reads, when claiming the sharp bound.

### Range sums need quadratic curvature moments

For a prefix of length `r`, the coefficient of `e[j]` is
`(r-j)*(r-j+1)/2`. Therefore a range-sum cache needs moments through degree two.

### Affine-in-index is different from affine-in-value

The permitted drift `x[i] <- x[i] + alpha + beta*i` is not an arbitrary
transformation `x[i] <- alpha*x[i] + beta`. Scaling the entire array generally
changes all curvature values. A result for one operation must not be silently
stated for the other.

### Interpolation is not unrestricted addition

For `Z=(1-lambda)*A+lambda*B`, an equal curvature block remains unchanged, which
justifies direct reuse. For `A+B`, an equal block doubles and cannot be reused
by the same argument. The coefficient-sum-one condition is necessary for this
particular fast algorithm.

### Tree-frontier tightness is not a universal lower bound

There are placements of `k` differing leaves that make the stated traversal
visit `Theta(1+k log(n/k))` nodes. This is not a lower bound against all data
structures or all algorithms using additional summaries. For example, moments
can locate a promised single nonzero difference algebraically. The paper must
not call its comparison bound globally optimal without an additional proof.

## A useful scoped separation family

For `A[i]=i^2` and `B[i]=i^2+i+1`, every value differs and every first difference
differs by one, but all second differences coincide. Ordinary equal-subtree
pruning on canonical value trees or canonical first-difference trees visits
linearly many nodes, whereas DriftTree obtains the affine-drift certificate and
its comparison statistics in constant structural time.

The equation `B[i]=alpha*A[i]+beta` can hold at at most two distinct indices:
otherwise `(1-alpha)*i^2+i+(1-beta)` would have three roots. This also separates
index-affine drift from ordinary interval representations using only affine
functions of the stored value. These are representation-specific comparisons,
not lower bounds against every possible trend-aware representation.

## Prior art and novelty boundaries

The design combines established components. In particular:

- Olle Liljenzin, *Confluently Persistent Sets and Maps* (2013), already uses
  canonical hash-consed trees, equal-subtree skipping, conflict-detecting meld,
  and difference-sensitive merging. See <https://arxiv.org/abs/1301.3388> and
  <https://www.liljenzin.se/confluent/>.
- Jean-Christophe Filliatre and Sylvain Conchon, *Type-Safe Modular Hash-Consing*
  (ML 2006), gives the established maximal-sharing mechanism. See
  <https://usr.lmf.cnrs.fr/~jcf/publis/hash-consing2.pdf>.
- Kurt Mehlhorn, Rajeev Sundar, and Christian Uhrig, *Maintaining Dynamic
  Sequences under Equality Tests in Polylogarithmic Time* (Algorithmica 17,
  183-198, 1997), establishes efficient persistent sequence creation with
  constant-time exact equality. See
  <https://people.mpi-inf.mpg.de/~mehlhorn/ftp/mehlhorn-sundar-uhrig.pdf>.
- Helene Fargier, Pierre Marquis, and Nicolas Schmidt, *Semiring Labelled
  Decision Diagrams, Revisited: Canonicity and Spatial Efficiency Issues*
  (IJCAI 2013, 884-889), discusses canonical valued and affine decision
  diagrams. See <https://ijcai.org/proceedings/2013/136>.

Finite differences, persistence by path copying, moment summaries, exact
interning, and equal-subtree pruning are not claimed as inventions here.

The intended contribution is the particular array interface and its proved
combination of bounds: canonical second differences make semantic comparison
sensitive to affine drift, and the resulting spans support exact nonlinear
selection and three-way merging with boundary-local reconstruction. The
literature search did not establish a priority claim. The work should be
described as a proposed research synthesis, with explicit comparators and
limitations, pending external review.

## Manuscript review status

The main source `paper/drifttree.tex` has now received a complete internal
adversarial read. The key routines in `src/drifttree.py` were also inspected:
canonical constructors, local summaries, prefix and multipoint evaluation,
aligned copying, batch assembly, comparison certificates, affine blending,
sign splitting, and three-way merge. The companion literature and validation
includes were still being completed during this review; their bibliographic
details and reported test counts are separate from this mathematical audit.

The review checked the following points in the manuscript and implementation:

- The six-field local transfer summary has the required cross terms for sums
  of squares and composes correctly. It satisfies the moment requirements
  without storing absolute-index moments.
- The constant-time padding correction for non-power-of-two lengths is
  algebraically correct: the last real value is
  `a + (n-1)*v + (n-N)*R + T`, and the zero-curvature tail has slope `v+R`.
- `F_n(k)` is the comparison and barycentric-combination bound, while `G_n(k)`
  correctly retains the cost of source switches even when `k=0`.
- The selector proof refines affine spans at a constant number of order
  crossings or isolated equality positions for a fixed number of operands.
  The three-way merge refinement and its conflict counting are valid.
- The affine-in-value descriptor separation is explicitly scoped to its
  representation assumptions; the polynomial root argument is correct.
- The manuscript distinguishes semantic curvature-event spans from a minimum
  affine partition and from connected nonzero mismatch runs.

The following concrete issues were identified and corrected before this audit
status was completed:

1. **Batch implementation overhead.** Full-list binary searches at every
   assembled node and sorting of already ordered boundary data could add
   unwanted logarithmic factors. The revised code generates boundary
   neighborhoods by linear scans and restricts midpoint searches to inherited
   subranges. Their total cost is bounded by the same frontier expression:
   at one level, concavity bounds the sum of search costs by
   `a*log(1+q/a)` for `a` active subranges and `q` events. Summing levels yields
   `O(F_n(q))`.
2. **Input normalization.** The boundary-assembly lemma now assumes a coalesced
   partition; reading a redundant supplied partition is additionally charged
   its original length. The multipoint lemma now assumes distinct sorted
   coordinates and separately charges duplicate-input processing. The core
   `G_n(K)` selector theorem is unaffected because its generated list has
   `O(K+1)` entries.
3. **Merge policy.** The manuscript now matches the implementation's default
   use of the base value at conflict coordinates, with explicit left and right
   policies also available.
4. **Counters.** The implementation description now identifies aggregate
   source-node visits, constructor attempts, and created nodes, with resets
   separating operations. It no longer implies counters that the code lacks.
5. **Short lengths.** The union curvature bound now uses `max(0,n-2)`.

After those corrections, this review found no remaining mathematical blocker
in the stated core structural bounds. This statement is limited to the
arguments and implementation paths inspected; it is not a guarantee that every
possible defect has been excluded. Executable test results are supplied by the
artifact's separate validation run, and structural counting experiments do not
establish physical runtime or production competitiveness.

The explicit limitations remain: one shared arena, fixed coordinates, exact
scalar arithmetic, separately charged interning and bit costs, retained arena
memory, and a scoped research-synthesis novelty claim. Optional comparison-view
indexes and general fixed-arity selectors are mathematical extensions rather
than fully implemented APIs in the core. No formalization in Lean, Rocq, or
another proof assistant has been performed as part of this internal review.
