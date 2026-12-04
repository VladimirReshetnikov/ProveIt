# CanopyBridge: mathematical and implementation review

This review covers the operation contract, central proofs, and the complete reference implementation in `src/canopybridge.py`. It found no correctness defect in the reviewed construction. It is a source and mathematical review, not proof-assistant verification. Executable validation is documented separately in [correctness_audit.md](correctness_audit.md) and in the package's tests and recorded results. The detailed proof is in [proof_notes.md](proof_notes.md); attribution and comparison scope are in [SOURCE_AUDIT.md](SOURCE_AUDIT.md).

## 1. Reviewed contract

The geometry is one fixed rooted tree with nonnegative edge lengths. Versions contain nonnegative local vertex weights. Every retained version can be queried, assigned a new weight at one vertex, scaled over a rooted subtree, or scaled globally. Each edit returns an independent version and preserves existing ones.

The main query normalizes two positive-total versions separately and returns their exact tree Wasserstein-1 cost. With normalization disabled, equal totals are required. A zero-total measure is a valid stored object, but cannot be normalized. Zero-length edges are allowed; they induce a pseudometric before zero-distance vertices are contracted.

The arithmetic-operation theorem is unconditional. The Python implementation uses exact `fractions.Fraction` arithmetic and rejects floating-point inputs. Rational bit complexity, allocation constants, and disposal of an arbitrarily large discarded history are separate from the abstract operation bounds.

## 2. Mathematical findings

### Update reduction

Heavy-first preorder makes each rooted subtree and each heavy chain contiguous. Assigning weight at a vertex adds its weight difference to the subtree masses of its ancestors. Scaling a rooted subtree by $s$ multiplies the masses inside it and adds $(s-1)M_u$ to proper ancestors, using the old mass $M_u$. Each ancestor path has logarithmically many chain intervals. A separate persistent local-weight tree makes the old vertex weight available without inspecting all of its children.

Thus a point assignment or subtree scaling takes $O(\log^2(n+1))$ arithmetic operations and new persistent cells in general. If $h$ is the maximum number of heavy chains on a root path, the sharper update bound is $O((h+1)\log(n+1))$. Forking and global scaling take constant time.

### Core and handle invariants

A handle denotes $aX+b$ over an immutable core $X$, with $a\ge0$. A whole-interval action composes into the handle while retaining the core pointer. Partial actions rebuild only boundary ancestors. This distinction is necessary: treating every changed tag as an unrelated core would lose the comparison bound.

Every additive primitive is contained in one heavy chain. Consequently a handle for an interval spanning multiple chains has zero additive bias, including inherited actions. The normalized difference of two views of a common mixed-chain core is therefore a scalar multiple of nonnegative values and is integrated from one cached weighted sum.

A valid subtree-mass sequence is nonincreasing along a heavy chain. If a common pure-chain core is exposed through a positive effective multiplier, its intrinsic values are therefore monotone. It is unsafe to require every stored core to be intrinsically monotone: compound subtree/ancestor updates can produce temporary nonmonotone cores, and a zero multiplier can render an old core irrelevant. The implementation checks a zero residual slope before making the monotonicity inference.

### Exact comparison

On a common core, the normalized difference has the form $cX+d$. On a pure-chain interval, either it is constant or it is monotone. Weakly equal endpoint signs let the query integrate the entire interval in constant time. Opposite strict signs require a single crossing search with constant work for the other child at each level. Unequal cores are compared recursively on aligned children.

The accumulated value is the classical tree transport formula

$$
\sum_{v\ne\mathrm{root}} \ell_v
\left|\frac{M_v(P)}{|P|}-\frac{M_v(Q)}{|Q|}\right|.
$$

This formula accounts correctly for mass at internal vertices and at the root. The root has zero incoming edge length but still contributes to each version's normalization.

### The sharper comparison bound

For any common ancestor, let $r$ count the primitive affine interval updates on the two paths to the queried versions. Full-tree scalar actions may be omitted: they introduce neither internal endpoints nor additive biases.

An unequal core must contain an update endpoint in its interior. Summing the number of affected nodes over segment-tree depths bounds the synchronized frontier by

$$O\!\left(1+r\log\left(1+\frac nr\right)\right).$$

The interval endpoints partition preorder into $O(r)$ cells. On each cell, both final versions are affine functions of the ancestor masses. If the residual intercept is zero, its sign is uniform by nonnegativity. Otherwise an additive primitive covered the entire cell, placing it inside one heavy chain; the residual has at most one strict sign transition there. Therefore only $O(r)$ disjoint terminal common-core blocks can need a crossing search. Concavity applied to their disjoint lengths bounds their total search cost by the same expression.

For $r=0$, use $O(1)$. For large $r$, traversing the finite skeleton and its disjoint terminal subtrees costs $O(n)$. The algorithm uses neither an edit log nor a common-ancestor search; those objects are analytical witnesses. Independently built roots remain comparable exactly in $O(n)$, but do not automatically acquire an edit-sensitive guarantee or canonical semantic identity.

## 3. Implementation inspection

The full implementation was checked for these consequential details:

| Mechanism | Finding |
|---|---|
| Tree validation and indexing | Iterative geometry construction handles deep trees; heavy-first preorder and chain IDs give the required intervals. |
| Subtree scale correction | Reads the old mass before updating and begins correction at the parent, excluding the scaled root. |
| Affine composition | Uses the correct composition order in both full updates and inherited child views. |
| Structural sharing | A full-cover action preserves the core object; propagating a tag does not rebuild an unchanged child core. |
| Mixed-chain bias | Nonzero additions to mixed intervals are rejected by an internal assertion. |
| Zero scales and regrowth | No tag inversion is required; assignments after zero scaling remain supported. |
| Shared-core integration | Handles zero slope first, then uses exact endpoints and cached weighted sums. |
| Unequal-core pruning | Uses disjoint value ranges, which certify a uniform sign. Merely testing endpoint differences of two unrelated monotone arrays would be insufficient. |
| Crossing recursion | Both children are called, but at most one can continue to contain a strict crossing; the other returns after constant work. |
| Exact identity | Core sharing uses object identity, without hash collisions or approximate equality. |
| Query allocation | Comparisons create temporary handle views, not persistent core nodes. |
| Total and flow conventions | Positive totals are required for normalized distance; unnormalized distance requires equal totals; `edge_flow` reports signed net flow rather than a materialized coupling. |

The cached weighted-depth sum satisfies

$$\sum_v w_v\,d(\mathrm{root},v)=\sum_{e}\ell_e M_e.$$

It supplies the branch-length normalization denominator for `weighted_unifrac` in constant additional time. This ratio is exposed separately from the raw transport distance. The separately named `flow_discrepancy` allows unequal totals and treats excess mass as absorbed at the root; it is not presented as balanced Wasserstein transport.

## 4. Validation and remaining limits

The independent tests compare answers against dense exact-arithmetic calculations that do not reuse the segment-tree implementation as their oracle. Coverage includes retained branches, zero scales, later regrowth, negative assignment deltas, internal-vertex masses, deep paths, stars, balanced and irregular trees, zero edge lengths, normalization, and unchanged historical versions. Structural work counters are used for reproducible scaling evidence.

Finite tests support implementation correctness on the tested instances. The asymptotic result rests on the proof above. The package does not claim a proof-assistant development, an exhaustive check of every finite tree, concurrency guarantees, or production workload validation.

Tree topology changes, signed local weights, arbitrary path scaling of local weights, and confluent grafting of distributions are outside the main contract. No universal optimality result or worldwide historical-priority claim is made. The demonstrated gain is exact comparison of related retained scenarios with the explicitly accounted update and storage costs.

