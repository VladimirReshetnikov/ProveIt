# CanopyBridge: supplementary proof notes

This supplement gives the mathematical operation contract, representation invariants, and comparison-complexity proof for CanopyBridge. It complements the paper and reference implementation. Arithmetic is exact and unit cost unless otherwise stated; scalar bit costs are additional. Source attribution and the scope of the contribution are documented in [SOURCE_AUDIT.md](SOURCE_AUDIT.md).

## 1. Contract and theorem

Fix a rooted tree T on n >= 1 named vertices. Each edge e has fixed nonnegative length ell_e. A version consists of nonnegative vertex weights w_v; its total is W = sum_v w_v. Zero-total versions may be stored, but probability comparisons require positive totals. The rooted subtree mass is M_v = sum_{u in subtree(v)} w_u. Set ell_root = 0, so the root can be included in every sum.

Supported edits on any retained version:

* assign one vertex a nonnegative weight;
* multiply every vertex weight in one rooted subtree by a nonnegative scalar;
* retain/fork a version, and multiply the whole version by a scalar.

The query chooses two retained positive-total versions at query time and returns exact tree Wasserstein-1 distance between their normalized distributions. It neither receives an edit log nor computes a common ancestor.

Choose once a heavy-light decomposition, with a maximum-subtree-size child designated heavy at each internal vertex. Visit heavy children first in a preorder. Every rooted subtree and every heavy chain is contiguous in this order. Write h for the maximum number of heavy-chain segments on a root-to-vertex path; h <= 1 + floor(log_2 n).

For q > 0 define g(n,q) = 1 + q log_2(1+n/q), and define g(n,0) = 1.

**Theorem.** There is a deterministic fully persistent exact-arithmetic representation with O(n) preprocessing and initial space. A point assignment takes O(h log(n+1)) time and fresh cells; a subtree scaling takes O((h+1) log(n+1)) time and cells. Forks, total reads, and whole-version scaling take O(1). Point weight reads and subtree mass reads take O(log(n+1)).

Suppose versions P and Q descend from any common ancestor through k supported edits in total. The ancestor is an analytical witness; its handle need not remain retained. If q is the number of primitive mass-array affine interval edits produced by those edits, their Wasserstein comparison takes O(g(n,q)) worst-case arithmetic/pointer operations. In particular q <= (h+1)k and the cost is O(g(n,(h+1)k)), hence O(1+k log^2(n+1)) and always O(n). A comparison uses O(log(n+1)) temporary stack records and allocates no persistent nodes. Arbitrary old branches are admissible; the cost does not depend on all other versions or their total age.

On paths and stars h = O(1), giving O(log n) edits and O(g(n,k)) comparisons. For worst-case trees h = O(log n), a single logical edit can be compared with its source in O(log^2 n), even if it changes a linear number of vertex probabilities or subtree masses.

Total retained space is O(n + H + sum_j (h+1)log(n+1)) for H retained version handles and published edits j, apart from scalar bit lengths and unreclaimed unreachable garbage. This crude historical sum is safe; finer actual allocation counts may be used.

## 2. Classical transport identity, with proof

For normalized probabilities p and q on the vertices, let D_v = p(subtree(v)) - q(subtree(v)). Then

    W_1^T(p,q) = sum_{v != root} ell_v |D_v|.

Every coupling must send net mass D_v across the edge from v to its parent; therefore its crossing mass is at least |D_v|. Each transported pair's distance is the sum of lengths of edges on its unique path, yielding the lower bound. Conversely, cancel supply and demand inside each child subtree, then pass only the net surplus or deficit through its parent edge. A bottom-up pairing construction leaves exactly |D_v| crossing mass on that edge. The root imbalance is zero because totals agree. This gives a feasible transport achieving the bound. The identity is classical, not part of the novelty claim.

For unnormalized versions with totals A,B > 0,

    D_v = M_v(P)/A - M_v(Q)/B.

The query problem is consequently a weighted absolute sum of two aligned historical subtree-mass arrays.

## 3. Editing subtree masses with chain-local shifts

Maintain a second ordinary persistent lazy weight tree in the same preorder, for local weight lookup and subtree scaling. This avoids subtracting the masses of all children of a high-degree vertex to recover its own weight. Its overhead is O(log n) per edit and O(n) initial storage.

For a point assignment w_u <- x, read the current w_u and let delta = x-w_u. Add delta to M_v at every ancestor v of u, including u. Heavy-light decomposition expresses this root path as at most h chain-contained preorder intervals. Each is one mass-array affine update x -> x+delta.

For subtree scaling by s >= 0 at u, first read m=M_u from the old version. Replace each M_v with s M_v for v in subtree(u), one preorder interval. For every proper ancestor v of u, add delta=(s-1)m. This proper-ancestor path has at most h chain intervals. The local-weight tree scales the subtree by s. The total is updated consistently (or read from the local-weight root).

The order of internal mass operations may temporarily violate the fact that parent mass is at least child mass. Only the completed version is published. The final semantic array is exactly a subtree-mass vector of nonnegative weights. The proof below uses this final legality, not legality of every internal intermediate root.

Whole-version scaling is a scalar action on both root handles and the total, with no internal traversal. Such global scales may be omitted from q: they create neither internal interval boundaries nor additive intercepts, so all frontier and sign-transition arguments remain valid. Scaling to zero is permitted as a container operation; normalized comparison then rejects the version until it acquires positive total.

## 4. Fixed segment skeleton and scalar/core separation

Use one fixed balanced binary segment skeleton over the preorder positions. Each interval is marked **pure** if all its positions belong to one heavy chain, otherwise **mixed**. This mark depends only on T. The first and last chain IDs suffice because each chain is contiguous.

A handle is (a,b,C), representing the array a*x_C+b over the core C's fixed interval. Core C stores two child handles, or a leaf value, plus the exact weighted sum S_C=sum ell_i*x_C(i), weight sum L_C=sum ell_i, and endpoint values x_C(first), x_C(last). For implementation convenience min/max may replace endpoints. The scale a is nonnegative. A core is immutable. Core identity is pointer identity, not probabilistic hashing.

Uniform affine action x -> s*x+t composes into the handle:

    (a,b,C) -> (s*a, s*b+t, C).

A partial interval action derives child handles by composing the parent action with the stored children, recurses only at interval boundaries, and builds one new parent core with identity outer handle. Pushing a scalar action into child handles does not allocate or rebuild the child cores. This last point is crucial to the shared-core proof.

Every primitive additive action t != 0 has a chain-contained target. Therefore a mixed node can never be wholly covered by an additive action. Mixed-node outer intercepts are always zero. Moreover every ancestor of a mixed node is mixed, so its effective inherited intercept remains zero. This is the **mixed-node no-shift invariant**.

On a pure interval, completed subtree masses are nonincreasing along the chain: each successive vertex's subtree is contained in its predecessor's subtree. Any positive affine handle preserves order, so a pure core reachable through an effective handle with a>0 is itself nonincreasing. Similarly, a mixed core under positive effective scale is nonnegative. If the effective scale is zero, do not infer properties of an irrelevant old core; the handle denotes the constant b. A canonical constant/zero representation is a convenient implementation choice, but explicit a=0 handling also suffices.

Intermediate invalid cores cannot invalidate this reasoning: any such core that remains reachable under a positive scalar in a completed pure interval must now be monotone, because otherwise the represented final masses would not be monotone. Uniform positive affine maps cannot repair an order violation. Intervals requiring nonuniform repair acquire fresh cores along the repair boundary.

## 5. Query algorithm

Traverse the two roots synchronously in the fixed skeleton, carrying their effective affine handles and fixed normalization factors 1/A,1/B.

If the core pointers differ, recurse into both children, except at a leaf where the contribution is immediate. No equality of numerical summaries is used to identify arrays.

If the core pointers agree, put

    c = a_P/A - a_Q/B,
    d = b_P/A - b_Q/B.

Then the difference on that whole interval is c*x_C+d.

* If c=0, the absolute contribution is |d| L_C.
* At a mixed node, d=0 by the no-shift invariant. If c != 0, at least one effective scale is positive, so x_C is nonnegative. The answer is |c| S_C in constant time.
* At a pure node and c != 0, at least one effective scale is positive; x_C is nonincreasing. Thus c*x_C+d is monotone. Evaluate it at the two endpoints. If both endpoints are nonnegative, return c*S_C+d*L_C. If both are nonpositive, return its negative. Zero endpoints are included in these weak-sign tests.
* Otherwise the endpoints have opposite strict signs. Descend the common core to find the unique sign crossing (possibly separated by a plateau of zeros), summing whole sibling intervals of one weak sign. At most one child per level can have endpoints of opposite strict signs. This costs O(1+log m) for an interval of m positions.

When descending a common core whose child handle is (u,v,C'), substitute x_C=u*x_C'+v, so the new scalar expression is (c*u)*x_C'+(c*v+d). Weighted sum and endpoint values update exactly by the same affine law.

The traversal stops at common cores before descending for crossing work; these terminal common intervals are pairwise disjoint. They are the units used in the sharper running-time proof.

## 6. Shared-core frontier lemma

Fix an ancestor version B and consider q primitive interval updates in total on the two ancestry paths to the query versions. Let E be the set of their internal endpoints; |E|<=2q.

**Lemma.** If the interior of a segment-tree interval I contains no endpoint from E, then both query versions' logical handles at I point to the same core as B's logical handle at I.

**Proof.** Every update interval either covers I entirely or is disjoint from it. A full cover composes a handle action without changing its core. A disjoint update has no effect. Partial updates at ancestors may derive I's handle by composing inherited tags, again without changing its core. Induct over each ancestry path. The algorithm may never visit I, but the logical expanded handle is well-defined.

Consequently every interval where the pair recursion sees different cores contains an endpoint in its interior. At depth j there are at most min(2^j,|E|) such nodes. Summing the geometric prefix and the remaining O(log(n/|E|)) levels gives

    F = O(1 + q log(1+n/q)).

This is also valid for q>=n by the trivial O(n) size of the full skeleton. For q=0 the roots share a core and only constant work is needed (the two normalized distributions agree, up to any separately ignored positive whole-version scales).

The lemma does not assume that tags are canonical or that semantically equal cores have equal IDs. It uses only preservation of an unchanged core under full-interval actions. Additional semantic sharing can only reduce F.

## 7. Global sign-change lemma

The frontier may have O(q log(n/q)) terminal blocks. Multiplying their count by log n would give a weaker bound. The improvement rests on bounding only terminal blocks that actually contain a sign crossing.

Partition the entire preorder array at every primitive interval endpoint on both ancestry paths. There are at most 2q+1 atomic coordinate cells J. On each cell, membership in each primitive update interval is constant, so composition gives constants alpha_J,beta_J,alpha'_J,beta'_J such that

    M_i(P) = alpha_J M_i(B)+beta_J,
    M_i(Q) = alpha'_J M_i(B)+beta'_J

for all i in J, with nonnegative slopes. Thus the normalized difference is

    D_i = c_J M_i(B)+d_J.

If d_J=0, the sign is constant or zero throughout J because ancestor masses are nonnegative, even when J spans many heavy chains.

If d_J!=0, at least one branch intercept is nonzero. Starting with intercept zero, pure scaling cannot create an intercept. Some primitive nonzero additive update must therefore have covered J. Because the partition includes both endpoints of every update, the entire J lies inside that additive interval. Such intervals are contained in one heavy chain. The ancestor masses are consequently nonincreasing throughout J, and D has at most one strict sign transition inside J after zero entries are deleted.

Every cell contributes at most one strict sign transition; every boundary between nonempty sign sequences of neighboring cells contributes at most one. The entire D sequence therefore has O(q+1) strict sign changes (at most 4q+1 is a safe bound). With q=0 it has none for equal normalized ancestor versions.

Every terminal pure common-core block that triggers a crossing search has endpoints with opposite signs, so it contains at least one strict sign transition in that global sequence. Its endpoint coordinates enclose both nonzero signs. The terminal intervals are disjoint, so distinct crossing blocks can be charged to distinct such transitions. Thus their number s is O(q), and each has at least two positions.

This argument needs neither the ancestral array nor the update partition in the algorithm: they are only analytical witnesses. It also handles arbitrary zero plateaus, zero scalings, negative point deltas, and cancellation of old edits.

## 8. Completing the tight comparison bound

Let the s terminal crossing blocks have lengths m_1,...,m_s. They are disjoint, so sum m_i<=n. Their crossing-search cost is

    O(sum_i (1+log m_i))
      = O(s log(1+n/s))
      = O(q log(1+n/q)),

by concavity and monotonicity of x*log(1+n/x). Combine this with the frontier bound to obtain O(g(n,q)). For q>=n the complete pair traversal plus disjoint crossing subtrees still visits O(n) nodes. This proves the unconditional dense fallback without an explicit budget abort.

The coarser bound O(1+k log^2(n+1)) follows immediately. The parameterized g(n,q) theorem is stronger and is supported by the preceding charging proof.

## 9. What the theorem improves, and what it does not establish

The exact classical evaluation of the tree-transport formula scans all n subtree masses after a pair is specified. CanopyBridge replaces that per-pair scan by g(n,q), after maintaining the specified persistent index. The gain is asymptotic for q=o(n/log n), including O(log^2 n) versus Theta(n) when a single logical edit is made on an arbitrary tree. A subtree scaling can change a linear number of weights; normalization can make every positive probability change. Thus sparse raw coordinate difference is not necessary.

This is a constructive upper bound and a separation from a named scan-based comparator, not a lower bound against every possible persistent data structure. A suitably augmented generic affine segment tree can implement the same certificate traversal; the contribution is the tree-mass edit reduction, no-shift invariant, chosen-version interface and global sign-change proof. Classical persistence, heavy-light decomposition, scalar lazy tags, and tree W1 formulas must be credited.

The theorem does not provide O(g(n,k)) on all trees independent of h, no topology changes, no arbitrary path-weight scaling, no negative vertex weights, no automatic common-ancestor discovery, no general-metric exact transport, and no constant-bit arithmetic for unbounded rationals. It returns a scalar distance; printing a dense optimal transport plan would require its own output cost.

## 10. Implementation checks with greatest mathematical impact

1. All interval endpoints use the same half-open preorder convention; proper ancestors exclude the scaled subtree root.
2. The old M_u is read before subtree scaling, and delta=(s-1)M_u uses that value.
3. Local weights are stored independently, so setting a high-degree vertex does not scan its children.
4. Mixed nodes never acquire nonzero intercept; assert this in structural validation.
5. A uniform update composes a handle and leaves its core pointer unchanged.
6. Partial updates do not rebuild child cores merely to propagate a tag.
7. Shared-core traversal composes both inherited and local tags in the correct order.
8. Root edge length is zero; vertex weight at the root still affects normalization.
9. a=0 is recognized before any inference about irrelevant core values; zero-total probability inputs are rejected.
10. Exact Fraction arithmetic should be used by independent dense-oracle tests; float tests cannot certify sign decisions near a crossing.
11. Expose point/tree invariants only at completed public versions, because primitive stages can temporarily violate mass monotonicity.
12. Tests should include chain, star, balanced and irregular trees, zero edge lengths, internal-vertex mass, zero subtree scales, old-version branching, decreases, and repeated global scaling.
13. Count structural operations separately from Python big-integer/Fraction costs; benchmark timings alone do not validate an asymptotic claim.

