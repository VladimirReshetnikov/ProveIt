# AffineMerge: exact algebra and data-structure bounds

## Model and fixed anchor

Let `A[0:n]` be one immutable anchor array over an exact field F. All versions in a family use the same anchor and same fixed positional domain. The merge base may be **any** represented version, including a previously merged version; it need not equal A, nor need the algorithm inspect the version history. A caller may supply a common ancestor as its semantic base, but the pointwise three-way operation is mathematically defined for any three versions.

Complexity counts exact field arithmetic, equality, division, and comparison/key ordering as unit-cost. This is an arithmetic/comparison model, not an unqualified bit-complexity claim for arbitrary rationals. A finite field with canonical ordered representatives is a natural implementation. Integer positions and counts require O(log n) bits. No probabilistic fingerprints or equality hashes are needed.

Preprocess A into a comparison dictionary `value -> sorted occurrence-position array`. Construction takes O(n log(n+1)) time and O(n) space. For any x and half-open I=[l,r), `occ(x,I)` is obtained by dictionary lookup and two binary searches in O(log(n+1)) time. During mask construction resolve x to its occurrence-list pointer once; a missing x uses the empty list. This index is never changed by a version operation.

## Function descriptors

An interval function is a default affine map plus finitely many base-value exceptions. A template T has coefficients (a,b) and a sorted finite dictionary D with

    T(x) = D[x] if x belongs to D, else a*x+b.

Store a separate outer affine frame (c,d), so the effective function is `F(x)=c*T(x)+d`. Its effective default line is `(u,v)=(c*a,c*b+d)`. Applying `h(y)=alpha*y+beta` only replaces the frame by `(alpha*c, alpha*d+beta)`. This is O(1), independent of |D|. If alpha=0, the descriptor can immediately become the constant function beta with an empty dictionary. No inverse of alpha is required. If dictionaries have entries equal to the default, they may be removed at construction; correctness never requires this normalization.

Different versions may share the same template with different frames. A descriptor evaluates x in O(log(|D|+2)) comparisons and O(1) field operations. A leaf split shares the entire template and changes only interval lengths; **it does not scan D**. In particular, keys that do not occur in a restricted interval may remain in its descriptor. The size parameters below count stored keys, including such irrelevant keys.

## Persistent interval tree

A version is a balanced immutable concatenation tree of positive-length interval leaves covering [0,n). Each leaf stores its length and a descriptor. Each internal node stores its subtree length and a lazy outer affine tag. AVL split/join (or any deterministic balanced rope with the same contracts) yields:

* retain/fork: O(1) time/space;
* point read: O(log(r+1)+log(e_i+2)), where r is number of leaves and e_i is the selected leaf's exception count;
* range affine update: O(log(r+1)) time and fresh tree nodes, using two splits, a lazy tag on the middle, and joins;
* point assignment: a length-one constant range assignment, O(log(r+1));
* same-position range copy from source S to destination V: O(log(r_S+r_V+2)) time/fresh tree nodes, provided both use the same anchor; splice the source middle subtree into the destination at the same coordinates;
* arbitrary snapshots and edits of old versions preserve the same worst-case bounds.

Coordinate-changing copies are deliberately excluded: transplanting a descriptor from position i to j would apply it to A[j] instead of A[i]. Same-position copies are closed.

Lazy tags are pushed to O(1) children before restructuring an internal node, preventing a tag from affecting subsequently attached elements. Any multiplicative-zero tag may collapse its covered subtree to one constant leaf, but this optimization is optional. All proofs use actual represented leaf counts, not an assumed minimal partition. Optional adjacent coalescing can compare literal descriptor identity/coefficient equality; **semantic-minimal partitions are not claimed**.

There is no cached numeric range sum in the core theorem. Splitting a descriptor with e exceptions and recomputing its weighted sum can require O(e log n), because the correction weights are anchor occurrence counts on the new interval. Pretending that this costs O(1) would invalidate the update bound.

## Equality-guarded affine transformation

The final prototype also supports `guarded_affine(l,r,t,alpha,beta,replacement=None)`. It maps the **current** value y to the chosen replacement when y=t, and to alpha*y+beta otherwise. The default replacement is t, preserving a sentinel while transforming every ordinary value. This is useful for exact missing-value markers and protected category codes.

On a descriptor with default f0(x)=u*x+v, if u=0 and v=t, the output default is the constant replacement. Otherwise the output default is alpha*f0(x)+beta. Outside the old exception-key set, the only additional place requiring inspection is the unique solution of f0(x)=t, when u is nonzero. Evaluate the actual exception-adjusted function at every candidate: an old exception can override the apparent default root, or create a new actual occurrence of the sentinel at another key. Keeping only values differing from the output default proves closure with at most e+1 exception keys.

This argument works when alpha=0: the protected sentinel may still require an exception, so a guarded zero-scale update must not collapse unconditionally to one constant. For P affected positional pieces and E their total exception-key multiplicity, split the affected range, sweep its leaves, compile each descriptor, and join the rebuilt middle. With occurrence filtering, time is O(log(r+1)+(P+E)log(n+1)), and new space is O(log(r+1)+P+E). The bound is independent of the number of positions matching the sentinel. Ordinary unguarded affine transformations retain O(log(r+1)) time because they do not inspect exceptions.

## Exact three-way semantics

For scalar base b, left l, right r, define

    conflict(b,l,r) := (l != b) and (r != b) and (l != r).
    prefer_left_merge(b,l,r) := r if l == b else l.

Thus a one-sided right change is adopted, a one-sided left change is retained, equal concurrent changes are accepted, and a genuine conflict receives the left value while being recorded exactly in a separate mask. The output is a provisional merge paired with explicit conflicts, not a claim that conflicting changes were reconciled.

The right-preference variant is `l if r==b else r` and is symmetric. More general resolvers can be studied separately; an arbitrary user callback on each conflicting coordinate cannot be run in sublinear time when the conflict set is dense.

## Common refinement and parameters

Enumerate the leaves of B,L,R in order, pushing/composing lazy tags into their effective frames while visiting O(r_B+r_L+r_R) nodes. Sweep their endpoints to form P nonempty common positional regions. For nonempty n,

    P <= r_B+r_L+r_R-2.

On region j let K_j be the union of exception keys of its three active descriptors, and define

    E = sum_j (|D_B,j| + |D_L,j| + |D_R,j|).

This deliberately counts a source dictionary repeatedly if its long leaf intersects many leaves of another version. There is no claim that E is merely the number of globally distinct dictionary objects or keys. P and E are independent of n but may themselves become large under adversarial histories; this is a parameterized bound, not universal sublinear merging.

Merge the three sorted exception streams for each region in O(e_B+e_L+e_R+1) time. This union stream can carry the corresponding exception values from each input, so evaluating candidate keys does not require O(log e) lookups. Insert the at most three root keys into the sorted stream by a constant-size merge. This detail is needed for the final O(P+E) algebraic-work bound.

## Merge closure lemma (at most one new value key)

Write b0(x),l0(x),r0(x) for the three effective default affine maps on one common region, and K for the existing exception-key union.

If l0 is identically b0, the output default is r0 and only keys in K can deviate from that default. Otherwise the output default is l0. The affine equation l0(x)=b0(x) then has at most one root z. Outside K union {z}, the actual left and base values differ, so the merge equals l0. At every candidate key, evaluate the three exact input functions and the scalar merge rule, keeping the key only if its result differs from the chosen default.

Therefore the merged descriptor has at most |K|+1 exceptions. This bound remains valid when any input default is constant, when slopes vanish, and when the base is itself a previous merge. Division is used only to solve a nonzero-slope affine equation; a nonzero constant equation has no roots, and an identically zero equation is handled separately.

For right preference, exchange left and right. Every merged interval is represented in the original descriptor class, so merges can be followed by arbitrary supported updates and further merges without expression-DAG query costs or version-history searches.

## Conflict closure lemma (at most three new value keys)

Define generic conflict bit c0 as follows:

    c0=0 if any two of b0,l0,r0 are identical affine maps;
    c0=1 otherwise.

If c0=0, outside K one equality holds at every x, so no conflict is possible. If c0=1, the three pair-difference maps are nonzero affine polynomials; each has at most one root. Outside K and these at most three roots, the three values are pairwise different, which is exactly the conflict predicate.

Evaluate the predicate at each candidate key and retain only keys where its Boolean result differs from c0. A conflict descriptor is therefore a default bit c0 plus a sorted deviation set S with |S| <= |K|+3. Every deviation flips the bit, so an exception value need not be stored. Conflict predicates are exact and deterministic.

## Counting and masked order statistics

For a conflict descriptor (c0,S) on interval I,

    C(I) = c0*|I| + (1-2*c0) * sum_{x in S} occ(x,I).

The same formula applies to any subinterval J of I. Its cost is O((|S|+1) log(n+1)) using occurrence lists; the empty-set formula is O(1). Counts do not depend on the number of conflicts or changed coordinates. There is no double counting because S consists of distinct anchor values.

Build a separate immutable balanced tree of the P mask regions, with each node storing subtree positional length and exact conflict count. Compute every leaf count once during merge. Let s_j be the deviation count in region j, S_total=sum s_j, and s_max=max s_j; S_total <= E+3P.

* Total conflict count: O(1), cached at root.
* Conflict membership at position i: O(log(P+1)+log(s_i+2)), by finding region and testing whether A[i] is a deviation key.
* Rank(i), number of conflicts in [0,i): descend mask tree, summing complete left-subtree cached counts in O(log(P+1)), then apply the occurrence formula to the prefix of the selected leaf. Cost O(log(P+1)+(s_i+1)log(n+1)), with sharper O(log(P+1)) for s_i=0.
* Select(k), zero-based kth conflicting coordinate: descend cached counts in O(log(P+1)) to its mask leaf, then binary-search the first coordinate p whose local conflict prefix count exceeds k. Each prefix evaluation costs O((s_i+1)log(n+1)), and there are O(log(n+1)) evaluations. Total O(log(P+1)+(s_i+1)log^2(n+1)), sharpened to O(log(P+1)) for s_i=0 because an all-one leaf selects arithmetically. All-zero leaves are skipped by count navigation.
* Select when k<0 or k>=total returns absence/rejects according to the API.

This straightforward rank/select bound is sufficient and should be stated rather than silently claiming O(log n) select independent of exception count. A chosen subinterval count is Rank(r)-Rank(l). Iterating Select supplies a correct but non-optimal reporter; reporting C items necessarily costs Omega(C). A paper can additionally offer a recursive count-pruned enumeration with conservative output-sensitive bounds, but should not call the basic iterator output-optimal.

## Main merge theorem

For three versions over one indexed anchor, the above sweep constructs (i) a same-class left-preference merged array and (ii) an exact mask with cached total conflict count in

    O((P+E) log(n+1)) time,
    O(P+E) new descriptor/dictionary/tree space.

There are O(P+E) field/comparison operations for descriptor construction plus O((P+E)log(n+1)) occurrence-index work for mask counts. Build the two balanced trees bottom-up from sorted leaf arrays in O(P) time; inserting every leaf separately would introduce an avoidable log P factor. Existing versions and the O(n)-space anchor index are shared. A retained sequence/DAG of operations uses the sum of their actual fresh-node and fresh-descriptor bounds; no O(n) total-history-space claim is made.

## Explicit asymptotic witnesses and scope

For fixed P and E, merge plus exact conflict count takes O(log n), even if Theta(n) cells change in both branches or Theta(n) cells conflict. The output is compact rather than a list of all conflicting coordinates. Example over characteristic not 2 or 3: B(x)=x, L(x)=x+1, R(x)=x+2. Every coordinate conflicts, but P=1,E=0, the mask is identically one, and construction actually takes O(1). This demonstrates the benefit for count/compact representation, while enumerating conflicts still requires Theta(n).

For a small-conflict witness, take A consisting mostly of values {0,1} with C occurrences of value 2, B(x)=x, L(x)=2x, R(x)=1. At x=0 only the right branch changes; at x=1 only the left changes; at x=2 both change differently and neither equals base (over a field of characteristic >3). Thus the mask counts exactly the C occurrences of 2 without scanning the many changes. The provisional merge is default 2x with one exception 0->1. Reordering 0 and 1 arbitrarily does not affect descriptor sizes.

The comparison is to coordinate-materializing arrays/point maps and conventional merge algorithms whose work is charged to changed coordinates. Canonical subtrees may shortcut identical versions; this construction additionally handles unequal affine defaults and nontrivial anchor-value exceptions. Do not claim every possible existing data structure must scan n cells: a competing specialized representation with these same algebraic certificates could match the result. Establish novelty narrowly by comparing the exact combination of operation closure and conflict-sensitive semantic indexing with the inspected prior work.

## Relevant inspected sources

* Durable7: README.md; docs/reference/data-structure-catalog.md; docs/book/durable7-data-structures.tex; docs/proposals/persistent-run-delta-vector-2026-07-29.md; docs/proposals/persistent-delta-map-2026-07-25.md. The run-delta proposal explicitly excludes arbitrary rebase, unrelated-branch merging, range assignment, and changing length.
* Olle Liljenzin, Confluently Persistent Sets and Maps, arXiv:1301.3388, https://arxiv.org/abs/1301.3388. Canonical/hash-consed treaps with conflict-detecting meld, expected O(m log(n/m)) cost for m modifications and n items; affine anchor-value templates and the above conflict predicate compilation are not its reported result.
* Thomas Gazagnaire et al., Mergeable persistent data structures, https://gazagnaire.org/pub/FGM15.pdf. Three-way semantic merging and explicit conflict handling are established, not new here.
* Erik Demaine et al., Confluently Persistent Tries for Efficient Version Control, https://doi.org/10.1007/S00453-008-9274-Z. Confluent persistence and subtree transfer are established; do not claim generic persistence novelty.
* Dolt engineering article Cell-level Three-way Merge in Dolt, https://www.dolthub.com/blog/2020-07-15-three-way-merge/. Explicit scalar conflict semantics and row/key-based diff merging provide a concrete systems comparison, not a lower bound.
* ProveIt inspected by design_survey: AffineTracks supports affine equality/LCP and affine partitioning; MosaicGram supports affine dictionary-row mosaics and structural query frontiers but explicitly excludes general confluent merges/semantic equality oracles. Neither inspected design supplies this affine-plus-finite-value-exception merge closure.

Searches on this task used exact combinations of affine, three-way merge, persistent arrays, bulk updates, conflict detection, and confluently persistent sets/maps. No exact antecedent was found in these searches; this is a scoped literature search, not proof of historical priority.
