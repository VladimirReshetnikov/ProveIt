# Independent review of the projective cache compiler and static index

## Status and scope

The reviewer checked the mathematical invariant, concatenation/split repair, the sharply k-transitive generalization, and the implemented frozen LCE index. The exact Python test results are recorded in `results/static_checks.json`. This is a human-readable proof review with exhaustive finite checks, not a Lean/Rocq formalization.

## 1. Cache-code invariant

Let C=(c₁,c₂,c₃) list the three most recently seen distinct point values, newest first; shorter caches are permitted. Tokens have disjoint tags:

1. R(j) if the point equals cache entry j.
2. NEW if the point is absent and the cache has fewer than three entries.
3. h_C(x) otherwise, where h_C sends the ordered cache to (∞,0,1).

After emission, move x to the front and retain three distinct values.

For any projectivity g, uniqueness of a projectivity on an ordered triple gives
h_(gC) ∘ g = h_C. Equality comparisons and move-to-front order are also invariant. Thus the entire code is invariant.

Conversely, equal codes preserve the equality pattern until three distinct point values have appeared. Any correspondence between at most three distinct projective-line points extends to a projectivity. At the third distinct point it fixes a unique g. Subsequently a repeat token forces the correct cached image, while a normalized-coordinate token determines one point uniquely under h_C. Induction therefore preserves that same g for the full prefix. For a track with fewer than three distinct values, extend the partial injective correspondence to any three-point frame. Empty tracks pose no difficulty.

Consequently equal code prefixes are exactly projectively equivalent prefixes under one common map. This is stronger than testing separate maps on overlapping local windows.

## 2. Seam theorem and tightness

Process Y from the empty cache and from the final cache of X. After r<3 distinct Y-values have appeared, the newest r slots of the contextual cache are precisely the local cache of Y, in the same recency order. Older X-values occupy only the remaining slots.

Therefore every repeat of a previously seen Y-value emits the same rank in both encodings. Only the first appearance of each of Y's first three distinct values can emit a different token. After the third such appearance, the caches agree completely. Hence the codes differ at at most those three positions.

The bound is attained: take X=Y=(∞,0,1). The standalone Y code is three NEW tokens. Following X, it is R(2),R(2),R(2) with zero-based ranks. All three positions change.

There is also an exact count. With r(Z)=min(3, number of distinct values in Z), the number of changed tokens is r(X)+r(Y)-r(XY). Every possible change is a standalone NEW becoming a non-NEW. The standalone right code contains r(Y) NEW tokens, while the contextual right code contains r(XY)-r(X); subtract these counts. The same identity holds with the cache size k for the sharply k-transitive compiler.

A split is particularly simple: the standalone right code is obtained by replacing its first at most three distinct-value discovery positions with NEW. Truncating that right suffix to a shorter slice requires only keeping discoveries before the slice endpoint.

### Implementation pitfall checked

The order of first discoveries does not determine the cache recency just before the third discovery: (a,b,a,c) and (a,b,b,c) have different preceding caches. For dynamic concatenation, use a prefix tail-cache query or enriched discovery records containing the preceding local cache. The static split repair needs no such state because all corrected tokens are NEW.

## 3. General sharply k-transitive action

For an effective sharply k-transitive action on a domain with at least k points, use a cache of k recent distinct values and a fixed ordered reference k-tuple. The unique normalizer of a full cache replaces h_C. The same invariance and completeness proof applies, and the same cache-synchronization argument limits a seam to k discovery positions. Matching tokens before the kth discovery record a partial injective correspondence extendible by k-transitivity; afterwards sharpness gives a unique global group element.

This generalization needs explicit computational assumptions: for fixed k, points and group elements have bounded-size representations, group composition/inversion and point application are constant-cost, and the normalizer can be obtained in constant cost in the chosen arithmetic model. It is not a theorem about arbitrary black-box group actions.

A constant-size summary can contain the first k distinct discovery records, the final cache, and the preceding local cache at each discovery. Two summaries merge in O(k²) operations. Alternatively the constant number of exceptional prefix cache queries can be charged to the dynamic tree's logarithmic operation bound.

## 4. Frozen suffix frontiers in deterministic linear time

For each suffix starting at i, store the indices of its first at most three distinct values. Scan right-to-left. Prepend i to the next suffix's stored list, remove a stored value equal to S[i], and retain the first three. At most three equality comparisons per position suffice. This gives O(N) construction work and O(N) words without coordinate hashing.

An arbitrary slice inherits the same list, cut at its right endpoint. These are precisely the positions where its raw whole-track code must be replaced with NEW.

## 5. Three raw LCE probes

A coarse union-of-exceptions argument gives a constant query bound. A sharper argument gives **at most three** ordinary LCE calls.

Both nonempty slices begin with a NEW at offset zero. Before three discoveries, NEW occurs exactly at the next new distinct-value position. If the next discovery positions differ, the earlier one compares NEW with a repeat token, so the projective LCE stops there or earlier. A query therefore passes only discovery positions common to both slices.

There are at most three nonempty unmodified stretches to compare: after discovery one, after discovery two, and after discovery three. Each stretch is covered by one raw LCE, capped before the next exception. Empty stretches cost no raw call. There are at most three exceptional comparisons. The code asserts these sharp bounds on every query.

## 6. Implemented ordinary LCE backend

- Initial tokens are sorted and assigned integer ranks, without a hash map.
- Stable counting sorts implement suffix-array rank doubling in O(N log N) time.
- Kasai's construction computes the LCP array in O(N) time.
- RMQ blocks have b=max(1,floor(log₂(N)/2)) entries.
- For each block prefix, a monotone-stack mask records surviving candidate minima.
- Restricting that mask to a query interval and looking up its least set bit answers an in-block minimum in O(1).
- The bit lookup table has 2^b=O(sqrt N) entries.
- A sparse table is built only over the O(N/log N) block minima, occupying O(N) words.
- A general interval combines at most two boundary-block minima and one coarse-table minimum.

Thus the frozen implementation realizes deterministic O(N log N) build time, O(N) retained words, and O(1) projective LCE query time in the unit-cost field/word model. It is not relying on the unimplemented dynamic-string backend.

## 7. Evidence

The delivered checks include:
- 1,093 suffix-array inputs and 13,941 raw suffix comparisons.
- 352 arrays and 402,240 RMQ intervals.
- 5,461 small words, 36,409 suffix-frontier checks, and 140,781 exact slice-code repairs.
- 116,281 projective prefix queries checked against all 24 transformations of PGL₂(F₃).
- 25,000 contextual finite-field slice queries.
- 4,489 rational slice queries, including poles and infinity.
- 2,400 returned prefix witnesses over F₂,F₃,F₁₀₁ and Q, checked against every matched coordinate and the next failure when present.
- Explicit delayed-frame windows of lengths 64,256,1024,4096,16384, each using exactly three raw LCE calls.

No issue was found in these reviewed components. Arbitrary-precision rational costs and Python allocation overhead remain outside unit-cost arithmetic claims.

