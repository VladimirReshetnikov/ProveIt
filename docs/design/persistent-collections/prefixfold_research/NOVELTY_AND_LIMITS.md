# Contribution and prior-art boundary

## Proposed design claim

PrefixFold combines persistent Patricia references capped by a prefix length with one
persistent AVL histogram of absolute branching bit positions. It supports exact,
deduplicating global prefix coarsening with an immediately available count in
O(log(D+2)) time, independent of the number of affected keys. Point updates from any
retained version change one histogram occurrence without forcing materialization.
The same histogram supplies exact resolution-selection queries.

The C++ packed specialization uses one terminal word scan per point operation.
The word-sized extension composes (x & prefix_mask(d)) XOR c actions in two fields.
Both counted versions and count-deferred views are implemented.

## Proved statements

1. Coarsening preserves exactly the internal Patricia branches before its cutoff.
2. One plus the count of those branches is the exact surviving cardinality.
3. A successful insertion/deletion adds/removes one branch occurrence.
4. Lazy caps survive future edits when tags follow old references.
5. Blind search uses one full packed comparison, not one per branch.
6. Persistent AVL cutoff is logarithmic by telescoping join-height increases.
7. Weighted selection gives the finest resolution under a cardinality budget.
8. Prefix-mask/XOR actions compose without an accumulating history chain.
9. Comparison-only rank among critical positions has a logarithmic lower bound.
10. Exact membership on fresh raw long keys has an input-word probe lower bound.

## Established components

- Morrison (1968): Patricia compression.
- Okasaki–Gill (1998): functional integer maps and structural merging.
- Classical adjacent-LCP arrays: compacted-trie shape and prefix boundaries.
- Liljenzin (2013): canonical persistent sets, constant-time exact equality,
  and difference-sensitive algebra.
- Denzumi et al. (2016): canonical persistent sequence BDDs for string sets.
- Takagi et al. (2017): packed compact tries and strong string-processing bounds.
- Demaine–Langerman–Price (2010): advanced confluent tries and persistent dictionaries.

PrefixFold does not improve every feature of these structures. Its fallback merges
and equality interface are weaker than specialized canonical sets.

## Search scope

The review covered the supplied Durable7 README, catalog, Patricia source, and
chunked-bit-set contract; the ProveIt design index and related families; and primary
literature on persistent tries, canonical sets, sequence BDDs, packed dictionaries,
and adjacent-LCP arrays. Targeted searches covered persistent prefix coarsening,
distinct-prefix counts, branch-depth/LCP histograms, and lazy masks. No direct match
for the complete operation suite was identified.

This is a bounded literature review, not proof of global novelty. The proposed
contribution is suitable for further expert review, not a certified priority claim.

## Limits

Depth-count optimality is restricted to comparison search. Integer methods can change
time/space tradeoffs. Patricia height can be linear. Long Python integer tags/representatives
are not constant-size RAM objects. A lazy view may retain a large backing spectrum and
hidden trie descendants. C++ arenas retain all allocation until manager destruction.

Fast key rank/select, arbitrary-coordinate projection, reclaiming storage, and optimized
merges are separate work. CSV counters are not measured CPU speedups. Tests do not replace
the proofs or constitute formal proof-checker verification.

