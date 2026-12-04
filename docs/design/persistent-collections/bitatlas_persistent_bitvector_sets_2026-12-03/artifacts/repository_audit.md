# Repository audit for a persistent set of variable-length bitvectors

Inspected 2026-12-03 (client date). Read-only GitHub connector audit. No repository changes.

## Snapshot identifiers

- Durable7: `6ca5902dba08d1b8eab5892274f8fcdf875ca73c`.
  https://github.com/VladimirReshetnikov/Durable7/tree/6ca5902dba08d1b8eab5892274f8fcdf875ca73c
- ProveIt: `2ecaebad05609d98301325ada751e364b54c0ebe`.
  https://github.com/VladimirReshetnikov/ProveIt/tree/2ecaebad05609d98301325ada751e364b54c0ebe
- ProveIt design catalog blob: `4ac7a5a7728aeca5033d6fb4984812d3e061a8aa`.
- ProveIt persistent-collections tree: `d8c1b2cfc3a8a90097e2b41a391221b1f899b6aa`.
- ProveIt string-indexes tree: `2aecbc89bad6268eccf369d34c6a9a8c3100b2fb`.

The GitHub recursive-tree response returned Durable7's commit identifier as its top-level `sha`; the commit object gives actual root tree `e767fa13f8c8c4bcdfe6b5b335a6435a57b575fd`. Use the commit identifier in permanent links.

## Scope

Read the complete ProveIt docs/design/README.md, recursively listed the persistent-collections and string-indexes families, and searched catalog lines for bitvector/bit-vector/Patricia/trie/prefix/set-algebra terms. Read Durable7's catalog and frontier catalog, persistent-GUID design study, C# Patricia core, C# hash-set facade, C# canonical sorted-set implementation, and chunked-bit-set normative contract. Did not run Durable7 or exhaustively audit every implementation in all nine languages.

No catalogued arbitrary-length bitvector-set design was found in this scope. This is not proof that none exists in unindexed files or later commits.

## Findings that constrain the new paper

### 1. Structural set algebra is already implemented

Durable7 `src/CSharp/src/Durable7.Hamt/PersistentHashSet.cs`, blob
`805977f7ce53dbb6957bdb67532d76c4e1b8f7d5`, has same-type Union,
Intersect, Except, and SymmetricExcept overloads delegating to map-level structural
operations. IEnumerable overloads remain elementwise.

https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/CSharp/src/Durable7.Hamt/PersistentHashSet.cs

The frontier catalog explains reference-equal subtree pruning, aligned bitmap slots,
and complete O(n+m) traversal for independently built maps whose object identities
differ. Equal-hash collision runs may require O(c^2) key comparisons. Its topology
is canonical relative to hashes but collision ordering and representatives can
depend on history.

https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/reference/frontier-structure-catalog.md

Thus ordinary structural merging, same-root shortcuts, and pruning shared branches
are not a novel contribution and cannot be compared only against elementwise insertion.

### 2. Persistent Patricia sets already exist, for fixed-width integer keys

`src/CSharp/src/Durable7.Hamt/Internal/PatriciaMapCore.cs`, blob
`19d430e0ba154b2c4200759e3228df395d0a4a88`, defines an
`IPatriciaKey<TKey>.Encode` returning ulong. Int32 and Int64 policies flip the
sign bit. Nodes store compressed prefix, branching mask, children, and cached
count. Union/intersection/difference align prefixes, test reference equality, and
collapse null children.

https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/CSharp/src/Durable7.Hamt/Internal/PatriciaMapCore.cs

The frontier catalog attributes the design to Okasaki and Gill's mergeable integer
maps (1998), states point-operation O(min(n,W)) for key width W, and O(n+m)
worst-case structural merge with reductions for shared regions.

This is an important limitation: binary Patricia depth is not in general O(log n)
for adversarial keys. Generalizing keys to arbitrary bit lengths introduces
length/termination, packed comparison, and key-storage costs.

### 3. The GUID proposal is a duplication warning

`docs/proposals/persistent-guid-set-design-study-2026-07-12.md`, blob
`19a0a9157920a4c375136fe9437d81e39417e4be`, proposes full-key 128-bit
radix routing and compares 1-bit Patricia versus 5-bit CHAMP-style branching.
Current-state correction dated July 14 explicitly says structural same-type CHAMP
algebra has shipped. The remaining distinguishing properties are collision
freedom, ordering/prefix queries, and depth/memory tradeoffs.

https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/docs/proposals/persistent-guid-set-design-study-2026-07-12.md

Several historical tables retain older elementwise baselines; use the correction
and current code, not those stale table cells.

### 4. The chunked bit set solves a different problem and has strong algebra

`src/CSharp/docs/FingerTree/persistent-chunked-bit-set.md`, blob
`f1ddcafc333359d792c645a2f75106931479eb02`, describes a set of nonnegative
integer bit positions, represented by nonzero 64-bit words in a measured finger
tree. It is not a set whose elements are arbitrary bitvectors.

https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/CSharp/docs/FingerTree/persistent-chunked-bit-set.md

Its normative contract gives O(log c) amortized membership/point edit/rank/select
for c nonzero chunks, and O(c_min log(c_max/c_min+1)) worst-case hedge merge.
Two separated chunk ranges cost O(log c_max), untouched runs are shared, and
enumeration is O(Count+c).

Do not call this baseline linear in the largest bit index or universally linear
in chunk count.

### 5. CanonicalSortedSet already has size-sensitive merge

`src/CSharp/src/Durable7.FingerTree/CanonicalSortedSet.cs`, blob
`7f4923b836d809c5d2db1b2dfabe51d1a47d46e7`, is a policy-canonical
zip-zip-inspired tree. The code documents expected O(log n) point operations
and expected O(m log(n/m+1)) comparisons for join algebra, with identity
pruning for shared ancestry.

https://github.com/VladimirReshetnikov/Durable7/blob/6ca5902dba08d1b8eab5892274f8fcdf875ca73c/src/CSharp/src/Durable7.FingerTree/CanonicalSortedSet.cs

Its ContentHash is a noncryptographic digest: inequality proves distinctness,
equality still requires semantic comparison. It does not supply exact global
hash-consing of independently constructed equal sets.

### 6. ProveIt reviewed families do not duplicate this target

Persistent collections presently list PKGIT, elastic interval map, MonotonePSQ,
and AffineMerge. String indexes list affine/projective tracks, persistent renaming,
ContextDelta, substring Hamming oracles, and window substring indexes.
The design catalog's other families concern sequences, distributions, geometry,
range queries, graph queries, and sparse deviations.

https://github.com/VladimirReshetnikov/ProveIt/blob/2ecaebad05609d98301325ada751e364b54c0ebe/docs/design/README.md

## Defensible direction relative to these repositories

A useful addition is an arbitrary-length bitstring set with explicit end-of-string
semantics, word-packed key access, no fingerprint correctness assumption, fully
persistent branching and algebra, and precise structural-frontier plus key-I/O
bounds. Exact canonical interning can make independent construction share equal
nodes, unlike the cited repository implementations; however hash-consing and
canonical Patricia tries are established techniques. A claim of novelty needs
a specific new theorem/operation/combination and should not equate implementation
absence in Durable7 with global novelty.

