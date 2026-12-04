# Claims and implementation status

## Established by the paper's mathematical argument

The paper gives an explicit reduction from a forest differing from one
preprocessed base tree in k current edges to a dynamically maintained
forest on at most 4k+1 virtual vertices. Two query endpoints increase
the upper bound to 4k+5.

The reduction proves:

1. Exact connectivity and directed path-product preservation.
2. At most two new virtual vertices and constant many corridor changes
   for one terminal activation; reverse bounds for deactivation.
3. Exact removal of support when edits return to baseline.
4. Atomic rejection of cycles, including attempted base-edge restoration
   after a rerouting link.
5. Component count: 1 + deleted_base_edges - added_nonbase_edges.
6. A mutable O(log(k+2)) index using a standard deterministic worst-case
   top-tree implementation.
7. Full persistence in O(log²(k+2)) time and new cells via a persistent
   map of all live mutable records.

These bounds use a word-RAM and constant-size labels with constant-time
monoid product/equality. Static directed path queries cost O(1) after
O(n log(n+1)) preprocessing, for which an explicit centroid construction
is included.

## Implemented and tested

| Artifact | Scope |
|---|---|
| src/anchorforest.py | Full immutable integer-weighted scenario semantics, persistent AVL maps, incremental virtual geometry, exact restoration, cycle checks, path sums and explicit paths |
| src/monoid_oracle.py | General static directed monoid path oracle with actual sparse-table LCA and packed centroid product arrays |
| src/persistent_memory.py | Frozen live-record address map, allocation, read/write, retirement, branch-local resolution |
| tests/verify_virtual_locality.py | Independent all-pairs-LCA reconstruction and exhaustive comparison with local insertion/deletion |
| tests/verify_centroid_monoid.py | Independent noncommutative static-oracle audit |
| Other tests | Independent full-graph oracle, branching, restoration, dense support, invalid inputs, memory history |

The forest reference's compressed graph uses temporary Python dictionaries
and sets. It performs O(k+log(k+2)) work when those operations are counted
at unit cost; it makes no deterministic worst-case hashing guarantee.
Replacing temporary containers by comparison maps gives
O((k+1)log(k+2)) without the fast dynamic-tree backend.
Python big-integer bit costs are also additional.

The generic memory adapter is tested separately. The forest reference
uses directly immutable AVL state and does not route a top-tree
implementation through that adapter.

## Not implemented or claimed

- The deterministic worst-case top-tree backend needed for the paper's
  logarithmic scenario latency.
- A production nine-language Durable7 port.
- Lean or Rocq formal verification.
- A global first-in-literature or optimality theorem.
- An improvement for unrestricted dense dynamic forests.
- General cyclic-graph connectivity or shortest paths.
- Whole-component mass, diameter, or nearest-vertex queries from the
  path-only compressed representation.
- Constant-time rebasing or merging arbitrary scenarios.

Finite tests support the executable and local lemmas. They do not prove
the asymptotic theorem; its dependency is the cited top-tree theorem
together with the explicit reduction and memory-simulation proofs.
