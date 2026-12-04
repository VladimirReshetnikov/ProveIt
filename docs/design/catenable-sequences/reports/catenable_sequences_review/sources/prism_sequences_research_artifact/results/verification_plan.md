# Independent verification plan and completed evidence

The tests in `code/test_prism.py` use flat ordered lists as a separate semantic model. They also decode the implementation's lazy tree fields independently, rather than relying solely on `Prism.to_list`. A successful run is evidence about the supplied implementation; the asymptotic bounds are proved separately in the paper.

## Completed checks

| Category | Coverage |
|---|---|
| Inverse-image composition | 33,100 map-pair/mask cases for alphabets of size 1–3 |
| Erasing-map composition | 498,147 flat semantic cases, all words of length at most 4 |
| Projection routing identity | 63,088 word/map/mask cases |
| Synchronization of split coordinates | 229,044 word/map/cut/mask cases, checking both pieces |
| Exhaustive implementation inputs | 157 source words over alphabets of size 1–3, length at most 4 |
| Erasing and noninjective maps | 8,033 implementation cases, every map into the alphabet plus erasure |
| Split then concatenate | 29,079 cases, every valid cut after the exhaustive transforms |
| Indexed reads after transforms | 21,046 cases |
| Actual implementation map composition | 4,181 map pairs on repeated-class inputs with distinct payloads |
| Pure filters | 1,102 cases; zero tree-node visits and zero AVL-node allocations |
| Restricted-family filters | 28 cases including inadmissible masks |
| Projection-family compiler | 75 singleton-generator cases, compared against exhaustive enumeration of all closed candidate families |
| Compact total-map families | 32 cases using only the empty and full projections |
| Random persistent branching | 12,000 seeded operations, 128 retained branches, sizes up to 256 |
| Sparse surviving outputs | Source sizes 1, 32, 1,024, and 16,384, each reduced to one retained payload |

The random test includes point replacement, pushes and pops at both ends, splits, concatenation of different versions, self-concatenation, erasing and noninjective relabeling, interval transforms, reversal, and indexed access. It checks the source version after every operation and periodically revisits older branches. The seed is recorded in `verification.json`.

## Tree checks

For each inspected projection, the tests compare its decoded records against stable filtering of the flat reference sequence. They check positive lengths, leaf-only payload placement, two nonempty children at internal nodes, cached lengths and heights, AVL balance, valid total lazy maps, cached histograms after tag application, and total histogram mass. Shared subtrees are inspected once per version.

## Adversarial erasure checks

A source with one distinguished class occurrence and many excluded occurrences is transformed to a singleton. Across all four source sizes, the resulting full tree has height 1 and indexed access visits one node. A structural traversal over *all projection roots* reaches exactly the retained payload identity and no erased payload identities. Four singleton leaf nodes may exist because four projections contain the surviving class; these share the same payload.

For this erasing/relabeling operation, the measured counts are identical at every tested source size: 8 projection routes, 4 copied nodes, 8 action calls, no tree-node visits, and no payload reads. Erasing every class performs 8 routes and creates no nodes. A pure filter performs no AVL-node allocations.

The reachability claim concerns references introduced by the sequence structure. It does not constrain arbitrary references inside an application-owned payload, nor independent old versions intentionally retained by the caller. Resource counts exclude garbage-collection or destructor work when old versions are discarded.

## Restricted-family admissibility

For suffix projections, exhaustive enumeration verifies that admissible maps are exactly the nondecreasing maps when erasure is ordered below every label. For alphabets of sizes 1, 2, and 3, respectively, 2, 6, and 20 maps are accepted.

For interval projections, the surviving domain must be an interval and the nonerased map must be nondecreasing or nonincreasing on that interval. Enumeration accepts 2, 9, and 45 maps for those alphabet sizes. Other maps are rejected before a successor is returned.

## Scope

The implementation is a strict AVL backend. These tests do not certify a lazy finger-tree backend or arbitrary monoid measures. Exhaustive testing is finite; the paper's invariants and proofs explain the unbounded operation guarantees. The suite is deterministic and dependency-free, and can be rerun with the command documented at the top of `test_prism.py`.
