# Claim and implementation ledger

This file identifies what the artifact establishes, what the executable implementation exercises, and which qualifications belong to the result. The complete mathematical arguments are in `paper/prism_sequences.tex`.

## Main claim

For records `(category, payload)` over `q` fixed categories, maintain one independently balanced stable projection for each member of a family `F`. Let `r = |F|`. An allowed partial category map has an output category or erasure for each input category and must preserve `F` under inverse images.

The defining identities are:

1. **Transformation:** the projection of `f(S)` to output mask `A` equals a length-preserving relabeling of the old projection to `f^-1(A)`.
2. **Concatenation:** the projection of `S ++ T` is the concatenation of the two projections.
3. **Split:** if the current prefix has category counts `c`, the projected prefix length is `sum(c[a] for a in A)`.

The first identity selects a compact survivor tree before applying a lazy total map. The third translates current coordinates consistently across all projections. Eagerly constructing the new root tuple avoids retaining unused old projections as a hidden parent object.

## Implemented worst-case structural bounds

Here `n` and `m` denote current logical lengths. All table entries concern values created by the documented constructors and operations, not manually fabricated raw dataclass instances.

| Operation | Time | New structural space | Status |
| --- | --- | --- | --- |
| Length | `O(1)` | `O(1)` | Implemented |
| Index | `O(log(n + 2))` | `O(log(n + 2))` temporary stack; no tree nodes | Implemented with scalar tag-table reads |
| Global erasing relabeling | `O(q r)` | `O(q r)` | Implemented; at most `r` node copies and no leaf-record reads |
| Pure filtering, full family | `O(r)` | `O(r)` root-pointer words | Implemented; no AVL-node copies |
| Pure filtering, custom admissible family | `O(r log(r + 1))`, within `O(q r)` | `O(r)` root-pointer words | Implemented with closure checking |
| Split | `O(q r log(n + 2))` | `O(q r log(n + 2))` | Implemented |
| Point replacement and endpoint updates | `O(q r log(n + 2))` | Same upper bound | Implemented |
| Range erasing/relabeling | `O(q r log(n + 2))` | Same upper bound | Implemented; boundaries interpreted before the transformation |
| Concatenation | `O(q r log(n + m + 2))` | Same upper bound | Implemented with the sharper height-gap bound below |
| Self-concatenation | `O(q r)` | `O(q r)` | Implemented; inherited AVL behavior |
| Reverse | `O(r)` | `O(r)` constant-sized nodes, with histogram/tag tuple sharing | Implemented |
| Iteration | `O(q(n + 1))` | Traversal storage; output storage only when requested | Implemented |
| Initial construction | `O(q r(n + 1))` | `O(q r(n + 1))` | Implemented |

For concatenation the refined bound sums `q * (1 + abs(h_left - h_right))` over corresponding nonempty projection pairs. Empty joins only return the other root. Corresponding heights within one give `O(q r)` concatenation. Self-concatenation guarantees that condition; equality of the full sequence lengths alone does not.

One retained current version uses at most `O(q r(n + 1))` reachable structural words. This is an upper bound: subtrees and payload references can be shared. It does not bound the total storage of arbitrarily many retained historical versions.

## What improves relative to ordinary finger trees

The operation-level separation is bulk stable category erasure and erasing relabeling. The ordinary scan-based filter has linear cost in its input length; Prism pre-maintains the projected words and routes between their roots. With a fixed small alphabet and fixed family, this gives constant-in-`n` global operations and logarithmic current-coordinate range operations.

This is not a lower bound against all possible augmented finger trees. A compatible acted finger tree could itself serve as the substrate of the projection-family construction. The supplied backend is an immutable strict AVL rope.

The endpoint regression is explicit: ordinary finger trees have constant amortized endpoint updates, while the implemented Prism backend has logarithmic endpoint updates. Projection factors also multiply general structural work and storage.

## Alphabet and policy factors

| Policy family | Roots | Qualification |
| --- | ---: | --- |
| All subsets | `2**q` | Supports every erasing relabeling |
| Suffixes plus empty | `q + 1` | Supports maps nondecreasing in `ERASE < 0 < ... < q-1` |
| Intervals plus empty | `1 + q*(q+1)//2` | Supports a contiguous survivor domain and a monotone or antitone relabeling there |
| Generated closure | `r <= 2**q` | The compiler closes `{empty, full}` under generator preimages |

All runtime maps are checked against the actual family. The theorem's family contains empty and full. The `from_masks` constructor only requires full and permits more restricted custom policies; the supplied standard factories and generated families also contain empty.

Within this one-root-per-projection architecture, allowing every erasing map requires every subset: the survivor domain of an identity-on-`D` erasing map is `D`. This is an architectural minimality statement, **not** an exponential-space lower bound for every possible solution to the abstract problem.

The family compiler is a finite closure computation. The paper gives a deterministic balanced-set bound. The prototype uses Python integer sets during this one-time compilation, so its discovery-set complexity is expected. Normal sequence operations use fixed family indices and deterministic binary search, with direct indices for full families.

## Current size, persistence, and reclamation

Each maintained tree is balanced in its actual projected leaf count. There are no visibility-only leaves, parent-envelope links, operation logs, or nested map-wrapper nodes. Total-map tables compose at existing root shapes. After a severe erasure, public indexing follows the tree for the surviving length.

Every operation path-copies immutable nodes. Persistent branching and self-concatenation require no potential argument in the primary AVL implementation. Old versions retain their own original contents. The resulting version's rope-child graph does not retain removed record leaves merely because those records occurred in the source.

Payload identity and multiplicity are preserved. Payloads are opaque, shared references. Application-level graphs reachable from surviving payloads are not controlled by the data structure. Deep immutability of an arbitrary payload object is not enforced.

Time bounds count logical construction and navigation, excluding garbage collection, synchronous reference-count destruction, payload destructors, and outputting a requested list. CPython can perform linear reclamation when the last source reference is released. Structural experiments retain sources during measured updates.

The word model assumes masks, addresses, and represented lengths fit in machine words. Python accepts larger integers, but the constant-time arithmetic analysis does not then describe bit complexity. Repeated self-concatenation can make logical lengths grow exponentially.

## Implemented features versus theoretical extensions

| Item | Status |
| --- | --- |
| Immutable lazy-tagged AVL ropes | Implemented and independently tested |
| Complete and restricted projection families | Implemented and independently tested |
| Global/range erasure, relabeling, concat, split, local edits, reversal | Implemented and independently tested |
| Arbitrary branching and payload-reference preservation | Implemented and independently tested |
| Histograms, lengths, normalized total-map tags | Implemented |
| Generic payload monoid summaries | Theoretical extension only; absent from prototype |
| Acted finger-tree backend | Conditional backend-lifting result only; absent from prototype |
| Constant amortized endpoint updates | Not a claim of this implementation |
| Machine-checked asymptotic proof | Not supplied |
| Production-ready nine-language Durable7 integration | Not supplied |

## Validation and novelty boundaries

The independent suite checks both a flat sequence model and every stored projection, including effective histograms, AVL balance, order, current coordinate translation, transformed branches, and reachable survivor payloads. Algebraic enumeration checks inverse-image routing and composition independently of the rope implementation. Structural measurements test the absence of sequence-length-dependent tree work in global transformations.

These finite checks support implementation correctness but do not replace the paper's proofs. Counters are not full instruction counts, and elapsed Python timings are not performance guarantees.

The proposed contribution is the coherent projection-family synthesis, inverse-image routing, current-coordinate split, policy compiler, and current-length guarantee. Balanced joins, persistent sharing, histograms, lazy maps, and maintained views are established ingredients. The reviewed sources did not reveal the same operation bundle, but the search is bounded and does not establish universal historical priority. See `SOURCE_AUDIT.md` for the review scope.
