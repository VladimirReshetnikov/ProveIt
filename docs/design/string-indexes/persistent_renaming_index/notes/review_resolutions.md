# Independent review and resolutions

The implementation, mathematical reduction, prior-art attribution, and
manuscript were reviewed separately during preparation. The following
findings were resolved before packaging.

1. **Fixed-origin certificate bisection.** Every slice keeps the original
   window's predecessor threshold and polynomial origin. Re-clipping a
   right half is wrong: aa and ab have separately equivalent one-token
   halves but are not equivalent as whole windows. The code and tests use
   the fixed-origin operation.

2. **Exact certificate after collisions.** The bisection invariant is an
   unequal additive hash tuple. If the left difference is zero, the right
   difference remains nonzero. At the final position an actual canonical
   discrepancy supplies either a one-token type/literal obstruction or a
   two-position equality-relation obstruction. The verifier reads tokens,
   not hashes. Deliberate collision runs exercise this distinction.

3. **Occupied predecessor keys.** Initial O(n log n) space is realized by
   AVL maps over occupied keys, rather than nested implicit coordinate
   segment trees. Transient duplicates carry exact multiplicities.
   Occupied records remain present if modular weights cancel to zero.

4. **Actual traversal time.** Recursive generator forwarding could add
   per-token overhead at every tree depth. Window traversal and inner-map
   iteration now use explicit stacks. This supports the stated
   O(m+log n) extraction and O(n log n) bottom-up build costs.

5. **Python dictionary model.** Expected linear exact mapping scans are
   explicitly conditional on the usual constant-cost dictionary
   assumption. Deterministic Python integer hashing does not guarantee
   it for adversarial integer IDs. The comparison-tree alternative is
   described with O(m log(d+2)+log n) time.

6. **Batch edge cases.** Distinct valid patch positions imply 1≤k≤n.
   The proof now handles an all-no-op batch before expressions divide
   by the remaining changed-row count. It credits established join-based
   bulk operations and does not mislabel repeated single-key setters as
   the proved batch algorithm.

7. **Whole-version comparison.** At left boundary zero, every repeated
   parameter point qualifies. The root caches the complete fingerprint,
   literal channels, and length, giving the stated O(1) comparison.
   Including length is necessary for all-distinct parameter sequences.

8. **Attribution and scope.** The three-row local repair is explicitly
   ForkDistinct's K=1 predecessor-layer fact. Baker and the STACS 2013
   streaming work receive credit for canonical predecessor strings and
   their fingerprints. Storage improvement against rebuilding is stated
   per newly retained version, not as a smaller initial index.

9. **Probability and adaptivity.** The base sample space has q−3 elements.
   The theorem requires independent uniform bases and a compatible input
   model. Internal comparisons are counted; raw diagnostic hashes and
   fixed seeds are not presented as an adversary-resistant guarantee.

The final implementation check passed all eleven test groups. The batch
proof, length-sensitive query bound, fixed-origin obstruction proof, and
first-collision argument were independently read with no remaining
substantive issue identified. These are research reviews and finite tests,
not machine-checked proofs or certification of publication priority.

