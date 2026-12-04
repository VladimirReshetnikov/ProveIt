# Independent mathematical and contract review

Reviewed `paper/turnover.tex` through the exactness section and `code/turnover.py`, including the dense fallback. No paper or implementation edits were made by this reviewer.

## Verdict

**Final status: PASS. All six findings below have been resolved and independently rechecked.** The final-turnover theorem, linear-work dense safeguard, persistence argument, single-group coupling optimality, monotone sweep, relative-perturbation bound, and exact random-bit comparison argument are mathematically sound in the stated scalar-operation model. The original findings are retained below as a historical audit trail; they are not outstanding issues in the final artifact. See the final resolution section for the verified changes.

## Original findings (all resolved)

1. **Build implementation does not currently have the advertised deterministic worst-case bound.** `Version.build` inserts all integer keys into a Python dictionary and later tests membership in `selected_keys`, a set. Valid distinct integer keys can have identical hashes: in this runtime all positive multiples of `sys.hash_info.modulus` have hash zero. Such inputs can cause quadratic hash-table work, although the table advertises an O(n log n) build. This does not affect transactions, which use deterministic AVL traversal. Recommended fix: validate a list of pairs, sort by key and detect adjacent duplicate keys, sort by `(score,key)`, split at k, key-sort the two partitions, and build their balanced trees without dictionaries or sets. Alternatively, explicitly qualify the reference builder as hash-based and distinguish it from the deterministic mathematical builder.

2. **TeX control character in the multiplier-spread definition.** At the reviewed line 610, the source contains a literal byte 12 followed by `rac`, rather than the LaTeX command `\\frac`. A scan found no other non-tab control character in the manuscript at review time. Replace it before compiling and inspect that displayed formula in the PDF.

3. **Dense budget rounding differs between text and code.** The text allows at most floor(n/L_n) provisional exchanges. The code tests `swaps * (n + 1).bit_length() >= n` before the next exchange, so it permits ceil(n/L_n) exchanges. Since `(n + 1).bit_length()` equals L_n for nonnegative integer n, either rounding proves the same asymptotic result. Align the manuscript with the implementation (ceil is simplest), and use the corresponding strict inequality in the proof.

4. **Abstract overstates the action family.** “Whole-universe strictly increasing transformations ... take O(1)” should say “common positive-affine transformations” or “supported strictly increasing transformations.” Arbitrary strictly increasing functions do not automatically have constant-size, constant-cost compositions. The body gives the correct restriction.

5. **Empty-group edge case in the sweep work bound.** If G is represented by r=0 intervals, q explicit transactions still require O(q) overhead even though qr=0 and no member changes. State the trajectory cost as `O(q + (qr + min(k,n-k,g,n-g)) L_n + 1)`, or explicitly assume r>=1 and handle an empty group separately. For nonempty represented groups, the current expression is correct.

6. **Minor representation clarification.** When a group is represented by several intervals, say “disjoint key intervals” (or require a union decomposition) so the same group multiplier is not inadvertently applied several times on overlaps. Individual transactions may of course contain overlapping intervals with their already stated sequential semantics.

## Why the main bounds pass

- Two key-ordered trees retain exactly the old membership throughout the action phase, while both receive every range action. Thus their stored scores at commit are exactly the transaction's final scores.
- If the selected partition is wrong, its maximum is outside the final top-k, while the complement's minimum is inside the final top-k. Every swap therefore repairs one final error, and no swapped record needs to move again. The count is exactly d and does not depend on intermediate membership changes.
- Range updates visit only the paths containing the two interval boundaries and a constant number of siblings at each level. Positive-affine actions preserve the full `(score,key)` priority order, including stable key ordering among equal scores. Zero and negative slopes are correctly excluded.
- Path copying and tag pushing precede rotations, deletion, and insertion. A newly attached record therefore never inherits an old subtree action. Reads carry ancestor tags and do not alter tree nodes.
- `_dense_repair` correctly uses saved transformed **pre-repair** roots. Their partition flags are old membership, and their scores are final scores. It discards provisional lists and returns the true old-to-final changes exactly once.
- Dense repair merges already key-sorted traversals, performs standard deterministic group-of-five selection on total priority pairs, filters in key order, and builds fresh balanced trees. These are O(n) operations and O(n) auxiliary space. Ties in score do not threaten selecting exactly k because keys are distinct.
- With a ceil(n/L_n) budget, any rebuilding path has d > ceil(n/L_n), so dL_n > n. Provisional swaps cost O(n+L_n), and rebuilding costs O(n). If it finishes before rebuilding, dL_n is O(n+L_n). This yields the claimed O(1+bL_n+min(dL_n,n)) bound, including constant-size cases.

## Sampling and exactness checks

- The exponential-race argument proves successive PPSWOR, and the three-item example correctly distinguishes it from product-weight sampling.
- One-group scaling gives coordinatewise nested inclusion indicators. The resulting expected overlap reaches the classical coordinatewise upper bound, proving optimal expected turnover and arbitrary fixed nonnegative item costs. The manuscript correctly avoids stronger claims about variance or equality probability.
- The monotone trajectory bound telescopes, including the refined cap min(k,n-k,g,n-g). The three-item counterexample to arbitrary-reweighting optimality and the adaptive-weight counterexample have correct arithmetic.
- The drift proof correctly uses the kth other-item threshold, independence of an item's clock from that threshold, and concavity of the exponential CDF. Boundary cardinalities are explicitly handled.
- The integer-power comparator is exact and almost surely terminating for independent uniforms with positive rational coefficients. The same-seed case is explicitly handled, and the countable-union argument also covers adaptively selected rational coefficients. This does not restore sampling marginals for adaptive weights, as correctly stated.
- Random-bit cache refinement preserves logical version values. The manuscript properly separates this from physical immutability and excludes concurrent unsynchronized cache access from the reference contract.
- Scalar arithmetic costs, bit costs, and PRNG versus ideal independent bits are separated clearly.

The existing differential tests already cover dense fallback and pending tags. This review did not repeat the full test suite; its additional runtime check only confirmed the integer-hash collision family relevant to item 1.

## Final follow-up verification and resolution

Read the final manuscript and relevant implementation changes after all corrections were applied. The final related-work, application, limitation, and reproduction sections introduce no additional mathematical or contract issue identified by this review.

1. **Deterministic construction: resolved.** `Version.build` now validates a list, sorts by key, detects adjacent duplicates, sorts by total priority, splits at k, and key-sorts each partition before balanced-tree construction. It contains no dictionary or set construction or membership tests. The weighted exact-sampler wrapper also constructs a list of `(key, ExactClock)` pairs before calling this builder. The O(n log n) scalar-operation construction bound is now supported by the implementation. The added test covers 129 distinct colliding integer keys, a subsequent transaction, and duplicate-key rejection.

2. **TeX formula: resolved.** The multiplier-spread formula now contains the correct LaTeX fraction command. A fresh byte-level scan found no unexpected control characters in the completed manuscript.

3. **Dense budget: resolved.** Both the algorithm description and proof use ceil(n/L_n), matching the code. Rebuilding is entered only when the certificate still fails after that budget, so the proof correctly uses d > ceil(n/L_n). The stated dense bound is unchanged and valid.

4. **Abstract action contract: resolved.** The abstract now states that common positive-affine transformations and forks take O(1), consistent with the implemented tag family.

5. **Sweep overhead: resolved.** The theorem now includes the additive q term, giving O(1 + q + (qr + min(k,n-k,g,n-g)) L_n). This covers q explicit empty-group transactions.

6. **Group representation: resolved.** The introduction, sampling discussion, and sweep theorem specify disjoint key intervals. Sequential overlapping operations remain correctly supported under the transaction contract.

The reproduction command for the exact sampler uses its actual `--trials` and `--output` options; the implementation also exposes `--seed` with a documented reproducible default. No additional broad test run was performed during this follow-up; the parent agent is running the final combined suite. This review's final conclusion is that no unresolved mathematical or contract defect was found within the reviewed scope. Historical novelty and performance outside the stated scalar-operation model remain explicitly qualified in the manuscript.
