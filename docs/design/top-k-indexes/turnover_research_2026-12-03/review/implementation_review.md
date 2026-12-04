# Independent implementation review

Reviewed `code/turnover.py`, its differential tests, `code/exact_sampling.py`, the sampler tests, experiment scripts, and the relevant construction/dense-repair/exact-sampling sections of the paper. This is a source review and finite validation record, not a machine-checked proof.

## Findings

No unresolved semantic defect was found in the reviewed paths.

- **Lazy affine composition:** node scores and extrema already include the node's own lazy action; child scores do not. Both traversals and lookup correctly compose inherited actions outside the node's tag. Partial range updates push before descending. Rotations, deletion, and insertion push the roots whose child relationships change. Positive slopes preserve the complete `(score, stable_key)` ordering, including ties.
- **Dense repair:** the implementation saves the transformed roots before any membership repair. If it switches to median-of-medians rebuilding, it reconstructs from those roots and derives all entering/exiting IDs from their original partition flags. Provisional exchange lists do not leak into the result. The selection threshold is a complete score/key pair, so exactly `k` records pass even with tied scalar scores. The new trees are built in key order, and retained versions remain valid.
- **One documentation alignment item:** the originally reviewed paper said `floor(n/L_n)` exchanges, whereas the implementation's trigger permits `ceil(n/bit_length(n+1))` exchanges before switching if a violation remains. Both give the stated asymptotic bound. This mismatch was reported to the parent for alignment; it is not a correctness defect.
- **Exact scores:** comparison directions and integer exponents agree with `f*(-log U) < g*(-log V)` iff the corresponding powered uniforms are reversed in order. Same-tape equality is handled algebraically, avoiding endless refinement of known equal representations. Different independent tapes are unequal after any rational scaling almost surely. Nonzero score translations are intentionally unsupported by these score objects, while the ordinary rational index supports them.
- **Reproducibility:** a shared seeded bit source reproduces a run given the same code, seed, and refinement/API-call order. Reordering branch exploration can allocate different unresolved pseudorandom tails to an item. This does not affect the ideal independent-bit law by deferred decisions. Applications requiring per-identifier pseudorandom tapes independent of exploration order should supply separate explicitly managed sources. This scope is now documented in `exact_sampling.py`; the empirical JSON records Python version and the reproducibility condition.
- **Randomness and adaptivity:** the ideal fair-bit assumption and the lack of a worst-case bit-cost bound are explicit. Adaptive rational updates preserve almost-sure comparator termination. Fresh PPS marginals conditional on sample-adaptive weights are not claimed.
- **Dependencies:** an AST scan of every Python file in `code/` found only Python standard-library imports and local modules. No third-party Python package is required. The review environment was Python 3.12.16; the stated source-language floor is Python 3.10 because of slotted dataclasses and built-in generic annotations.

## Targeted regression added

Added `test_exact_clocks_through_dense_fallback_with_pending_tags` to the sampler's own test file. It constructs 64 distinct scripted rational uniforms, selects 32 items, applies a pending global factor `3/2`, then scales the outside half by `1/4`. Every selected member changes, forcing the dense fallback after some provisional swaps.

The test checks that the fallback occurred, all 32 final entering and exiting identifiers are correct, both old snapshots remain unchanged, every item's underlying uniform object is retained, final factors are exactly `3/2` or `3/8`, and the rebuilt tree satisfies its full invariants. The targeted test passed. The sampler suite now has 11 tests; the parent is coordinating the final combined run.

## Scope of conclusions

The structural complexity statements count arithmetic, score comparisons, and pointer/tree operations. They do not include a claim that arbitrary rational arithmetic or exact real comparisons have constant bit cost. The tests establish concrete finite behavior and integration, while the paper supplies the asymptotic and probabilistic arguments. The experiment counters compare explicitly named implementations; they are not general data-structure lower bounds or wall-clock speedups.
