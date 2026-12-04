# Independent review and verification notes

## Mathematical checks

Three parallel reviews contributed to the repository survey, candidate development, proof audit, implementation, and independent tests. These are reviews within the same AI-assisted research process, not external peer review.

The following arguments were checked independently:

1. **Inverse coordinates.** Adjacent transposition `T(l,m,r)` is inverted by `T(l,l+r-m,r)`. Replaying inverse edits from A to the common ancestor and forward edits to B remains valid after relabeling A by its current ranks.
2. **Boundary budget.** A reversal cuts at most two leaves; a transposition cuts at most three. Internal balancing does not create additional sequence leaves. Thus a path of k edits gives at most `min(n,1+3k)` nonempty relative runs.
3. **Persistent AVL complexity.** Join descends a taller spine. Split joins telescope over monotonically increasing prefix/suffix heights, so split is O(log r), not O(log² r). Lazy reversal exposure has constant cost. These are worst-case arguments, without amortized credits reused by branches.
4. **Weighted inversions and LCS.** A run's value interval is disjoint from all others. Cross-run inversions therefore contribute the product of lengths or zero. Forward-run LCS capacity is its length; reverse-run capacity is one. The interval-rank weighted LIS exactly captures compatibility.
5. **Composition.** Each intermediate partition boundary cuts at most one image interval, proving the additive `r+s-1` refinement bound for nonempty orders.
6. **Histogram quantiles.** Alternating parity heights handle enormous supports, negative coordinates, zero height for one parity, odd final segments, and selection with multiplicity. Absolute folding includes zero once.
7. **Top-prefix overlap.** Maxima of the two ranks contribute at most two ordinary intervals per signed run, giving the O(log r) equal-prefix query.
8. **Fallback.** The parent traversal visits at most n edges before explicit materialization. The stated `min(k,n)` bound does not require computing the true k on fallback.
9. **Space.** O(k) live workspace assumes reclaiming unreachable temporary nodes or using a mutable query-local rope. Cumulative immutable-node allocations can be O(k log k) and are reported separately.

## Corrections made during review

- Clarified that a compressed LCS witness is a list of position intervals. Retrieving actual IDs adds ordinary rope-range access cost; the prototype does not expose an unimplemented constant-overhead extraction API.
- Corrected the window-intersection rectangle to match graph coordinates `(B_position,A_position)`.
- Replaced an input-keyed Python dictionary in histogram event aggregation by a flat sorted event list and linear grouping. This removes an adversarial hash-collision loophole in the **deterministic worst-case** construction claim. No input-sized hash table remains in the analytics implementation.
- Explicitly restricted the `r+s-1` formula to nonempty orders; empty composition returns no runs.
- Qualified the classical explicit-input baselines: O(n log n) is conventional, not a universal optimum for every metric or machine model.

## Executed validation

The final suite contains 17 test methods, with:

- All 874 permutations of sizes 0 through 6, each under two signed-run encodings.
- Independent quadratic inversion counting and ordinary two-string LCS dynamic programming.
- Literal displacement multisets and exact quantile/CDF checks.
- Every small reversal/transposition and its inverse; retained roots and AVL metadata checked.
- 420 random branching edits and 900 cross-version comparisons against materialized IDs.
- 618 exhaustive small bridge compositions and 300 longer compressed compositions.
- 300 weighted parity-histogram instances.
- Prefix-maxima, top-cutoff overlap, arbitrary window overlap, empty cases, invalid ranges, cross-history rejection, and cancellation fallback.
- Whole reversal and rotation at n=10^18, including exact huge integer formulas and prefix turnover.
- Controlled population scaling with equal compiler structural counters.

The recorded full test output is `results/validation.txt`. Generated experiment data are in `results/experiments.json` and the corresponding CSV files. A further development-stage core audit checked 9,600 branching edits and 744 bridges, but those ad hoc checks are not used as the package's reproducible evidence; the delivered suite and scripts are the reproducible record.

## Remaining limitations

There is no claim of machine-checked proof, independent external peer review, production hardening, integration into Durable7, or exhaustive priority certification. The population is fixed, IDs unique, histories have one parent per version, and k is recorded path length. Payload extraction and explicit result enumeration have their own output costs. Arbitrary weights do not inherit the uniform displacement-histogram theorem.
