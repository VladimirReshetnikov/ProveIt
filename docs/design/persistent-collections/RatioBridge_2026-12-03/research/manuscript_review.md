# Independent manuscript and implementation review

Reviewed `paper/ratio_bridge.tex` and `code/ratio_bridge.py` on 2026-12-03 after the main manuscript was drafted. This review reports targeted mathematical and asymptotic findings; it does not certify global novelty or constitute a formal proof assistant check.

**Final disposition:** All six corrections and precision recommendations below
have been incorporated into the delivered manuscript. The final verification
run passed all 18 tests and checked 6,147 complete sampling laws; its hashes
match the delivered implementation and tests. A final independent artifact
check found no delivery blocker. The review below is preserved as the record
of findings and their reasoning; none of its recommendations remains open.
See `final_validation.md` for the final artifact checks.

## Verdict

The main construction and proofs are sound under the stated fixed-coordinate, nonnegative-rational, exact-Bernoulli model. I found no substantive error in the implemented frontier traversal, run coalescing, exact interval sampling, likelihood-spectrum sampling, or additional-retention bound.

The two meaningful presentation/proof gaps encountered during review were the padded-endpoint definition and the conditioning required for certified old samples. The parent corrected both while this review was in progress. The remaining recommendations below are small precision fixes.

## Corrections and disposition

### 1. Padded endpoint definition — corrected in the reviewed manuscript

The earlier definition of b as an unspecified number of “interior coordinate boundaries” could omit the boundary n when n<N. For example, n=5 and an assignment at coordinate 4 can reconstruct the padded subtree [4,8), even though the only public interior cut 4 is not strictly inside that subtree.

The revised theorem correctly defines b using endpoints inside (0,N), includes n for nonglobal operations ending there, and treats full public [0,n) scaling as the implemented [0,N) scaling. The unmarked-subtree proof is now valid; b<=2k and both the frontier and run bounds remain valid.

### 2. Conditional source-sample law — corrected in the reviewed manuscript/code

The refresh theorem now requires X~P conditional on the fixed pair/index. This prevents an incorrect interpretation when Q is selected adaptively after observing X. The prose and implementation documentation also distinguish support validation from certification of a distributional law.

The theorem's cost O(log(r+1)+delta log(n+1)) remains correct under that contract and fresh sampling randomness.

### 3. Storage units — recommended terminology correction

The main theorem currently says “O(r) extra words,” while the computational-model section correctly declines to assume that arbitrary rational numbers fit in a machine word.

Prefer “O(r) additional rational/coordinate records” or define algebraic storage cells explicitly. A suitable cost-model sentence is:

> Space bounds count retained exact rational fields, coordinate fields, and references; their bit storage additionally depends on operand bit lengths.

The implementation genuinely retains O(r) such fields beyond its two input roots. This is a wording issue, not a hidden O(F) retention problem.

### 4. Completely general homogeneous kernels — recommended domain qualification

For arbitrary extended-valued h, append “whenever the displayed sums are well-defined” to the theorem. Otherwise pathological h can yield an undefined +infinity-minus-infinity sum.

The named f-divergences and statistics are unaffected. The proof may sum over positive conditional weights and use h(0,0)=0 for zero atoms, avoiding any informal zero-times-infinity ambiguity.

### 5. Mixture terminology — minor recommended edit

In the mixture proof, replace “common-residual draw” with “common-mass draw” or “draw from the common law.” The formula and sampling algorithm are correct; the existing phrase unnecessarily mixes the common and residual measures.

### 6. One-sided conditional laws — optional precision edit

The quotient introduction says that the conditional law given a run is the same “under both hypotheses.” On a one-sided run, one of those conditioning events has zero mass. The factorization lemma already handles this correctly.

A precise alternative is:

> The two restrictions share a common conditional kernel; where both run masses are positive, their ordinary conditional laws coincide.

No theorem depends on the informal wording.

## Implementation checks

### Persistent updates

- Separate immutable Core and scalar Ref objects preserve a direct proportionality certificate under whole-subtree scaling.
- Effective-child propagation multiplies scalars and never divides by an ancestral scale, so a point assignment can recover positive mass beneath a previously zeroed subtree.
- The identity shortcuts in point/range updates are semantically valid even when effective child handles were temporarily allocated.
- Padded coordinates remain zero because public indices and intervals are bounded by n.

### Synchronization and coalescing

- The comparison is aligned by a fixed dyadic skeleton.
- Shared-core identity is sufficient for proportionality; one-sided zero mass is also a sound stopping certificate because all weights are nonnegative.
- The universal leaf core guarantees termination and exact leaf fallback.
- Both-zero blocks are omitted, and coalescing can bridge only omitted zero-mass gaps.
- Exact cross multiplication merges the correct extended likelihood ratios, including zero and infinity.
- Original core mismatch is never used as evidence of inequality or approximation.
- F is represented by Stats.compare_visits; frontier_size counts emitted nonzero blocks before coalescing. The code README distinguishes these quantities correctly.

### Additional retained space

The completed RatioBridge stores two versions, O(r) runs, O(r) starts, three O(r) prefix arrays, and constant scalar summaries. Neither the traversal closure nor an O(F) frontier list survives construction. Temporary mutable run records have size O(r), and traversal depth is O(log n).

The spectrum stores the bridge, O(r) sorted run indices/ratios, and two O(r) prefix arrays. It does not retain per-coordinate entries or a per-threshold sampler.

All those statements count exact rational fields rather than their bits and exclude the storage reachable from the two original roots.

### Exact conditional interval sampling

Version.sample_mass_interval performs the stated one-path mass-interval descent:

- it intersects the current raw mass window with each child's CDF interval;
- deterministic branches occur when the window is entirely within one child;
- otherwise the exact Bernoulli probability is the left intersection length divided by the current window length;
- right-child descent translates the mass window correctly.

Thus the selected leaf has probability equal to its CDF-intersection mass divided by the requested window mass. For cached run offsets, windows end at atom boundaries and recover the required conditional run law. No common denominator for all coordinates is needed.

### Coupling and refresh

- Common and both residual arrays have exactly the required masses.
- The common branch samples only runs with positive P and Q mass.
- The mismatch branch samples from disjoint positive residual supports.
- Certified refresh avoids the atom-weight read; checked refresh explicitly pays for it.
- A retained sample's probability ratio is read from the run, and a rejected sample uses the Q residual.
- The implementation's mixture sampler matches the atomwise common-measure identity, including equal parameters, reversed parameter order, zero overlap, and identical endpoints.

### Sorted spectrum

- Finite ratios are sorted exactly as Fraction values; Q=0 runs are placed after them as infinity, without numerical sentinels.
- The threshold cut excludes ratio-equal runs from the positive residual, so every residual suffix weight is nonnegative.
- A suffix mass is computed from two existing prefix arrays in constant arithmetic.
- Binary Bernoulli descent therefore samples the correct run without allocating threshold-specific arrays.
- Sampling inside the selected run through P is valid since every selected positive-residual run has positive P mass and the residual is proportional to P there.
- Overlap sampling correctly splits between the lower P-weighted part and upper Q-weighted part.
- Zero-measure requests raise an explicit error.

## Asymptotic proof checks

The boundary-path count yields O(1+b log(1+N/b)) synchronization visits. The padded definition gives b<=2k and N<2n, hence the stated O(1+k log(1+n/k)) bound, capped automatically at O(n). Point assignments are singleton exceptions in the coalesced-cell proof, so arbitrary assignment into an originally zero atom does not break r<=2k+1.

Canceled histories correctly remain outside any guarantee based only on r or TV. Independent equal trees can still require Theta(n) work before coalescing to one run. The manuscript explicitly acknowledges this.

The basic index build is O(F), while sorted-spectrum preparation separately costs O(r log(r+1)). Newly supplied homogeneous kernels require O(r) evaluations. Prefix sampling and conditional lifts have logarithmic depth. The expected refresh bound properly charges the expensive lift only on the mismatch event of probability delta.

The paper correctly distinguishes direct residual access from generic maximal coupling, whose unconditional expected number of marginal-oracle units is already constant. Its comparison does not misstate the conditional 1/delta rejection cost as an unconditional expectation.

## Validation scope observed

The test harness symbolically enumerates the Bernoulli decision trees of samplers and compares their full probability mass functions with independent Fraction oracles. It also checks each retained run's atomwise proportionality, exact mass, exact CDF offsets, disjointness, and coalescing.

I inspected these mechanisms to confirm that the advertised “exact distribution checks” are stronger than empirical frequency tests. I did not duplicate the parent's test execution; the suite should be rerun after the final public-method/documentation edits already in progress.

## Release recommendation

After the small terminology/domain qualifications above and the final test rerun, I have no mathematical or asymptotic blocker to delivering this manuscript as a scoped research design with its stated primary-source comparison and novelty limitations.

