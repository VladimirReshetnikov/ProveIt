# Independent CDFBridge implementation and proof audit

Date: 2026-12-03. This audit was performed independently of the implementation author and its `eager_compare` reference routine. It is mathematical and executable review, not a machine-checked proof.

## Reproducible checks

Run from the package directory:

```sh
python tests/independent_audit.py > results/independent_audit.json
```

The standard-library-only script uses `fractions.Fraction` throughout, with random seed `985591`. The observed successful run contains:

- **5,162 exact positive-total version-pair comparisons**;
- **744 exhaustive small comparisons** included in that total, comprising all positive weight vectors with entries in `{0,1,2}` for support sizes one, two, and three, compared in every ordered pair;
- **1,400 branching edits**, choosing retained parents and mixing assignment, interval scaling, and global scaling;
- **1,183 zero-total comparison rejection checks**;
- branching support sizes **1, 2, 3, 5, 8, 16, and 31**.

The result JSON records the reviewed implementation's SHA-256 digest. All checks passed.

The oracle constructs normalized dense weights from independently maintained tuples, evaluates CDFs and their integrals directly, and computes stop-loss differences by direct sums of the hinge payoffs `max(x-t,0)` at every support threshold. It does not call `eager_compare`. Checking all support thresholds suffices for the stop-loss extrema because these functions are piecewise linear, with their outer values included separately.

The script compares W1, KS, squared CDF L2, signed area, minimum/maximum CDF discrepancy, minimum/maximum integrated-CDF discrepancy, mean differences, minimum/maximum stop-loss discrepancy, and the six first-order/increasing-convex/convex-order booleans. It also checks that earlier versions retain their original weights and that internal cached summaries satisfy their invariants.

The explicit zero-span fixture uses coordinates `[0,1,100,101]`, weights `[2,0,0,1]`, and a descendant with weights `[1,0,0,2]`. Both distributions have zero mass across the large interior gap, but their CDF discrepancy is nonzero there. The exact W1 value is `101/3`. The test confirms that a both-zero terminal block was encountered and that its gap contribution was preserved.

## Code review findings

No correctness defect was found in the reviewed core.

1. Permanent position-specific unit leaf cores make synchronization terminate even for separately built roots in the same arena.
2. Zero effective mass is handled without dividing by it. A version may contain zero mass or have zero total, but probability-law comparisons correctly reject zero totals.
3. A CDF sign change at an atom is handled as a jump. Its outgoing CDF value occupies the following physical gap; the routine does not invent a continuous crossing inside the atom.
4. Weak-sign endpoint cases, including exact zeros and plateaus, may be integrated without a crossing search.
5. Integrated-CDF extrema include both block endpoints. This includes the constant values outside the common support.
6. `mean_p_minus_q = -signed_cdf_area` and the stop-loss formula `mean_p_minus_q + integrated_cdf_difference` have the correct signs.
7. The first-order predicates follow the convention stated in their names: `p_stochastically_le_q` means the random variable from P is stochastically no larger, so its CDF is pointwise at least Q's.
8. Increasing convex order uses a nonpositive maximum stop-loss difference. Convex order additionally checks equality of means.
9. The core uses exact rationals. It makes no floating-point numerical accuracy claim and does not turn arithmetic-operation bounds into constant bit-cost bounds.

## Mathematical complexity review

The main proof in Sections 4--6 of `paper/cdfbridge.tex` withstands the following adversarial checks:

- **Arbitrary branching:** comparisons use immutable cores and scalar handles, with no amortized potential. Reusing an old root does not consume a credit needed by the bound.
- **Repeated edits at the same locations:** the synchronization argument depends on distinct edit boundaries. Copying marked ancestors repeatedly cannot invalidate the unchanged-core certificate on unmarked subtrees.
- **Zero scaling followed by assignments:** ordinary cells remain scalar multiples of the common-ancestor weights; point-assigned positions become singleton cells. No nonzero ratio or invertible scale assumption is needed.
- **Extra logarithm:** only terminal blocks with strict opposite CDF endpoint signs trigger searches. Charging a logarithmic search to every frontier block would be too weak. The proof instead bounds strict crossing blocks through monotonicity cells.
- **Crossing count:** each crossing block contains a strict sign transition of the global CDF discrepancy. Distinct blocks yield distinct transitions. A monotone cell cannot contain two such transitions. Zero plateaus do not invalidate this charging: charge a transition to the cell containing its first subsequent nonzero value.
- **Entropy bound:** crossing subtrees are disjoint, so their sizes sum to at most n. Jensen's inequality bounds their total logarithmic search cost. The root case with no edit boundaries is globally proportional after normalization and terminates in constant time.
- **Large k:** the whole synchronized/refinement traversal is bounded by a constant multiple of the fixed skeleton size, hence O(n). This is consistent with `k log(1+n/k) = Theta(n)` for k at least n.
- **Unrelated roots:** semantic equality alone need not create pointer sharing. Correctness holds, but the query can take linear time; the theorem must remain structural/history-sensitive.

## Presentation cautions

The implementation returns scalar metrics and order predicates; it does **not** return witness indices. Witness recovery is a possible augmentation, not implemented functionality in the reviewed file. General fixed-degree CDF moments beyond degree two are likewise an optional theoretical extension; the prototype stores degrees zero, one, and two.

The results are not a theorem that this is optimal among all possible dynamic transport structures, nor proof of worldwide novelty. The contribution is the specified exact cross-version operation set and its proved structural bound.

## Final manuscript review

The complete manuscript was reviewed against the implemented API after local wording corrections. The review found no remaining concrete defect in the main theorem, crossing count, order signs, fixed-degree algebra, or worked example. The baseline lower bound explicitly fixes the mass-only encoding and treats pointer identities as opaque. The pseudocode propagates effective scalars, and the degree-zero geometric moment is preserved under zero scaling. This is a research review and executable audit, not an external peer review or a mechanized proof.
