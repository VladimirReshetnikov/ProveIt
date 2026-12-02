# Independent arithmetic-agent proof review

Reviewed the live main manuscript and `sections/critical.tex`, `sections/ewens.tex` after developing the original endpoint argument. This is a mathematical review, not kernel verification.

## Findings

- The common finite-alphabet critical theorem is valid with the stated independent Beta(1,theta) stick construction. All constant digit sequences force the alphabet A into every set.
- At criticality, treating theta log|A|<=1 as active gives at least two active coordinates. The pooled centered Poisson covering cost has arbitrarily deep negative excursions. Zero Hausdorff measure at dimension k-1 is sufficient for the conditional Lipschitz-image exclusion.
- Conditioning on full generating environments, as the manuscript now does, is essential because the compact set alone need not determine its Poisson clock. The current wording handles this correctly.
- Interior transversality automatically forces U_i<=1-3delta/4. Hence the possible beta-density singularity at U_i=1 causes no loss, and no artificial lower cutoff at U_i=0 is needed.
- The infimum over scales is valid: conditional bounds hold at every rational scale, and rational times recover the infimum of the piecewise linear process, including limits just before upward jumps. The proof does not incorrectly restart or condition at a selected random scale.
- The first-passage Laplace transform and monotonicity bound for G(T) are correct. The stopped martingale has no upward overshoot, and the surviving terminal contribution is bounded by exp(lambda x-qT). The finite-family hypothesis for the compound-Poisson formulation should be explicit.
- The positive-dimensional local lower bound works on both sides of every common alphabet digit. At an internal digit b the right-side affine map has a density positive on A,C>0, A+C<1-b. The left side uses reflected alphabet 1-A and needs no symmetry assumption.
- The localized L2 density proof above the individual threshold correctly replaces the global good-environment indicator by a prefix-measurable event before averaging the next contraction. The resulting exact positive-Lebesgue-measure intersection classification follows by affine averaging and regeneration.
- The critical larger-gauge nullity for the intersection should be stated only when D>0, so the gauge tends to zero. The main theorem does this.
- The Ewens paintbox probability recursion, gamma constant in the n^{-1/2} coupling bound, half-l1 subset-sum bound, and finite-sample transfer are correct. The mean matching-tuple asymptotic has exponent 1+sum(theta_i)-k and the displayed gamma integral constant. The conditional-mean and second-moment lower bounds follow from rare existence and Cauchy--Schwarz; they do not assert typical successful-instance size.
- The squared-prime-predecessor application uses an exact set identity even with repeated prime factors. It does not identify the auxiliary uniform digit measure with the finite uniform-divisor measure. Only support-set convergence is needed.

## Minor manuscript edits reported to parent

1. Make `a finite family` explicit in the compound-Poisson lemma.
2. Add missing `sec:positive-measure` label to the imported section.
3. Repair a corrupted `distinct` subscript in the Ewens paintbox formula (newline followed by `m distinct`).

## Limits

The independent source claims are accepted under the user's premise. This review does not establish global publication priority, produce a Lean kernel proof, prove an optimal geometric avoidance rate, or find an exact Hausdorff gauge. The critical intersection gap and critical Hausdorff measure question are explicitly identified in the motivating ProveIt paper's final research-questions paragraph.
