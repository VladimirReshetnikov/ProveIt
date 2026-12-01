# Proof and provenance audit

Research draft dated November 30, 2026.

## Claim boundaries

The new arguments proposed in this package are the deterministic support-budget
bound, its four-state information consequence, exact capacity-greedy selection,
and the explicit random-environment application. The universal constants are
not optimized. Novelty was investigated through targeted searches and direct
inspection of the closest sources; priority and breakthrough status are not
certified.

The finite-capacity arguments are unconditional. Probabilistic conclusions
depend on the precise posterior-class statement of OpenAI Proposition 3.2,
which the user instructed us to accept. Kang's quantitative comparison is
an existing theorem derived from that statement. The paper does not silently
assume that ordinary subadditivity alone implies a capacity criterion.

Three separate AI collaborators reviewed the finite proofs, environmental
argument, and computational artifacts. These are independent checking passes
within the same AI workflow, not human peer review or proof-assistant
verification.

## Mathematical checkpoints

### Information normalization

The paper uses I = (4/3) E||posterior - uniform||² and m = 3I.
A perfect observation gives I = 1, while a single endpoint gives exactly
the product A of squared ancestral eigenvalues. Shannon mutual information
in nats lies between 3I/8 and 3I. No constant-factor claim for a vanishing
total-variation advantage is made.

### Finite reduction of the imported theorem

Selected terminals are extended by perfect infinite rays. Once the level
passes the largest original terminal depth, the observed sigma-field equals
the finite selected-terminal sigma-field. The new edge costs are zero.
Thus the infinite comparison becomes the stated finite comparison without
an interchange of unrelated limits.

### Quantile rounding

Depth-first ordering makes every descendant leaf set a contiguous interval.
Placing k evenly spaced midpoint quantiles into the optimal flow intervals
produces at most k distinct selected leaves. Every edge-flow discrepancy is
at most 1/k simultaneously. Zero-mass intervals cause no difficulty.

Pathwise Minkowski gives the harmonic lower bound. The upper bound follows
from a leaf atom of mass at least 1/k. Equal root-terminal total costs are
needed only for the common D upper bound. Nonnegative costs, including zero,
are permitted. The D = 0 case is separated.

### Constants in the observation theorem

The imported constant is exactly

    kappa = 2000000 / 3027081081 > 1/1600.

With t = min(m_full, 3kA), the proof bounds C^(-1) < 40/t,
D/k <= 3/t, and 1 <= 9/t². Therefore the denominator is less than
sqrt(1858)/t < 44/t. The resulting ratio 1/880000 is stronger than
the stated 10^(-6). This uses the normalized information convention
consistently.

### Greedy selection

The branch transformation x/sqrt(1+a x²) is strictly increasing and
concave for a > 0. Applying it to a nondecreasing discretely concave
budget sequence preserves discrete concavity. The parent optimum is
obtained by merging the nonincreasing marginal lists of its branches.

To identify actual leaf-greedy with this budget allocation, all ancestor
maps are strictly increasing, so the best candidate within a subtree is
also its best local capacity increment. Induction proves every prefix
optimal, with arbitrary ties. The formal infinite capacity of a selected
leaf is handled by its positive incoming edge. Budgets saturate at the
total number of terminals.

The information comparison uses sqrt(kappa^(-1)+9) < 41, giving an
approximation ratio exceeding 1/820000. The algorithm is exact for
capacity and only a universal approximation for posterior information.
Complexity counts real arithmetic, square roots, and comparisons; it
does not assert polynomial exact bit complexity.

### General nonlinear exponent

The branch map x(1+a x^s)^(-1/s) is increasing and concave for every
s > 0. Consequently the greedy result extends to every such s. The
quantile/Minkowski sparsification proof requires s >= 1. No additional
broadcasting-model comparison is inferred.

### Critical random environment

The drift starts at zero by subtracting its value at a sufficiently
large fixed offset. Its increments make all channel eigenvalues lie
uniformly inside (0,1). The environment is common to a generation,
independent of the root, and known to the observer.

Uniform flow exactly minimizes the weighted energy on a spherical tree:

    E_n = sum_{j <= n} (1 - lambda_j^4) B_j^(-2).

The channel ceiling makes this comparable with sum B_j^(-2).
The EFKP integral reduces to

    integral u^(1/2-c) (log u)^(-b) du.

In the divergent regime, infinitely many boundary crossings keep
individual series terms bounded away from zero. In the convergent
regime, one must use a strictly narrower *convergent* upper-class
boundary. Its separation grows faster than log n, giving actual
summability. Merely proving eventual positivity would not suffice.

The fixed time offset contributes O(1), so both equality cases are
preserved. Each almost-sure assertion fixes the parameters first. The
positive retained information and sensor-budget constants may depend on
the realized environment.

The expected scalar B_n grows exponentially in both phases. This does
not establish anything about inference with an unobserved environment.
The sparse budget is a vanishing fraction of a level but has the same
leading exponential growth rate as the full level.

## Computation and what it checks

The standard-library verifier uses seed 20261130. The packaged output
records:

| Check | Number | Arithmetic |
|---|---:|---|
| Random finite trees | 160 | Exact rational channels |
| Greedy budgets versus all subsets | 780 | Floating capacity recursion |
| Quantile discrepancy and energy inequalities | 1920 | Exact Fraction arithmetic |
| Posterior subsets in five standard examples | 88 | Exact Fraction arithmetic |
| Counterexample capacities | 6 | Certified rational intervals |
| Counterexample posterior comparison | 2 | Exact Fraction arithmetic |

The capacity-greedy discrepancy is tested at tolerance 10^(-11);
the reported maximum is zero at the implemented precision.
The randomly tested trees have two to eight leaves. Each quantile
case tests all edge discrepancies and an exact squared form of the
Minkowski energy inequality. The random flows used for this check need
not minimize energy; the rounding inequality holds for any input flow.

Posterior information is calculated by summing every observed color
assignment and propagating exact likelihood messages. The example
inequalities and one-leaf normalization are checked exactly.

For the four-leaf counterexample, integer square roots bracket each
positive rational square root between consecutive multiples of 2^(-80).
Monotonicity propagates these bounds through the capacity recursion.
The winning pair's lower bound exceeds every other pair's upper bound.
All six intervals are included in verification.json.

The program refuses optimized Python execution because assertions are
the checks. These finite computations do not verify the repository
posterior inequality, an infinite limit theorem, or global novelty.

## Source and novelty decisions

All three user-supplied repositories were surveyed. The proof developed
here uses the OpenAI four-state reconstruction family; neither the
Anthropic results nor the Axiom ERH theorem is a logical dependency.
Their precise inspected repository pins are recorded in sources.json.

Several initially plausible extensions were rejected as novelty claims
after locating prior work. In particular, Long's heterogeneous-channel
and spherical criteria and Kang's variable-channel weighted theorem
are explicitly credited. The EFKP thresholds and concave allocation
principle are also established results.

The bounded search found no exact prior statement of the proposed
all-budget four-state theorem or the explicit environmental model and
its observation-cost conclusion. Further specialist review would be
needed to establish priority or assess the result's eventual significance.
