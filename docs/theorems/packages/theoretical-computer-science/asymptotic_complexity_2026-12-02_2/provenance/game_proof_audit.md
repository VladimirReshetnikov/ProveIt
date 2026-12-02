# Internal proof review

The new game theorem has been checked for the following quantifier and
complexity issues.

1. Universal layers quantify over every pure action pair at the current
   state. Averaging preserves the lower-layer probability bound, so the
   hitting estimate applies to arbitrary history-dependent randomized
   strategies, with no lower bound on their action probabilities.
2. A stalled complement is closed under one selected pure pair at each of
   its states. This is an explicit failure witness for the chosen reference.
   Conversely successful layers force all states to reach the reference
   under every pure stationary pair. Testing all targets yields full
   irreducibility, while testing one suffices for the stronger main result.
3. The hitting estimate depends exponentially on small probabilities as a
   numerical value. Only its binary length enters the algorithm. Parameters
   are selected by integer comparisons, not by a loop of length H.
4. Discounted values are nonnegative and bounded by 1/alpha after reward
   normalization. These facts justify the first-hitting comparisons. For a
   common reference, both Max's lower and Min's upper stopping comparisons
   are needed, yielding span at most 2H; full irreducibility gives H.
5. The normalized discounted operator preserves the whole cube [-1,1]^n
   and has contraction gap exactly bounded below by alpha=2^-b. Thus the
   imported theorem has the required domain and parameterization.
6. Approximating normalized value to K=b+k+4 bits gives unnormalized error
   at most 2^(-k-4). Residual span is at most alpha*span_bound+4*error.
7. Matrix-game saddle LPs give both strategies and exact rational certificate
   inequalities. Bounds on LP solution sizes ensure polynomial output length.
8. The gain--bias inequalities telescope, with bounded martingale
   differences giving pathwise liminf/limsup guarantees. No interchange of
   expectation with liminf is assumed.
9. Arbitrarily narrow certificates establish common value and determinacy
   within this class without importing a general mean-payoff determinacy
   theorem. One-state games and constant rewards are handled separately.
10. Exact irrational values are possible even with all transition entries
    at least 1/4. The algorithm claims approximation and certificates, not
    exact value comparison, strong polynomiality, or a result for all
    concurrent mean-payoff games.

# Independent tensor-note audit

The sharp matrix-batch constant and rigidity notes were independently read.
The determinant density, elementary integral, forward/reverse compact
Gaussian localization, boundary grid mass, integer rounding error, and
rank-weighted rigidity argument were found sound. One effectivity sentence
was flagged: checking an inequality at a single threshold L_j does not by
itself certify every larger L. The main sharp-limit theorem and explicit
optimal subsequence do not depend on that sentence. The parent was advised
to remove that claim or supply effective uniform thresholds.
