# Dependencies and novelty boundary

## Source snapshots

- ProveIt: `5dc8cd904a263e24703890b7ae6e8a9413951bfc`.
- OpenAI Math: `3344da59991ed94f9ba711217b29c1d760badfa6`.
- Research date in the user's timezone: December 1, 2026.

The ProveIt package index and complete result index were obtained and searched, and the `web` directory was inventoried. The relevant family 379 entry and selected tensor packages were read. This is not a claim to have independently audited every proof in the entire collection.

## Mathematical dependency ledger

| Item in the new paper | External dependency | What is established in this archive |
| --- | --- | --- |
| Finite Euclidean spectral evaluations | OpenAI Euclidean-price theorem, Theorem 1.1, accepted as requested | Exact statement of the finite-dimensional portion used |
| Dimension-free entropy coupling and equal-subset assignments | Ideas in the prior tensor-spectrum conversion-gap packet | Full elementary proof using quantiles, binary relative entropy, conditional sampling, and doubly stochastic matrices |
| Arbitrary-color profile realization | Equal-subset assignment estimate | Complete proof for all color pairs, including internal edges |
| Universal source independent of target | Profile realization | Pair-of-colorings enumeration and an exact factor-permutation isomorphism |
| Exact global routing | Prior packet's parallel reversal idea | Complete reversal and edge-disjoint wire-routing proof over every field |
| Border monotonicity | Spectral-point axioms only | Polynomial-power span proof in every characteristic |
| Finite catalytic-border lower bound | Euclidean-price input | Explicit source price, target price, catalyst cancellation, and assistance inequality |
| Growing-r and polynomial-arity hierarchy | Construction plus price lower bound | Uniform constants and the precise order of limits |
| Exact price optimum under one orthant grouping | Euclidean-price input | Coarse-to-fine length inequality, full power-sum argument, and equality construction |
| Universal matching-library lower bound | Elementary linear algebra and counting | Full local-rank argument and exact balanced-coloring count |

The general border-monotonicity mechanism is not claimed as new. The three-group coupling and routing mechanisms are explicitly attributed rather than relabeled as new.

## Closest predecessor and resolved questions

The package `tensor_spectrum_conversion_gap` proves a growing conversion gap invisible after every merging into at most three groups. Its concluding questions (iv) and (v) ask respectively for fixed r > 3 and quantitative border variants with clear spectral-closure and field-extension requirements.

The new source works for every r, including growing r, and for every matching target after any permitted grouping. The lower bound is valid already for algebraic border restriction over the algebraic closure with arbitrary exactly returned catalysts. The exact finite assistance inequality identifies when a common-diagonal overhead can matter.

The old geometric-scale proposition concerns one balanced cut and exponent-level dominance as q grows. The new exact price theorem is finite-q, uniform in the number of components, permits a conversion that combines components, and treats a full orthant quotient with 2^s groups. Its sharpness is for the one specified grouping; equality within the all-r-grouping class is not asserted.

The old component-count observation is the r = 2 instance of the new exact formula. The general even-r formula and its single-component restriction interpretation are the extensions.

## Nearby results checked

- `cubical_tensor_conversion`: precise capacities and entropy corrections for a switched cube; a larger gap against bipartite flattenings, without the new all-r-grouping requirement.
- `simultaneous_crossing_law_2026-11-30` and `partial_transpose_rank`: decomposition and partial-transpose rank problems, distinct from the present tensor restriction question.
- `asymptotic_sum_formula`: three-party matrix multiplication and direct-sum rank formulas.
- The web catalog's OpenAI family 379: Euclidean geometry and its companion applications.
- Wang, Cao, Li, and Gao, arXiv:2611.37796: rank bounds for individual weighted graph tensors based on three-block groupings.
- Christandl, Vrana, and Zuiddam, arXiv:1709.07851: general spectral background.

Targeted public searches for tensor coarsening, grouping, conversion, universal matching sources, and Euclidean spectral obstructions did not identify a previous theorem with the new combination of properties. A negative search result is not a proof of literature-wide novelty. The manuscript therefore presents candidate new extensions, with complete proofs relative to the requested accepted input, and does not claim a named longstanding conjecture has been settled.

## Scope that affects interpretation

- A selected source component becomes isomorphic after grouping; the whole grouped source is generally larger.
- The within-group maps may depend on both grouping and target.
- Tensor-copy limits keep d, r, k, q fixed; growing-party statements concern the resulting family of separate conversion problems.
- The catalyst is returned exactly as a tensor factor. No bound on its dimension is used.
- Border restriction means algebraic closure in fixed output spaces, including the chosen catalyst spaces for each conversion.
- The exact spectral optimum constrains one original-grid Euclidean witness. It is not a universal upper bound on true conversion cost for arbitrary sources.
- The component-count lower bound applies to a library whose universality can be witnessed by a single component. It does not apply to arbitrary tensors or to all possible ways of combining components.
- All source lists and local dimensions are explicit. No efficient construction or small dimension claim is made.
- No formal proof assistant has checked this archive.
