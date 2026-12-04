# RatioBridge: targeted prior-art review

Research date: December 3, 2026. This is a scoped literature audit, not a proof of priority or an exhaustive systematic review.

## Conclusion and recommended claim

The proposed contribution is an **exact, change-sensitive index for comparing and jointly sampling two structurally related categorical distributions**. Its input is a pair of roots from a persistent, fixed-coordinate weight tree with point assignments and interval multiplications. The synchronization frontier costs `O(F)` to extract. Adjacent frontier pieces with the same likelihood ratio can be coalesced into `r` runs, retaining an `O(r)` pair index. Under a history of `k` point/interval-multiplication edits between two branches and their common ancestor, the intended bounds are `F = O(1 + k log(1+n/k))` and `r <= min(n,2k+1)` (with the usual conventions for zero mass).

The strongest claim is the **algorithmic construction of a small sufficient statistic together with samplers that lift its outcomes to the original coordinates**. Maximal coupling, the overlap/residual decomposition, likelihood-ratio testing, privacy-loss distributions and preservation of f-divergences by sufficient statistics are established mathematics. Sorting a known likelihood-ratio list and adding prefix sums is also standard; the new opportunity is deriving that list without enumerating all `n` coordinates.

No matching exact persistent data structure was found in the primary-source search described below. Phrase novelty as a scoped construction and comparison against named methods, not as a verified worldwide priority claim.

## Closest primary sources

### 1. Generic maximal coupling already has constant expected oracle cost

**Pierre E. Jacob, John O'Leary, Yves F. Atchadé.** *Unbiased Markov chain Monte Carlo methods with couplings.* Journal of the Royal Statistical Society: Series B, 82(3), 543–600, 2020. DOI: [10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).

- Journal: <https://academic.oup.com/jrsssb/article/82/3/543/7056129>
- Accessible preprint: <https://arxiv.org/pdf/1708.03625>
- Relevant locations: Algorithm 2 and cost analysis on preprint page 12; deterministic finite-support discussion on preprint page 13 and Section 5.4.

Verified short excerpt: “Therefore the overall expected cost is two units.”

One unit consists of a marginal draw and two density evaluations. The residual-rejection phase has mean `1/TV(P,Q)` conditional on entering it, but is entered with probability `TV(P,Q)`. Consequently its unconditional expected cost is constant. The paper also states that discrete finite-support maximal coupling can have deterministic cost. RatioBridge therefore improves shared-pair preparation, exact overlap queries and conditional residual draws; it does **not** improve the expected exponent of generic maximal sampling when efficient marginal samplers already exist.

### 2. Explicit finite categorical coupling is a dense baseline

**Francisco J. R. Ruiz, Michalis K. Titsias, Taylan Cemgil, Arnaud Doucet.** *Unbiased gradient estimation for variational auto-encoders using coupled Markov chains.* UAI 2021, Proceedings of Machine Learning Research 161:707–717.

- Paper metadata: <https://proceedings.mlr.press/v161/ruiz21a.html>
- Supplement: <https://proceedings.mlr.press/v161/ruiz21a/ruiz21a-supp.pdf>
- Relevant location: Appendix B, Algorithm 5, on supplement page 2.

Verified short excerpt: “It takes two (possibly unnormalized) probability vectors”.

Algorithm 5 normalizes the two vectors, computes their TV distance, and samples either the coordinatewise minimum or the positive residuals. This is the same classical probability construction that RatioBridge should use. Executing its displayed full-vector formulas entails `Theta(n)` arithmetic to prepare a previously unindexed arbitrary pair; storing prefix sums gives logarithmic draws and alias preprocessing gives constant-time component draws. RatioBridge's comparison is `O(F)` pair preparation and `O(r)` extra storage when the histories share structure, with logarithmic lifts to original coordinates.

### 3. Computational variance of coupling algorithms is already studied

**Adrien Corenflos, Simo Särkkä.** *The Coupled Rejection Sampler.* arXiv:2201.09585, 2022; inspected version 2, March 10, 2022.

- <https://arxiv.org/abs/2201.09585>
- <https://arxiv.org/pdf/2201.09585>

Verified short excerpt: “the variance of the execution time of the proposed method is limited”.

This work constructs couplings with finite execution-time variance as marginals approach each other, using dominating marginal proposals; an ensemble construction approaches maximal coupling. Thus bounded traversal variability is a useful property of RatioBridge's finite categorical specialization, but should not be described as the first treatment of execution-time variance in coupling. Its exact maximality and sparse persistent-pair preprocessing are the relevant combined distinction.

### 4. Likelihood ratios, Bayes risk and f-divergences have a classical unified theory

**Mark D. Reid, Robert C. Williamson.** *Information, Divergence and Risk for Binary Experiments.* Journal of Machine Learning Research 12:731–817, 2011.

- Metadata: <https://jmlr.org/papers/v12/reid11a.html>
- Full text: <https://www.jmlr.org/papers/volume12/reid11a/reid11a.pdf>
- Relevant locations: Section 2.1, perspective transform and boundary conventions; Sections 3.1–3.2, likelihood ratios and f-divergences; Sections 6.1–6.3, ROC and risk curves.

Verified short excerpt: “A central statistic in the study of binary experiments and statistical hypothesis testing is the likelihood ratio”.

The statistical interpretation and homogeneous perspective identity used by RatioBridge are consequences of this established theory. The new index should present them as its correctness mechanism. On a proportional run, conditional coordinates have the same distribution under both hypotheses; the run label is sufficient for their binary experiment. Coalescing equal-ratio runs preserves all the stated statistics exactly, even when their underlying weight shapes are nonconstant.

### 5. Privacy-loss spectra and hockey-stick curves are established representations

**Vadym Doroshenko, Badih Ghazi, Pritish Kamath, Ravi Kumar, Pasin Manurangsi.** *Connect the Dots: Tighter Discrete Approximations of Privacy Loss Distributions.* Proceedings on Privacy Enhancing Technologies 2022(4):552–570. DOI: [10.56553/popets-2022-0122](https://doi.org/10.56553/popets-2022-0122).

- Full text: <https://petsymposium.org/popets/2022/popets-2022-0122.pdf>
- Relevant locations: Sections 2.1 and 2.4; Definition 2.5 and Lemma 2.6.

Verified short excerpt: “The privacy loss distribution (PLD) provides a tight characterization of the privacy loss of a mechanism”.

The paper studies discrete approximations and explains how the privacy-loss law determines the hockey-stick curve. RatioBridge can supply an **exact** finite law when shared edits induce few likelihood-ratio runs. Its contribution is extraction cost, not the law-to-curve conversion. A pairwise profile is not automatically a privacy guarantee for a mechanism: a mechanism-level claim requires control over every relevant adjacent input pair. Efficient general privacy composition is not claimed.

## Operational comparison and strongest improvements

| Task | Closest general method | RatioBridge's scoped advantage |
|---|---|---|
| Exact TV/common mass for a new pair | Coordinatewise normalization and overlap scan | `O(F)` arithmetic from the persistent roots, possibly sublinear in `n` |
| Extra retained pair data | Dense min/residual tables with `Theta(n)` entries | `O(r)` coalesced runs, with original roots retained |
| Draw a maximal coupling | Generic rejection: constant expected marginal-oracle calls; dense preprocessing also permits rejection-free draws | Bounded `O(log n)` tree work after change-sensitive preprocessing; no better generic expected exponent claimed |
| Draw conditioned on mismatch | Residual rejection with expected `Theta(1/TV)` proposals, or a dense precomputed residual sampler | `O(log n)` tree work with no residual rejection and `O(r)` pair storage |
| Evaluate many Bayes priors or hockey-stick parameters | Dense likelihood-ratio list, sorted once | Exact list extracted in `O(F)`; optional `O(r log r)` sorting, then `O(log r)` queries |
| Draw from `(P-tQ)_+` for arbitrary `t` | Threshold-specific dense weighting, or rare-event rejection | Two searches in prefix sums plus an original-root interval sampler; `O(log r+log n)` tree work |
| General f-divergence | Coordinatewise sum, or a supplied sufficient quotient | `O(r)` evaluations on the extracted quotient; exact rational cases include TV and triangular discrimination |

These are comparisons of representations and operation sets. They do not prove that every possible specialized or preprocessed alternative must scan `n`, nor that the stated logarithmic sampler is optimal among all computational models.

## Technical boundaries to state prominently

1. **Structural sensitivity is not Hamming sensitivity.** Independent histories can produce equal vectors without shared core identities. The proven frontier parameter is structural, bounded by the stated edit history; semantic similarity alone is insufficient.

2. **Point-only TV is not the strongest novelty.** A generic persistent difference traversal can identify edited coordinates and aggregate unchanged mass. Interval multiplication, normalization, persistent branching, coalesced ratio runs and reusable threshold-conditioned sampling form the more meaningful package.

3. **Runs need retained access to their original conditional laws.** After several frontier blocks are coalesced, retain run coordinate boundaries and either original root (choosing one with positive run mass). An interval-restricted sample from that root lifts a run outcome in logarithmic time. Keeping all frontier block templates would give `O(F)` rather than `O(r)` extra memory.

4. **Coalescing has a precise zero convention.** A run with positive `P` and zero `Q` has infinite ratio; a run with zero `P` and positive `Q` has ratio zero. A both-zero gap contributes no probability and may be assigned to a neighboring run. Never divide `0/0` or use a zero-mass conditional sampler.

5. **Sampling bounds count tree/arithmetical work.** Given exact random variates or a uniform-integer oracle, traversal is bounded. With only unbiased random bits, exact sampling at a nondyadic rational probability need not terminate after a bounded number of bits. This is separate from rejection in a distribution proposal loop.

6. **Bit complexity is separate.** Rational numerators and denominators can grow under repeated scaling. Count arithmetic operations explicitly; do not silently equate them to machine-word operations. General logarithmic or square-root f-divergences are evaluation-oracle results unless an approximation/symbolic model is supplied.

7. **Scope of updates matters.** Global/interval multiplicative edits preserve proportionality. Arbitrary dense pointwise transformations do not. A single range addition can destroy a constant likelihood ratio when the underlying base varies, so no `2k+1` run claim follows for additions.

## Search scope and negative result

The targeted searches used both search engines exposed in this session. Primary papers and official publication pages were used for factual comparisons. Searches included:

- `"maximal coupling" "data structure"`
- `"persistent" "total variation" "data structure"`
- `"structural sharing" "divergence" distributions tree`
- `"likelihood ratio" "persistent" tree distributions`
- `"persistent" "discrete distributions" sampling`
- `"dynamic" "total variation distance" "data structure"`
- `"coupling" "change-sensitive" distributions`
- `"likelihood ratio" "run length" distribution data structure`
- `"likelihood ratio" "persistent tree"`
- `"proportional" "maximal coupling" "algorithm"`
- `privacy loss distribution hockey stick divergence finite distributions exact computation sorting likelihood ratios`

The searches located classical coupling procedures, probability-law summaries, dynamic marginal samplers, dynamic graphical-model sampling, and likelihood-ratio changepoint methods. None of the inspected primary sources described the proposed persistent range-rescaling pair index, proportional-run extraction bound, or its `O(r)` retained sampling lift. In particular, 'run length' search hits were mainly CUSUM detection run lengths, not run-length encoding of a categorical likelihood-ratio vector. This negative search result supports a carefully scoped novelty claim only.
