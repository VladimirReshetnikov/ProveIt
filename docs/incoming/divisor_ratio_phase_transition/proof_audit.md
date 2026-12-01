# Proof audit and dependency map

## Imported input

The only nonstandard arithmetic theorem used is OpenAI Math 011's finite-dimensional convergence of ranked normalized prime factors of p−1 to PD(1). This is a stipulated premise, not a theorem verified anew here. Standard tools: strong law, CLT, Kolmogorov zero-one law, conditional Jensen, Tonelli/Fubini, Fatou, weak compactness of L^q, Borel–Cantelli, basic Wasserstein/weak convergence and the energy bound for Hausdorff dimension.

## Checks in the argument

1. **Common environment:** the digit difference has probabilities 1/4, 1/2, 1/4 only after conditioning on the same weight sequence. No independence of two weight sequences is used.
2. **Transversality:** after the first different digit, the difference is affine in the next independent uniform variable. If the slope is too small, the affine expression is separated from zero. This gives the uniform small-ball estimate.
3. **Localization:** the all-prefix good event is replaced by a prefix-measurable event in each summand before conditioning. This avoids biasing the next uniform variable.
4. **Fractional moments:** concavity and the independent digit law give the exact factor (sum w_a^q)^n for 1<q≤2. The summability condition H_q>1 uses the typical contraction, not its expectation.
5. **Passage to densities:** uniform expected localized bounds on smoothed norms imply a bounded subsequence almost surely by Fatou. Weak L^q compactness plus measure convergence gives a true density.
6. **Necessity:** split into positive cylinder submeasures, each in an interval of length L R_n. Convexity and Hölder give a lower bound even with arbitrary overlaps. At H_q=1, unbounded positive excursions of S_n−n follow from CLT plus zero-one law, excluding the endpoint.
7. **Dimensions:** Markov–Borel–Cantelli supplies lower bounds for the dimensions; cylinder masses and an interval partition give upper bounds. Rational orders and monotonicity extend to all q in (1,2].
8. **Prime powers:** the fair-bit factor model is not identical to the uniform-divisor law. The top k prime factors are distinct with high probability by the continuous PD limit; all remaining mass can be bounded in Wasserstein distance by the tail. This yields the actual uniform-divisor measure limit.
9. **Arithmetic observables:** kernel smoothing is continuous for each fixed window. Portmanteau handles thresholds, even if the limiting norm distribution has atoms. No interchange of the prime and window limits is used.

## Verification actually performed

- Recomputed the entropy threshold and checked the binomial collision identity for k=1,...,50 with exact rational arithmetic for the identity.
- Compiled LaTeX twice and rendered all nine pages; no overfull boxes or LaTeX warnings remained in the final log.
- Reviewed the proof obligations above manually in the course of generation. No automated theorem prover or independent review was used. The computation is not a certificate of the infinite-dimensional theorem.

## Novelty and limits

The literature contains related random IFS and ordinary-integer divisor laws. The specific prime-predecessor self-convolution L^q threshold, its endpoint, and the general finite-digit spectrum are the intended contribution. Only a targeted literature search was performed; it does not establish that the results were unknown. No claim of solving an independently named longstanding conjecture is made. The results are conditional on the given repository theorem.
