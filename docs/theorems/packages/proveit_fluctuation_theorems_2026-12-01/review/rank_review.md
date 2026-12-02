# Separate assistant proof review: multiquadratic rank flags

This review checks the completed `papers/arithmetic_rank_flags.tex` and its arithmetic dependency statements. It is a separate assistant mathematical read during the same research session, not machine verification, a certification of the imported arithmetic theorems, or a claim of historical priority.

## Main theorem checks

### Joint total-variation approximation

For a nonsingular quadratic form on an `r`-dimensional binary space and independent vectors `v_1,...,v_j`, the label map `L(v)=(B(v_i,v))` is onto. If

`T_b = sum_{L(v)=b} (-1)^Q(v)`,

then every Fourier coefficient of `T` has magnitude `2^(r/2)`. Parseval therefore gives `sum_b T_b^2=2^r`. The total-variation distance between `(L(v),Q(v))` for a uniform ambient vector and the uniform label distribution is exactly `2^(-r-1) sum_b |T_b|`, hence at most `(1/2) 2^((j-r)/2)` by Cauchy–Schwarz. Conditioning the vector to lie outside the current span costs `2^(j-r)`. Summing these errors sequentially yields the stated `Delta(r,k)` for the entire coefficient history, hence for every derived state and rank observable. This establishes joint path comparison, not merely marginal comparison.

### Signed Markov transitions

The radical of a restriction changes by plus or minus one depending on whether the new bilinear functional vanishes on the old radical. The zero/nonzero restriction of the quadratic form to that radical accounts for all table cases. In particular, from a zero Gauss-sum state, precisely one nonzero radical functional can create a nonzero new sum, and the new linear coefficient makes its sign fair. All table rows normalize to one, including the boundary states. The detailed-balance equations for sign-to-sign, sign-to-zero, and zero-to-zero edges agree with `a_(d+1)/a_d=2/(2^(d+1)-1)`.

### One-degree limits and moments

The count of alternating forms with radical dimension `d` gives the stated finite distribution `p_k(d)`. Conditional sign probabilities agree with the count of quadratic refinements of a nonsingular quotient. The bounds on the omitted infinite product, the missing corank tail, and sign bias give the displayed `M_k` (its constants are conservative).

The exact symplectic random-subspace formula was checked against its group-count derivation and small-dimensional cases. It gives a uniform quadratic-exponential tail in `d`. This correctly fills the important gap that total variation alone would leave for unbounded moments. Every fixed absolute moment is uniformly integrable, as are fixed joint moments by Hölder.

The limiting laws share integer **raw** moments: all odd moments vanish by symmetry, and the even moments are `prod_(i=1)^(m-1)(1+2^i)`. Their absolute odd moments need not agree. The paper's displayed statements use the correct raw-moment convention.

### Entire-flag central limit theorem

Writing `rho=1/sqrt(2)` and `Z_(j+1)=W_(j+1)-rho W_j`, the conditional innovation mean is zero and the conditional variance is exactly one half by Walsh Parseval. The fourth-moment count has precisely `2^j(3*2^j-2)` surviving quadruples, yielding `E W_j^4=3-2^(1-j)`. This supplies a uniform third moment for the innovations.

The characteristic-function argument is valid despite dependence: conditional Taylor expansion has a deterministic quadratic coefficient and an unconditional summable remainder `O(N^-1/2)`. Thus the innovation sum converges to a normal variable of variance one half. Summing the autoregressive identity produces variance

`1/[2(1-1/sqrt(2))^2] = 3+2sqrt(2)`.

For the ambient flag, deleting `L=ceil(log_2 r)` terminal levels makes the joint coupling error `O(r^-1/2)`. Restoring those levels is justified by the independent finite symplectic estimate

`E 2^D = 1 + (2^k-1)(2^(r-k)-1)/(2^(r-1)-1) <= 3`.

The deleted normalized sum has `L1` norm at most `sqrt(3)L/sqrt(r)`, which tends to zero. This correctly handles the region where the random-coefficient approximation itself is no longer close.

## Arithmetic scope

The paper explicitly assumes the accepted rank-pattern realization theorem. Conditional on a realized pair, the character decomposition converts ranks into the signed quadratic sum exactly. The probability is over internal field flags. The curve may vary with the ambient dimension; the paper expressly avoids asserting one fixed curve for all dimensions. Neither the imported realization nor its BSD claims have been independently reproved in this review.

## Literature and credit

Poonen–Rains, *Random maximal isotropic subspaces and Selmer groups*, JAMS 25 (2012), Proposition 2.22(c), explicitly records that parity conditioning preserves all moments of the associated group-size variable. Their Proposition 2.6 gives the product law, and the introduction describes earlier Markov interpretations in Selmer-rank work. The paper now credits this overlap directly.

Primary text checked: https://arxiv.org/html/1009.0287v2, especially Section 2.5. The moment-equality phenomenon and alternating-matrix corank law must not be advertised as newly discovered. The proposed new contribution is the quantitative signed restriction process in an ambient arithmetic flag and its whole-flag Gaussian averaging law. A focused search did not identify an exact predecessor for that combined assertion; this is not an exhaustive priority assessment.

## Functional whole-flag extension

The complete additional proof in `papers/functional_extension.tex` was read in a separate assistant pass after the main draft. It establishes convergence of the linearly interpolated cumulative rank process in `C[0,1]` with the uniform norm, to Brownian motion multiplied by `sqrt(3+2sqrt(2))`.

The fair new linear coefficient gives zero conditional third innovation moment. Averaging the Walsh fourth moment gives exactly `E Z_j^4=(3-2^(2-j))/4 <= 3/4`, including the initial case `j=1`. For any consecutive block of `h` innovations, the fourth-power recurrence has only the terms `3 E T_u^2` and `E Z^4`, because the conditional first and third moments vanish and the conditional second moment equals one half. Since `E T_u^2=u/2`, this gives `E T_h^4 <= 3h^2/4`. Doob's inequality consequently supplies the asserted uniform fourth-moment block-maximum estimate.

For finite-dimensional convergence, deterministic bounded weights preserve the conditional characteristic-function expansion: the accumulated remainder is `O(N^-1/2)` and the quadratic term is the Brownian covariance form. The maximal interpolation error tends to zero by a union bound and the uniform innovation fourth moment. For tightness, blocks of length `ceil(delta N)` give a total exceptional probability of order `delta/eta^4`; any interval of length at most `delta` meets at most three neighboring blocks, so the estimate does control the full continuous modulus of continuity.

The autoregressive summation identity holds at every grid point. The uniform fourth moment of `W_j` gives `max_(j<=N)|W_j|/sqrt(N) -> 0` in probability, so its error vanishes in the uniform norm, also after interpolation. Finally the ambient-to-ideal coupling applies to the whole shortened path. Restoring the last `ceil(log_2 r)` increments changes the arithmetic and ideal paths by `L1` errors at most `sqrt(3)ceil(log_2 r)/sqrt(r)` and `ceil(log_2 r)/sqrt(r)`, respectively. This correctly extends convergence all the way to time one.

No substantive gap was found in this extension. It strengthens the scalar theorem without additional arithmetic assumptions. As with the main audit, this is a mathematical review rather than formal verification or an exhaustive novelty assessment.

## Outcome

No substantive mathematical gap was found in the completed draft or its functional extension. A minor exposition suggestion was sent: the conditional-mean identity under the periodic state law can be verified directly from the transition table, without invoking a finite coefficient history. The whole-flag functional theorem has now been proved explicitly, with the scalar theorem as its endpoint consequence.
