# Separate assistant proof review: critical collision scaling

This is a human-readable review by a separate assistant pass during the same research session of the argument in the subsequently completed `papers/critical_collision_laws.tex` and `papers/arithmetic.tex`. It is not a formal verification or a certification of historical priority.

## Checks completed

1. **Small-ball averaging.** For a nonzero difference digit `c` with `|c| >= delta`, and a fixed suffix difference `x`, the map `u -> c + u(x-c)` either has slope at least `delta/2`, or cannot enter `(-r,r)` when `r < delta/2`. A bounded density for `U` therefore gives `E H_j(r) <= C r`, uniformly over all probability vectors on one fixed separated finite alphabet. The suffix is independent of the current `U_j`, which is the required independence.

2. **Borel–Cantelli bound.** The thresholds `(j+1)^2 (m+1)^2 exp(-m)` give a summable double array of exceptional-event bounds. Finite exceptions can be absorbed into a finite random constant. Interpolation between adjacent logarithmic radii preserves the exponent exactly one. Independence among the exceptional events is unnecessary.

3. **First-mismatch decomposition.** Conditioning on the first unequal digit pair gives the stated geometric expansion with factors `(1-a)a^j`. Prefix equality cancels the common contribution, and the probability of never mismatching is zero. Splitting at `N(t)` produces the five logarithmic factors: three from summation in the prefix index and two from radius discretization. Renewal SLLN converts `N(t)` into a pathwise linear upper bound.

4. **Lower bound.** Partitioning an interval of length one into `floor(1/r)+1` sets of diameter strictly below `r` gives collision probability at least `min(1,r)/2`, including the strict inequality in the collision definition. Prefix forcing gives

   `log F(t) + t >= max_n{min(t,S_n)-hn} - log 2`.

   Direct examination of renewal intervals, including their endpoints, gives exactly

   `max_n{min(t,S_n)-hn} = max{0, M_h(t)-h}`.

5. **Functional scaling.** The renewal invariance principle has coefficient `sigma / mu^(3/2)` for the centered count. Multiplying by `mu` gives `sigma / sqrt(mu)` for the collision envelope. For `h_T = mu + theta/sqrt(T) + o(1/sqrt(T))`, the deterministic drift in the limit is `-(theta/mu)u`. The logarithmic error vanishes uniformly on compact rescaled time intervals. The running-supremum map is continuous at continuous paths.

6. **Uniformity for changing digit laws.** For a countable sequence of digit laws on the same alphabet, an additional squared row index in the Borel–Cantelli thresholds yields the required `O(log T)` error. No convergence or differentiability of the digit weights is required beyond the collision-entropy condition.

## Presentation requirements

- State functional convergence in `D([0,A])` with the Skorokhod topology, whose limit here is continuous. A claim in `C([0,A])` needs a proof that the collision function is continuous (atomlessness suffices).
- A critical law is asserted only when a probability vector with `-log(sum w_i^2)=mu` exists on the chosen alphabet.
- The normalization for a general alphabet uses its diameter; the density energy then changes by a fixed multiplicative factor.
- For the density-energy heavy-traffic theorem, do not claim a simultaneous almost-sure bound for an uncountable continuum of varying digit laws based only on countable Borel–Cantelli. Uniform tail bounds for the corresponding random constants suffice for convergence in distribution.

## Heavy-traffic proof check proposed to the author

For the uniform contraction law, let `Q_j` be the nonnegative overlap remainders. The estimate `sup_epsilon E Q_j <= B` makes

`K_epsilon = sup_j Q_j/(j+1)^2`

uniformly tight by Markov and a summable union bound. The density recursion, once its remainder is shown to vanish, gives

`Z_epsilon <= K_epsilon sum_j (j+1)^2 exp(S_j-(1+epsilon)j)`.

For fixed `0<eta<1`, this is bounded by

`K_epsilon C(eta epsilon)^(-3) exp(M_((1-eta)epsilon))`.

The lower bound is `Z_epsilon >= exp(M_epsilon)` for interval support of length one. For exponential increments, memorylessness of the overshoot and the exponential martingale give the exact tail

`P(M_d>x)=(1-kappa_d) exp(-kappa_d x)`, `x>=0`,

where `exp(-(1+d)kappa_d)=1-kappa_d` and `kappa_d ~ 2d`. The atom at zero has mass `kappa_d`. These bounds imply `epsilon log Z_epsilon => Exp(rate 2)` by first taking `epsilon -> 0` and then `eta -> 0`. This route avoids an unproved infinite-horizon functional-limit exchange.

## Limited literature check

The reviewed sources distinguish classical absolute-continuity and dimension results for random overlapping iterated systems from the proposed critical fluctuation law. Searches did not identify this exact collision envelope or its near-critical functional law. This negative search is not a proof of novelty. Peres–Simon–Solomyak, *Absolute continuity for random iterated function systems with overlaps* (2006), explicitly discuss the Poisson–Dirichlet adaptation; the probability paper should cite that predecessor and frame its contribution as the quantitative critical extension.

## Final draft checks

- The draft adopts `D/J1` convergence and explicitly distinguishes the Brownian running maximum from the absolute-value Brownian process.
- The new `Lq` sufficiency proof correctly replaces the global localization event by a prefix-measurable event before conditioning. This preserves the independence needed for first-disagreement transversality. The approximate-density inequality and weak compactness argument are valid.
- The necessity proof remains valid with overlapping cylinder images because positive cylinder subdensities sum to the full density, and `(sum f_b)^q >= sum f_b^q` for `q>1`.
- The critical LIL, finite-energy dimension conclusion, and exclusion of an `L2` density follow from the pathwise envelope as stated.
- The density-energy recursion remainder has an almost-sure limit by monotonicity; stationarity plus finiteness proves convergence in probability to zero, hence the almost-sure limit is zero. No independence of remainder factors or finite energy expectation is used.
- The exponential overshoot calculation is performed under the tilted measure, whose drift is positive. The stopping-time change of measure is summed over finite hitting times, avoiding an unjustified optional-stopping limit.
- The draft uses drift `epsilon-epsilon^2` in the upper energy bound. This has the same scaled maximum limit and a polynomial prefactor `O(epsilon^-6)`, so it improves on the two-stage `eta` squeeze suggested above.
- The arithmetic transfer correctly upgrades finite-coordinate mass-partition convergence to `ell1` convergence by expected-tail truncation. Atomlessness of the limiting difference law yields uniform CDF convergence; positivity on a fixed scale interval allows logarithms. Inner and outer limits remain in the required order.
- The indicator statement uses upper and lower prime-density envelopes, so it does not silently assume that the fixed-scale random collision mass has an atomless distribution.

No substantive mathematical gap was identified in this read. Two minor improvements were communicated: explicitly cite the classical random-IFS predecessor; and observe that infinite mean density energy follows directly from `Z >= a/U_1` under uniform contractions, avoiding an unnecessary imported assertion.
