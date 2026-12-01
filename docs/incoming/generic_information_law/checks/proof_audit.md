# Mathematical audit and verification record

**Manuscript:** *Optimal Generic Information from Discrete Logarithms: A Poisson–Dirichlet law at random primes*  
**Date:** 1 December 2026  
**Review type:** Separate AI mathematical review passes and independently written finite verification code.

## Verdict and scope

The audits found no unresolved mathematical error in the final manuscript. They covered the finite-order transcript simulation, the information bounds, explicit recovery costs, the uniform approximation of information curves, the process limit, the exact-recovery density, and the stated probability formulas. The final proof and numerical labels incorporate the qualifications and corrections described below.

This is an AI review record, not human peer review or a formal correctness certificate. **No Lean proof or other proof-assistant verification of this manuscript was performed.** The finite calculations check implementations and selected lemmas; they do not prove the asymptotic theorem.

The prime-predecessor Poisson–Dirichlet theorem from `openai/math`, Theorem 1.1 at commit `3344da59991ed94f9ba711217b29c1d760badfa6`, is accepted as an input, as requested. Its underlying proof was not independently validated here. The finite-order results do not depend on that input. No guarantee of originality, historical priority, or breakthrough status is made. Targeted literature searches found no matching whole optimal-information-curve statement, which is limited evidence rather than a certificate of novelty.

## Model, collisions, and information

The audit checked the classical index-based generic-group model: a fresh random injective encoding, a uniform secret exponent, initial handles for zero, the generator, and the challenge, and addition or subtraction queries on previously returned handles. Classical processing and comparisons are free. Encoding-dependent advice is excluded and preprocessing group queries count toward the budget. The encoding alphabet is finite, has at least \(N\) labels, and is suppressed in the notation; the estimates are uniform over its choice.

Two distinctions are essential:

* Leakage is \(I(X;Z)\), with the encoding averaged over. It is **not** \(I(X;Z\mid\sigma)\): revealing the complete encoding would allow inversion of the challenge without group queries.
* Absence of a collision can reveal information by excluding possible secrets. The real transcript is therefore not claimed to contain zero information until a collision. The independent transcript is the **ideal simulated transcript**, and its mismatch probability pays for the discrepancy.

The coupling proof was checked under adaptive query choices. Conditional on the disclosed smooth residue, the entire ideal path is independent of the remaining exponent. A union bound applies to that path, including the initial three handles. Lazy sampling then supplies a real transcript with the correct marginal law. Adjoining the ideal transcript and the mismatch indicator gives the entropy error \(h(\epsilon)+\epsilon\log b\). The manuscript restricts the displayed collision ceiling to at most \(1/2\), where the required monotonicity is valid.

## Repeated prime factors

The cutoff selects underlying primes \(q\) and includes the **whole component** \(q^{v_q(N)}\). This makes the smooth and rough components coprime, permitting the stated CRT independence.

A nontrivial affine congruence modulo \(b\) has either no solutions or a fraction \(\gcd(c,b)/b\le1/P^-(b)\) of solutions. For \(b=q^e\), a coefficient divisible by \(q^{e-1}\) can produce probability \(1/q\), not \(1/q^e\). The converse and the constructive recovery bound both respect this distinction. Pohlig–Hellman recovers all \(e\) digits at a cost governed by \(\sqrt q\), with polynomial overhead.

## Constants, integer budgets, and convergence

The explicit recovery estimate

\[
Q_N(y)\le L(6L+5+2\sqrt y)\le32L(L+\sqrt y)
\]

was checked against the digit-extraction construction. With \(\eta_N=\log(256L^2)/\log N\), the lower-cutoff cost is at most \(N^t/4\) in the nontrivial range. The manuscript then correctly fits this cost within \(\lfloor N^t\rfloor\). For the upper cutoff, the collision ceiling is at most \(8N^{-2\eta_N}=1/(8192L^4)\). Small orders merely give a coarse, still valid bound.

The profile map is \(1/2\)-Lipschitz from the sequence \(\ell^1\) metric to the curve \(L^1\) metric. Preservation of total mass upgrades finite-coordinate convergence of the partitions to weak convergence in \(\ell^1\). Together these establish the whole-curve \(L^1\) result. Fixed-time evaluation is not continuous on \(L^1\); the manuscript correctly proves finite-dimensional convergence separately, using thresholds that almost surely contain no fragment. No Skorokhod \(J_1\) convergence is claimed.

The exact-recovery density is also proved separately. Smoothness below \(N^{2t-\delta}\) guarantees deterministic full recovery within budget. A prime factor above \(N^{2t+\delta}\) forces optimal normalized information strictly below one. These inclusions squeeze both the zero-error recovery event and the event \(F_N(t)=1\). This argument does not infer atom probabilities from weak convergence and does not require attainment of the information supremum.

## Probability formulas and the area correction

The one- and two-point Poisson–Dirichlet correlation calculations, covariance, marginal gap, Dickman atom, general marginal density, and small-budget Laplace transform were reviewed. The area identities must be distinguished:

\[
\int_0^{1/2}F(t)\,dt=\frac{1-\sum_jV_j^2}{2},\qquad
\int_0^{1/2}(1-F(t))\,dt=\frac{\sum_jV_j^2}{2}.
\]

The first is **recovered-information area**; the second is **unrecovered-information area**. An intermediate numerical naming mismatch was corrected. The final code, recorded data, and manuscript use these identities consistently. Both areas have mean \(1/4\) and variance \(1/96\), so agreement of those two moments alone would not detect swapped labels. The recorded empirical means are respectively \(0.2501061948064445\) and \(0.24989380519355547\).

## Reproducible computational checks

Two independently written programs supply complementary checks:

| Program and report | Completed checks |
|---|---|
| `code/check_generic_model.py`; `checks/generic_model.json` | 707,136 nontrivial affine congruences; 205,775 real/ideal exponent–strategy cases; 16 cases with collision ceiling at most \(1/2\); all 5,685 exponents in 17 recovery cases. |
| `code/explore_information_law.py`; `data/validation.json` | 18,684 recovery instances; 73,750 affine congruences; 200,000 seeded stick-breaking samples; arithmetic profiles over odd primes at most \(10^6\). |

The transcript program checks adaptive equality-based strategies, exact mismatch fractions, and entropy bounds. Its \(N=2\cdot257^2\) test constructs \(514X\), explicitly exercising the repeated-prime-factor root probability. Its recovery algorithm accesses group elements only through the opaque-handle oracle. All recorded finite checks passed.

The Monte Carlo results illustrate the limiting law, not a convergence rate for primes. The prime plots display arithmetic staircases, not numerically computed optimal information. Residual truncation bounds in the simulation do not include all floating-point rounding errors. These limits on the computations are stated in the manuscript and recorded outputs.
