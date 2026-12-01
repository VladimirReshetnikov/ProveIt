# Lean formalization roadmap

## Status and purpose

This document is a **roadmap only**. It contains no checked Lean code, supplies no formal proof certificate, and does not assert that any proposed declaration already exists in Mathlib. The accompanying manuscript has human-readable proofs and computational checks; neither is a substitute for kernel verification.

The target is to formalize *Optimal Generic Information from Discrete Logarithms: A Poisson–Dirichlet Law at Random Primes*: its finite-order simulation theorem, quantitative information bounds, process limit, and probability formulas. A concrete Lean and Mathlib version should be pinned before implementation. Existing library declarations must be inspected at that version rather than inferred from names in this plan.

The prime-predecessor Poisson–Dirichlet theorem is an **explicit external mathematical input**, accepted in the manuscript at the user's instruction. Its source is openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6, preprint *The Poisson–Dirichlet law for prime predecessors*, Theorem 1.1. A formalization of the present manuscript must not silently turn acceptance of that theorem into a claim that its proof has been verified here.

## 1. Model and trust boundary

For each integer \(N\ge2\), fix a finite label set \(S_N\) with at least \(N\) elements. The hidden group is the additive group of residues modulo \(N\). An encoding is a uniformly sampled injection from that group into \(S_N\), independent of a uniform secret \(X\).

The initial handles encode \(0,1,X\). A charged operation selects two previously received handles and requests their sum or difference. Equality comparisons, memory, classical calculations, and independent random coins are free. Advice may depend on \(N\) and its factorization, but cannot depend on the fresh secret or encoding. Preprocessing group queries count toward the same budget. An arbitrary string cannot be submitted as a group element.

These choices are part of the theorem. Information is \(I(X;Z)\), with the independent seed included in the visible transcript \(Z\). It is not information conditioned on the complete encoding; that would disclose the inverse encoding table.

A practical first implementation should use finite decision trees with a fixed query ceiling. For a finite label alphabet and ceiling, each query and branching observation has finite range. To cover unrestricted independent random coins, prove a reduction to distributions over deterministic finite interaction strategies. Because the seed is visible, the relevant information is the average conditional information over the seed. Do not omit this reduction or assume finite seeds without narrowing the theorem.

The intended final trust boundary consists of:

- Lean's ordinary logical foundations and explicitly pinned library dependencies.
- The prime-predecessor convergence theorem, passed as a clearly identified hypothesis or interface argument.
- No unproved assumptions about generic-group simulation, information inequalities, Pohlig–Hellman recovery, or profile convergence.

Classical Poisson–Dirichlet identities may be supplied as named hypotheses during intermediate development. Every temporary assumption must appear in the final declaration's dependency report. The final target should discharge those identities from a formal definition of the distribution, rather than describe an intermediate conditional result as complete.

## 2. Whole prime powers and affine collisions

Define

\[
D_N(y)=\prod_{\substack{q\mid N\\q\text{ prime},\ q\le y}}q^{v_q(N)}.
\]

Prove that \(a=D_N(y)\) divides \(N\), and that \(a\) and \(b=N/a\) are coprime. The definition must retain the whole prime power. Removing only one copy of a prime would invalidate CRT independence and the collision bound.

The first central verification target is the finite affine-congruence lemma:

> If \(b>1\), \(r\) is its least prime divisor, and \((c,d)\ne(0,0)\) modulo \(b\), then a uniform \(U\) modulo \(b\) satisfies \(cU+d=0\) with probability at most \(1/r\).

Prove it by exact counting. If \(c=0\), there are no solutions. Otherwise the number of solutions is either zero or \(\gcd(c,b)\). In the latter case, \(b/\gcd(c,b)>1\), so it is at least \(r\). This includes prime-power moduli and zero-divisor coefficients.

Formalize the CRT bijection and prove that uniform \(X\) gives independent uniform residues \(X_a,X_b\). These finite counting results should precede the adaptive algorithm development.

## 3. Real and ideal oracle executions

Represent every handle by an affine expression \(\alpha X+\beta\) modulo \(N\), and prove preservation of this invariant under both operations.

Given \(X_a=u\), the ideal oracle records the known residue \(\alpha u+\beta\) modulo \(a\) and the coefficient pair \((\alpha,\beta)\) modulo \(b\). It identifies expressions exactly when those data agree, and assigns a uniformly sampled unused label to each new formal class.

The main target is the joint-distribution bound

\[
d_{\rm TV}\bigl(\mathcal L(X,Z),\mathcal L(X,K(X_a))\bigr)
\le\epsilon,\qquad
\epsilon=\frac{\binom{T+3}{2}}r\le\frac12.
\]

Here the simulator \(K\) is independent of \(X_b\) conditional on \(X_a\). Total variation is normalized to lie in \([0,1]\).

The crucial proof obligation is adaptivity. Condition on a complete **ideal** path, not a real path. The ideal path is independent of \(X_b\), so the affine-collision bound applies to all its pairs. There are at most \(T+3\) expressions, including the three initial handles. Use a finite union bound.

Construct the coupling by lazy sampling of the encoding. Before the first accidental equality, both executions use the same new labels. After disagreement, continue the real process with its correct conditional law. Verify both marginals explicitly; agreement on successful paths alone does not establish a coupling theorem. The small-error hypothesis must also be used to prove that enough unused labels exist.

## 4. Conditional entropy and statistical objectives

Use natural logarithms, with zero-probability entropy terms defined by continuity. Start with finite probability spaces. Extend to the permitted seed model through the reduction in Section 1 or an explicit conditional-entropy construction for a finite secret.

In the coupling, put \(Z_0=K(X_a)\) and let \(E\) indicate transcript disagreement. Prove

\[
I(X_b;Z\mid X_a)\le h(e)+e\log b,\qquad e=\mathbb P(E=1).
\]

Required ingredients are the chain rule, conditional independence, the entropy bound for a variable with \(b\) values, and concavity of binary entropy. On \(E=0\), \(Z\) is determined by \(Z_0\); on \(E=1\), the extra information is at most \(\log b\).

Prove monotonicity of \(h(e)+e\log b\) on \(0\le e\le1/2\). The resulting target is

\[
\mathcal I_N(T)\le\log a+h(\epsilon)+\epsilon\log b.
\]

Define the supremum over algorithms only after proving the universal bound \(0\le I(X;Z)\le\log N\). Attainment is not required by the manuscript.

Also verify the decision-theoretic corollary: every payoff in \([0,1]\) attainable from the real transcript is at most the best payoff based on \(X_a\), plus \(\epsilon\). This follows directly from the coupling and should be checked independently of the entropy bound.

## 5. Constructive recovery and its operation count

Implement a deterministic abstract Pohlig–Hellman procedure with baby-step/giant-step digit recovery. Verify it on residue exponents first, then transport it through any injective encoding.

For \(q^e\Vert N\), maintain \(x_j\equiv X\pmod{q^j}\). The key identity is

\[
\left(g^Xg^{-x_j}\right)^{N/q^{j+1}}
=\left(g^{N/q}\right)^{d_j},\qquad
X-x_j=q^j(d_j+qk),\quad0\le d_j<q.
\]

Verify that the baby/giant tables recover every digit, including ceiling and endpoint cases, independently of numeric label values. Count binary exponentiation, inversions, table construction, and giant steps under the exact oracle convention.

With \(L=\lceil\log_2N\rceil\), the target is

\[
Q_N(y)\le L(6L+5+2\sqrt y)\le32L(L+\sqrt y).
\]

CRT combines residues without group queries. The recovered uniform residue modulo \(D_N(y)\) is a function of the transcript. Data processing then gives \(\mathcal I_N(T)\ge\log D_N(y)\) whenever \(T\ge Q_N(y)\).

## 6. Deterministic curve theorem

Define \(F_N(t)=\mathcal I_N(\lfloor N^t\rfloor)/\log N\) and \(G_N(t)=\log D_N(N^{2t})/\log N\). Keep the finite label alphabet explicit until uniformity in that parameter is proved.

Check the manuscript's constants:

\[
\eta_N=\frac{\log(256L^2)}{\log N},\qquad
\epsilon_N=\frac1{8192L^4},\qquad
d_N=\epsilon_N+\frac{h(\epsilon_N)}{\log N}.
\]

Extend \(G_N\) by zero left of the interval and one right of it. Verify

\[
G_N(t-\eta_N)\le F_N(t)\le G_N(t+\eta_N)+d_N
\]

and

\[
\|F_N-G_N\|_{L^1([0,1/2])}\le2\eta_N+d_N/2.
\]

Floors, the case \(t<\eta_N\), the case \(D_N(Y)=N\), and small \(N\) require explicit branches. The finite bound is the primary target; its asymptotic order follows afterward.

## 7. Mass partitions and convergence in \(L^1\)

Represent a mass partition as a nonnegative summable sequence of total mass one; require decreasing order for ranked prime factors. For

\[
\Phi(v)(t)=\sum_i v_i\mathbf1_{\{v_i\le2t\}},
\]

prove measurability, integrability, and the scalar identity

\[
\int_0^{1/2}|v\mathbf1_{\{v\le2t\}}-w\mathbf1_{\{w\le2t\}}|\,dt
=\frac{|v-w|(1-|v-w|)}2.
\]

Tonelli and the triangle inequality yield

\[
\|\Phi(v)-\Phi(w)\|_1\le\tfrac12\|v-w\|_{\ell^1}.
\]

Next, upgrade finite-coordinate convergence in distribution to convergence in \(\ell^1\), assuming total mass one in both finite models and the limit. Use bounded Lipschitz tests and expected tail bounds. Coordinate convergence by itself does not prevent lost mass.

Formalize the general transfer theorem for random group orders tending to infinity in probability. The deterministic approximation and continuity of \(\Phi\) give convergence as random elements of \(L^1([0,1/2])\). Prove finite-dimensional pointwise convergence separately at thresholds almost surely unequal to partition coordinates: evaluation at a point is not continuous on \(L^1\). No Skorokhod \(J_1\) statement is a target.

The accepted arithmetic interface must specify uniform sampling of primes \(3\le p\le x\), prime factors of \(p-1\) **with multiplicity**, normalization by \(\log(p-1)\), and convergence of every fixed ranked-coordinate vector to \(\mathrm{PD}(1)\). It is qualitative. Do not introduce a rate or a varying-threshold theorem into the input.

## 8. Poisson–Dirichlet calculations

Define \(\mathrm{PD}(1)\) through independent uniform stick breaking followed by decreasing rearrangement. Prove positivity, total mass one almost surely, and measurability of the construction. Then establish the factorial correlation identity

\[
\mathbb E\sum_{i_1,\ldots,i_k\text{ distinct}}f(V_{i_1},\ldots,V_{i_k})
=\int_{x_j>0,\ \sum x_j<1}f(x_1,\ldots,x_k)\prod_j\frac{dx_j}{x_j}.
\]

The elementary one- and two-point derivations in the manuscript are useful initial targets. They suffice for the mean, covariance, and area moments. The full identity is needed for the general Janossy and Laplace expansions.

Further targets are:

- For \(M(a)=\sum_iV_i\mathbf1_{\{V_i\le a\}}\), prove \(\mathbb EM(a)=a\) and \(\operatorname{Cov}(M(a),M(b))=[\min(a,b)^2-(a+b-1)_+^2]/2\).
- Establish the largest-fragment Dickman law, hence \(\mathbb P(M(a)=1)=\rho(1/a)\). Verify the defining delay equation, or explain precisely which equivalent definition of \(\rho\) is used.
- Prove \(M(a)\in(0,1-a)\cup\{1\}\), and the upper-half density \(1/(1-m)\) with its atom at one.
- Formalize finite inclusion–exclusion for fragments above \(a\), the residual Dickman factor, and the convolution formula for every marginal density. Keep the \(1/k!\) configuration convention explicit.
- Prove \(A=\frac12\sum_iV_i^2\), \(\mathbb EA=1/4\), \(\operatorname{Var}A=1/96\), and the stick-breaking distributional recursion for \(A\).
- For the small-budget limit, justify the generating-functional expansion, the absolute exponential bound, and passage to the limiting Laplace transform. Identify the limit using a proved transform-uniqueness result.

The convergence at primes followed by the small-budget limit is iterated. A simultaneous shrinking-budget limit is outside the targets.

## 9. Exact full recovery and completion criteria

Formalize the exact-recovery event separately from normalized information. For fixed \(0<t<1/2\) and \(0<\delta<\min(2t,1-2t)\), prove for all sufficiently large \(N\):

\[
\{v_1(N)\le2t-\delta\}
\subseteq\{\text{every secret recoverable for every encoding within the budget}\}
\subseteq\{F_N(t)=1\}
\subseteq\{v_1(N)\le2t+\delta\}.
\]

The recovery algorithm in the middle event is deterministic. The last inclusion uses a strict information upper bound, not weak convergence. Averaging this sandwich over primes and using continuity of the largest-fragment law proves both exact-event limits in the manuscript.

A completed verification should provide a pinned build, explicit external-input declarations, kernel-checked versions of the targets, and an assumption/dependency audit for the final theorem. Numerical checks remain supplementary and cannot replace quantified lemmas. Until these deliverables exist and compile, this document and any skeleton files must remain labeled as a roadmap or incomplete formalization.
