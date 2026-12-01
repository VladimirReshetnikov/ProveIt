# Incoming results, part 3 of 7

Theorem, proposition and corollary statements from the packets `frobenius_prime_certificates` to `minimax_bosonic_networks_2026-12-01`. [`README.md`](README.md) explains how they were extracted and what the proof notes mean.

## frobenius_prime_certificates

**Polynomial-scale prime certificates for Frobenius identities — Exact conditional moments, arithmetic equivalence, and Galois-group tests after the totally real/CM extended Riemann hypothesis** — [`frobenius_moments.tex`](frobenius_prime_certificates/frobenius_moments.tex)

Packet notes: [`README.md`](frobenius_prime_certificates/README.md).

**Theorem** (Conditional moment transfer) · `thm:main`

> Under the ERH input above, for every integer-coefficient $`P`$ of weighted degree at most $`k`$, every $`x\ge2`$, and every reduced $`a\bmod q`$,
>
> ```math
> \boxed{\quad\mu_a(P)\in\mathbb Z,\qquad
>  \left|T_a(P;x)-\frac{x}{\varphi(q)}\mu_a(P)\right|
>  \le 22000\sqrt{x}\,H_k\,\mathcal L(P).\quad}
> ```
>
> The error estimate holds also for real or complex coefficients, but the integrality assertion then need not hold. No analytic estimate in terms of the degree or discriminant of the full splitting field $`M`$ is needed, and no Artin holomorphy hypothesis is required.

**Corollary** (Actual counterexample primes) · `cor:witness`

> Let $`P\in\mathbb Z[z_{ij}]`$ have weighted degree at most $`r`$. If $`P((b_{ij}(g)))`$ is nonzero for at least one $`g\in\pi^{-1}(a)`$, then for every
>
> ```math
> x\ge\max\left\{2,\bigl(44000\,\varphi(q)H_{2r}\mathcal L(P)^2\bigr)^2\right\}
> ```
>
> there is a prime $`x<p<2x`$, $`p\equiv a\pmod q`$, $`p\nmid Bq`$, at which $`P`$ is nonzero. In fact at least
>
> ```math
> \frac{x}{6\varphi(q)\mathcal L(P)^2\log(2x)}
> ```
>
> such primes occur in that interval.

**Proposition** (Prime sum for a permutation subquotient) · `prop:set`

> Let $`\mu_a(Y)`$ be the coset mean of its fixed-point character. For the subquotient $`Y`$ of an ordered product above,
>
> ```math
> \left|\sum_{\substack{p\equiv a\ (q)\\p\nmid Bq}}|\mathop{\mathrm{Fix}}_Y(g_p)|\log p\,w(p/x)
>        -\frac{x}{\varphi(q)}\mu_a(Y)\right|\le22000\sqrt{x}D H_k .
> ```

**Theorem** (Exact identity algorithm) · `thm:gram`

> Under the input ERH, the whole matrix [eq:gram], and hence the space of all real polynomial identities of weighted degree at most $`r`$ on $`\pi^{-1}(a)`$, can be recovered from factor-degree data at primes in a single interval $`(x,2x)`$ and the residue class $`a`$, where one may take
>
> ```math
> x=\max\{2,(88000\,\varphi(q) H^*_{2r}(2d)^{2r})^2\},\qquad
>  H_k^*=1+\lceil\log_2 q\rceil+(k+1)\lceil\log_2 B\rceil.
> ```
>
> For each fixed $`r`$ the computation is deterministic and polynomial in the dense input bit lengths and the numerical value of $`q`$. It requires no construction of the splitting field, its Galois group, or the tensor resolvents. For $`q=1`$ it is a deterministic polynomial-time algorithm in the ordinary bit model, on the stated field-class promise.

**Corollary** · `cor:arith`

> Let $`K=\mathbb Q[T]/(f)`$ and $`L=\mathbb Q[T]/(h)`$ for monic irreducible polynomials as above, of degrees $`n,m`$, and put $`B=2|\mathop{\mathrm{disc}} f\,\mathop{\mathrm{disc}} h|`$. If $`\zeta_K\ne\zeta_L`$, then in every dyadic interval $`(x,2x)`$ with
>
> ```math
> x\ge\max\{2,(88000(n+m)(n+m+\log B))^2\}
> ```
>
> there is a prime $`p\nmid B`$ for which $`f`$ and $`h`$ have different numbers of roots modulo $`p`$. In particular a least such prime is $`O((n+m)^2(n+m+\log B)^2)`$ with an absolute, explicit implied constant. If the prime tests agree throughout one such interval, the two zeta functions are equal. The statement applies also to arithmetic equivalence of finite products of such fields, interpreting their zeta functions as products.

**Corollary** (Simultaneous relation lattice) · `cor:lattice`

> For a family of fields $`K_i=\mathbb Q[T]/(f_i)`$ satisfying the hypotheses (with irreducible $`f_i`$), the entire lattice
>
> ```math
> \mathcal R=\left\{u\in\mathbb Z^m:\prod_{i=1}^m\zeta_{K_i}(s)^{u_i}=1\text{ identically}\right\}
> ```
>
> is determined exactly by rational-prime root counts in one dyadic interval with $`q=1`$ and
>
> ```math
> x=\max\{2,(176000 d(d+\lceil\log_2 B\rceil))^2\}.
> ```
>
> It has a deterministically computable integer basis in polynomial bit time in the dense inputs. The prime sampling bound is independent of the sizes of the coefficients of a relation. No common normal closure need be constructed.

**Corollary** (Prime-only transitivity test) · `cor:trans`

> For every fixed $`t\le d`$, the number of orbits on ordered distinct $`t`$\-tuples, and hence whether $`G_f`$ is $`t`$\-transitive, is determined exactly by prime root counts in $`(x,2x)`$, where
>
> ```math
> x=\max\{2,(88000 d^{t-1}(d+(t+1)\lceil\log_2 B\rceil))^2\},\qquad q=1.
> ```
>
> Here $`B=2|\mathop{\mathrm{disc}} f|`$. For $`d\ge8`$, the choice $`t=6`$ decides whether $`G_f`$ is $`A_d`$ or $`S_d`$ (as opposed to any other subgroup). In the affirmative case the square test on $`\mathop{\mathrm{disc}} f`$ distinguishes $`A_d`$ from $`S_d`$.

<sub>Also in `frobenius_moments.tex`, not listed: 6 lemmas, 1 remark.</sub>

## gapped_polynomial_thermodynamics_2026-11-30

**A gapped polynomial Hamiltonian with noncomputable thermal equilibrium — A degree-six sum-of-squares consequence of single-fold Diophantine representations** — [`paper/noncomputable_equilibrium.tex`](gapped_polynomial_thermodynamics_2026-11-30/paper/noncomputable_equilibrium.tex)

Packet notes: [`README.md`](gapped_polynomial_thermodynamics_2026-11-30/README.md).

**Theorem** (Fixed polynomial Hamiltonian) · `thm:main`

> Assume the single-fold representation theorem stated in Section [sec:source]. There exist a fixed integer $`D`$ and a fixed polynomial $`h\in\mathbb Z[X_1,\ldots,X_D]`$ with the following properties.
>
> **(i)** $`h`$ has total degree at most six and is a sum of squares of integer-coefficient polynomials.
>
> **(ii)** The diagonal Hamiltonian $`H=h(N_1,\ldots,N_D)`$ is nonnegative and self-adjoint on its maximal multiplication domain. It has compact resolvent.
>
> **(iii)** Its unique ground state is the known vacuum $`\lvert 0\rangle`$, with energy $`0`$. Its unique first excited state is a known occupation basis vector, with energy $`1`$. Every other state has energy at least $`4`$, and $`4`$ is an eigenvalue. In particular, its spectral gap is exactly $`1`$.
>
> **(iv)** For every real $`\beta>0`$,
>
> ```math
> 1<Z_H(\beta):=\mathop{\mathrm{Tr}}(e^{-\beta H})<\infty.
> ```
>
> For every positive computable $`\beta`$,
>
> ```math
> Z_H(\beta)\equiv_T\mathbf 0'.
> ```
>
> **(v)** For every such $`\beta`$, the free energy $`-\beta^{-1}\log Z_H(\beta)`$, the vacuum Gibbs probability $`Z_H(\beta)^{-1}`$, and the Gibbs density operator $`e^{-\beta H}/Z_H(\beta)`$ in trace norm have degree $`\mathbf 0'`$.
>
> **(vi)** For computable real $`t`$ and positive computable $`\beta`$, the maps $`e^{-itH}`$ and $`e^{-\beta H}`$ take computable vectors to computable vectors, uniformly in their arguments. The ground-state projection is computable.

*Proof uses an imported input. Proved from accepted OpenAI single-fold Diophantine representation theorem (Section "The accepted input").*

**Theorem** (The partition function computes halting) · `thm:lower`

> For every positive computable $`\beta`$, $`K\le_T Z_H(\beta)`$.

**Theorem** (The halting oracle computes the partition function) · `thm:upper`

> For every positive computable $`\beta`$, $`Z_H(\beta)\le_T K`$.

**Proposition** (Effective growth bound, noncomputable counts) · `prop:counts`

> The integer function $`E\mapsto N_H(E)`$ has Turing degree $`\mathbf 0'`$. Nevertheless, putting $`L=\lfloor\sqrt E\rfloor`$ gives the explicit bound
>
> ```math
> N_H(E)\le (L+1)^{d+1}+(L+1)^2.
> ```

**Proposition** (Arbitrarily long known square-ladder prefix) · `prop:prefix`

> For each integer $`M\ge2`$, the same $`Q`$ defines a degree-six integer sum-of-squares Hamiltonian
>
> ```math
> h_M(z,r)=2(M^2+1)(1+\lVert z\rVert_2^2)Q(z)+(a+Ms)^2+r^2
> ```
>
> whose eigenvalues below $`M^2`$ are exactly $`0^2,1^2,\ldots,(M-1)^2`$, each simple with known vacuum-ladder eigenvector. Its heat trace has degree $`\mathbf 0'`$ at every positive computable inverse temperature.

**Theorem** (Realization of all computably enumerable degrees) · `thm:all-degrees`

> There exist a fixed mode count $`D`$ and a polynomial $`f\in\mathbb Z[E,X_1,\ldots,X_D]`$ of total degree at most six such that: for every index $`e`$ in a fixed effective enumeration $`(W_e)`$ of the computably enumerable subsets of $`\mathbb N`$, the specialization $`H_e=f(e,N_1,\ldots,N_D)`$ has the positivity, known vacuum, exact gap, compactness, and trace-finiteness properties of Theorem [thm:main]; and, for every positive computable $`\beta`$,
>
> ```math
> Z_{H_e}(\beta)\equiv_T W_e.
> ```
>
> Each specialization is an integer sum of squares. The number of modes, the degree bound, and the known first two eigenstates are independent of $`e`$.

**Corollary** (Schatten norms) · `cor:schatten`

> For every positive computable $`\beta`$ and computable real $`p\ge1`$,
>
> ```math
> \lVert e^{-\beta H_e}\rVert_{S_p}
>        =Z_{H_e}(p\beta)^{1/p}\equiv_T W_e.
> ```
>
> The operator itself is a strongly computable positive contraction with known operator norm $`1`$ and known second eigenvalue $`e^{-\beta}`$.

**Theorem** (Thermal incomputability survives bounded perturbations) · `thm:robust`

> Let $`V`$ be bounded, self-adjoint, and strongly computable, with $`\lVert V\rVert\le B`$ for a known computable $`B`$. Then $`A=H+V`$, on $`\mathop{\mathrm{Dom}}(H)`$, is self-adjoint with compact resolvent, has finite heat trace at every $`\beta>0`$, and satisfies
>
> ```math
> \mathop{\mathrm{Tr}}(e^{-\beta A})\equiv_T\mathbf 0'
> ```
>
> at every positive computable $`\beta`$. If $`\lVert V\rVert<1/2`$, the ground state remains simple and its gap is at least $`1-2\lVert V\rVert`$.

**Corollary** (A noncommuting perturbation with the same known gap) · `cor:noncommuting`

> There is a bounded computable positive perturbation that does not commute with $`H`$, preserves its known simple energies $`0`$ and $`1`$, and still has halting-complete heat trace at every positive computable temperature.

<sub>Also in `paper/noncomputable_equilibrium.tex`, not listed: 6 lemmas, 1 remark.</sub>

## generic_information_law

**Optimal Generic Information from Discrete Logarithms — A Poisson–Dirichlet law at random primes** — [`generic_information_law.tex`](generic_information_law/generic_information_law.tex)

Packet notes: [`README.md`](generic_information_law/README.md).

**Theorem** (Deterministic optimal information curve) · `thm:det`

> For every integer $`N\ge2`$, put
>
> ```math
> L=\left\lceil \log_2N\right\rceil,\quad
>  \eta_N=\frac{\log(256L^2)}{\log N},\quad
>  \epsilon_N=\frac1{8192L^4},\quad
>  d_N=\epsilon_N+\frac{h(\epsilon_N)}{\log N},
> ```
>
> where $`h(u)=-u\log u-(1-u)\log(1-u)`$. Extend $`G_N`$ by zero to the left of zero and by one to the right of $`1/2`$. For every $`0\le t\le1/2`$,
>
> ```math
> G_N(t-\eta_N)\le F_N(t)\le G_N(t+\eta_N)+d_N.
> ```
>
> Consequently,
>
> ```math
> \left\lVert F_N-G_N\right\rVert_{L^1([0,1/2])}
>  \le2\eta_N+\frac{d_N}{2}
>  =O\!\left(\frac{\log\log N}{\log N}\right).
> ```
>
> The bound is uniform in $`N`$ and in the generic encoding alphabet.

**Theorem** (Random-prime information law) · `thm:prime`

> Assume the accepted prime-predecessor theorem. Let $`p_x`$ be uniform among primes $`3\le p\le x`$. Then
>
> ```math
> F_{p_x-1}\Longrightarrow F,\qquad
>  F(t)=\sum_{j\ge1}V_j\mathbf 1_{\{V_j\le2t\}},
>  \quad(V_j)\sim\mathop{\mathrm{PD}}(1),
> ```
>
> as random elements of $`L^1([0,1/2])`$. For any fixed $`0<t_1<\cdots<t_m<1/2`$, the corresponding vectors of values converge in distribution, and all their joint moments converge. In particular,
>
> ```math
> \begin{aligned}
> \mathbb E F(t)&=2t,\\
>  \mathop{\mathrm{Cov}}(F(s),F(t))
>  &=2\min(s,t)^2-\frac{(2s+2t-1)_+^2}{2},\\
>  \mathop{\mathrm{Var}} F(t)&=2t^2-\frac{(4t-1)_+^2}{2}.
> \end{aligned}
> ```

**Theorem** (A macroscopic information gap) · `thm:gap`

> For each $`0<t<1/2`$,
>
> ```math
> F(t)\in(0,1-2t)\cup\{1\}\quad\text{almost surely},
>  \qquad
>  \mathbb P(F(t)=1)=\rho\!\left(\frac1{2t}\right),
> ```
>
> where $`\rho`$ is the Dickman function. For $`1/4\le t<1/2`$, the full probability law is
>
> ```math
> \mathcal L(F(t))(dr)=
>  \frac{\mathbf 1_{\{0<r<1-2t\}}}{1-r}\,dr
>  +\bigl(1+\log(2t)\bigr)\delta_1(dr).
> ```

*Proof uses an imported input. Law of F(t) comes from accepted OpenAI prime-predecessor PD(1) theorem (limit statements); deterministic part proved.*

**Corollary** (Exact full-recovery density) · `cor:recoverydensity`

> Fix $`0<t<1/2`$. The asymptotic proportion of primes $`p`$ for which a deterministic generic algorithm recovers every exponent in the full group of order $`p-1`$, for every encoding, using at most $`\left\lfloor (p-1)^t\right\rfloor`$ queries, is
>
> ```math
> \rho\!\left(\frac1{2t}\right).
> ```
>
> The same proportion is the limit of $`\mathbb P(F_{p_x-1}(t)=1)`$.

**Corollary** (Integrated unrecovered information) · `cor:area`

> Under the same arithmetic input,
>
> ```math
> A_{p_x-1}:=\int_0^{1/2}\bigl(1-F_{p_x-1}(t)\bigr)\,dt
>  \Longrightarrow A:=\frac12\sum_jV_j^2.
> ```
>
> All moments converge, and $`\mathbb E A=1/4`$, $`\mathop{\mathrm{Var}} A=1/96`$.

*Proof uses an imported input. Under the same arithmetic input; proved by continuity/transfer using accepted prime-predecessor PD(1) theorem.*

**Theorem** (Simulation from the smooth component) · `thm:sim`

> Let $`Y\ge1`$, $`a=D_N(Y)`$, $`b=N/a>1`$, and $`r=P^-(b)`$, the least prime divisor of $`b`$. Suppose
>
> ```math
> \epsilon=\frac{\binom{T+3}{2}}r\le\frac12.
> ```
>
> For every adaptive generic algorithm using at most $`T`$ operations, there is a classical simulator $`K`$, given only $`X_a=X\bmod a`$ and the public parameters, such that
>
> ```math
> d_{\mathrm{TV}}\!\left(\mathcal L(X,Z),\mathcal L(X,K(X_a))\right)\le\epsilon.
> ```
>
> The simulator uses fresh randomness independent of $`X`$ conditional on $`X_a`$.

**Corollary** (Finite-order information upper bound) · `cor:upper`

> Under the hypotheses of Theorem [thm:sim],
>
> ```math
> \mathcal I_N(T)\le\log a+h(\epsilon)+\epsilon\log b.
> ```
>
> If $`b=1`$, or if the collision ceiling is too large to use this statement, the trivial bound $`\mathcal I_N(T)\le\log N`$ remains available.

**Corollary** (All bounded statistical objectives) · `cor:decision`

> For any payoff $`0\le\ell(X,d)\le1`$, a rule based on the generic transcript has expected payoff at most the best rule based on $`X\bmod a`$, plus $`\epsilon`$. In particular, if a Boolean function is balanced within every residue class modulo $`a`$, no such generic algorithm predicts it with success probability exceeding $`1/2+\epsilon`$.

**Theorem** (General arithmetic-to-information transfer) · `thm:transfer`

> Let random integers $`N_n\ge2`$ tend to infinity in probability. If their ranked logarithmic prime-factor partitions converge in law in $`\ell^1`$ to a mass partition $`V`$, then
>
> ```math
> F_{N_n}\Rightarrow\Phi(V)\quad\text{in }L^1([0,1/2]).
> ```
>
> At any finite list of positive times whose doubled values are almost surely not coordinates of $`V`$, the pointwise vectors converge as well.

**Proposition** (All marginal densities) · `prop:density`

> The law of $`M(a)`$ has atom $`\rho(1/a)`$ at one and density
>
> ```math
> f_a(m)=\rho(m/a)\sum_{k\ge1}\frac{g_a^{*k}(1-m)}{k!},
>  \qquad0<m<1-a.
> ```
>
> Only $`k`$ with $`ka<1-m`$ contribute, so the sum is finite.

**Proposition** (Small-budget fluctuations) · `prop:small`

> As $`a\downarrow0`$,
>
> ```math
> \frac{M(a)}a\Longrightarrow D,\qquad
>  \mathbb E e^{-sD}=\exp\left(\int_0^1\frac{e^{-su}-1}{u}\,du\right),\quad s\ge0.
> ```
>
> In particular $`\mathbb E D=1`$, $`\mathop{\mathrm{Var}} D=1/2`$.

<sub>Also in `generic_information_law.tex`, not listed: 3 lemmas, 3 remarks.</sub>

## geometric_sdp_lower_bounds

**Exponential SDP lower bounds for matching on a line and a one-unit transition for Euclidean TSP** — [`paper.tex`](geometric_sdp_lower_bounds/paper.tex)

Packet notes: [`README.md`](geometric_sdp_lower_bounds/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Source theorem, fixed shift; OpenAI [openai]) `thm:input`.

**Theorem** (Line matching, even exponentially large factors) · `thm:line`

> There are absolute constants $`\gamma,c>0`$ and $`N_0`$ with the following property. For every even $`N\ge N_0`$ and every integer $`1\le A\le 2^{\gamma N}`$, there is a fixed set $`S_{N,A}`$ of $`N`$ distinct integers of magnitude $`O(AN^2)`$ such that any common real SDP relaxation of perfect matchings on $`[N]`$ guaranteeing factor $`A`$ for every bijection $`p:[N]\to S_{N,A}`$, with costs $`c_{ij}=|p(i)-p(j)|`$, has order at least $`2^{cN}`$.
>
> Consequently, even an approximation factor $`2^{\gamma' N}`$, for some absolute $`\gamma'>0`$, on one-dimensional Euclidean instances with $`O(N)`$\-bit coordinates requires order $`2^{\Omega(N)}`$. For every fixed factor the same conclusion holds on an integer grid of diameter $`O(N^2)`$, and it requires only the headline fixed-shift theorem of [openai].

*Proof uses an imported input. Proved via slack lemma and uniform near-endpoint bound, but depends on imported OpenAI PSD-rank theorem (thm:input).*

**Theorem** (A one-unit TSP transition) · `thm:tsp`

> There are absolute constants $`\eta,b>0`$ such that for every sufficiently large $`N`$ divisible by four, an explicit family of $`N`$\-city Euclidean metrics with all nonzero distances in $`\{3,4,5\}`$ has the following properties. The metrics admit realizations in affine dimension $`N/2+1`$, with half-integral coordinates in an ambient dimension $`N+4`$. Each has TSP optimum $`7N/2+1`$.
>
> **(i)** Any common SDP relaxation of Hamiltonian cycles guaranteeing additive error $`\rho\le 1-2^{-\eta N}`$ has order at least $`2^{bN}`$.
>
> **(ii)** A common LP with $`O(N^2)`$ inequalities guarantees additive error $`1`$ for this family. In particular it admits an SDP of order $`O(N^2)`$.
>
> The fixed-error part of (i), for each fixed $`0\le\rho<1`$, also follows from the headline theorem in [openai] alone.

*Proof uses an imported input. Proved via explicit TSP construction and lemma slack; lower bound (i) uses imported OpenAI PSD-rank theorem.*

**Corollary** (Exponential worst-case gap for small common formulations) · `cor:gap`

> For any sequence of common SDP relaxations of order $`2^{o(N)}`$ containing all perfect matchings, for every sufficiently large even $`N`$ there is a relabelling of $`S_{N,\lfloor2^{\gamma N}\rfloor}`$ on which the factor-$`\lfloor2^{\gamma N}\rfloor`$ guarantee fails. The optimal integer solution is obtainable by sorting. In particular, this applies to common polynomial-size LPs and SDPs. The failure can be an unbounded relaxation, or a finite lower bound below the specified threshold; no positive relaxation value is presumed.

*Proof uses an imported input. Corollary of thm:line, which rests on imported OpenAI PSD-rank source theorem.*

**Corollary** (Relative approximation for this Euclidean TSP family)

> A common SDP with multiplicative guarantee $`1+1/(7N+1)`$ requires exponential order. Indeed, writing $`L=7N/2+1`$ for the true optimum, $`L/(1+1/(7N+1))=L-1/2`$. At the slightly weaker factor $`1+2/(7N)`$ the degree LP suffices, since $`L/(L-1)=1+2/(7N)`$. These are relative guarantees for the displayed family, not guarantees for arbitrary Euclidean TSP instances.

*Proof uses an imported input. Direct arithmetic from thm:tsp; exponential order relies on imported OpenAI PSD-rank theorem.*

Stated in the paper but not proved there:

**Theorem** (Source theorem, fixed shift; OpenAI [openai]) · `thm:input`

> There is an absolute $`c_0>0`$ such that for every fixed $`0<\varepsilon<1`$, $`\mathop{\mathrm{rank_{psd}}} B_n(\varepsilon)\ge 2^{c_0n}`$ for all sufficiently large even $`n`$ (the threshold can depend on $`\varepsilon`$).

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 2 lemmas, 2 remarks.</sub>

## gram_and_transport_research_2026-11-30

**Recovering every integral Gram realization — Quantum algorithms at small determinant and codimension** — [`gram_factorization/gram_factorization.tex`](gram_and_transport_research_2026-11-30/gram_factorization/gram_factorization.tex)

**Sharp truncation growth for simultaneous Euclidean couplings** — [`sharp_transport/sharp_transport.tex`](gram_and_transport_research_2026-11-30/sharp_transport/sharp_transport.tex)

Packet notes: [`README.md`](gram_and_transport_research_2026-11-30/README.md).

### `gram_factorization/gram_factorization.tex`

**Theorem** (Complete integral Gram recovery) · `thm:main`

> Assume the uniform quantum standard-lattice recovery theorem stated in Section [sec:oracle]. There is a uniform quantum algorithm with the following properties. Given a positive definite symmetric matrix $`G\in\mathbb Z^{n\times n}`$, $`n\geq1`$, an integer $`c\geq0`$, and an integer accuracy parameter $`k\geq1`$ (put $`\varepsilon=2^{-k}`$), it outputs a list of representatives of factors [eq:factor] modulo signed row permutations. Every output is an exact valid factor, and there are no duplicate representatives. With probability at least $`1-\varepsilon`$, every equivalence class occurs. On every run, its time is bounded by
>
> ```math
> (\beta+n+c+\log(1/\varepsilon)+2)^{O(1)}2^{O(F)},
> ```
>
> where all constants are absolute and
>
> ```math
> F=\log^2(n+c+2)+\log^2(\Delta+2)+c^3+c^2\log(\Delta+2),
>  \qquad \Delta=\det G.
> ```
>
> In particular, an empty output on a no-instance is certain. A false negative can occur only by omitting valid factors.

*Proof uses an imported input. Proved algorithmic deduction under the repository theorem accepted: imported Anthropic quantum unit-vector algorithm.*

**Corollary** (Quasipolynomial regime) · `cor:regime`

> Fix $`A,K>0`$. If $`\Delta\leq(n+2)^A`$ and $`c\leq\log^K(n+2)`$, complete recovery has running time
>
> ```math
> (\beta+n+c+\log(1/\varepsilon)+2)^{O(1)}
>  2^{\log^{O_{A,K}(1)}(n+2)}.
> ```
>
> For fixed $`c`$, the exponential factor can be taken to be $`2^{O_{A,c}(\log^2(n+2))}`$.

**Theorem** (Same-rank recovery) · `thm:square`

> If $`\Delta`$ is not a square, there is no integral $`n\times n`$ factor of $`G`$. If $`\Delta=D^2`$, all factors modulo signed row permutations can be listed with no false outputs and simultaneous completeness probability $`1-\varepsilon`$ in time
>
> ```math
> (\beta+\log(1/\varepsilon)+2)^{O(1)}
>  2^{O(\log^2(n+2)+\log^2(D+2))}.
> ```

**Corollary** (Complement enumeration) · `cor:compenum`

> For fixed rank $`c\geq1`$ and determinant $`d`$, an exhaustive list of Gram representatives, allowing isometric duplicates, can be generated within
>
> ```math
> 2^{O(c^3+c^2\log(d+2))}
> ```
>
> times a polynomial in their bit lengths. Enumerate the symmetric integer matrices in the box [eq:height], and keep exactly the positive definite matrices of determinant $`d`$.

<sub>Also in `gram_factorization/gram_factorization.tex`, not listed: 2 definitions, 5 lemmas.</sub>

### `sharp_transport/sharp_transport.tex`

**Theorem** (Sharp truncated order) · `thm:main`

> Let $`d\ge2`$, $`p>1`$, and $`\eta\ge1`$. Then
>
> ```math
> \frac13\eta^{1-1/p}
>  \le R_{d,p}(\eta)
>  \le\min\left\{\eta,\frac{pA_d}{p-1}\eta^{1-1/p}\right\}.
> ```
>
> More precisely, with
>
> ```math
> m_p(\eta):=
>  \left\lceil\frac{\pi}{2\arctan(\eta^{-1/p})}\right\rceil,
> ```
>
> the lower bound can be replaced by
>
> ```math
> R_{d,p}(\eta)\ge 1+\frac{\eta-1}{m_p(\eta)}.
> ```
>
> Consequently
>
> ```math
> R_{d,p}(\eta)=\Theta_{d,p}(\eta^{1-1/p}),\qquad
>  \liminf_{\eta\to\infty}
>  \frac{R_{d,p}(\eta)}{\eta^{1-1/p}}\ge\frac2\pi.
> ```
>
> A single simultaneous coupling achieves the upper bound in [eq:main] for all $`p>1`$ and all $`\eta\ge1`$. The same conclusions hold for $`\mathcal P_p(\mathbb R^d)`$.

**Proposition** (A common weak-$`L^1`$ bound) · `prop:tail`

> The coupling of Lemma [lem:input] satisfies, for every $`r>0`$,
>
> ```math
> \mathbb P\{\left\lVert X_\mu-X_\nu\right\rVert_2>r\}
>  \le \min\left\{1,\frac{A_dW_1(\mu,\nu)}{r}\right\}.
> ```

**Proposition** (Exact edge minimax value) · `prop:cycle`

> For $`p>0`$, $`\eta\ge1`$, and $`m\ge2`$,
>
> ```math
> \begin{aligned}
> &\inf_{(X_0,\ldots,X_{m-1})}
>  \max_{0\le j<m}
>  \mathbb E\min\left\{
>   \frac{\left\lVert X_j-X_{j+1}\right\rVert_2^p}{a_m^p},\eta\right\}
>  \\
>  &\hspace{25mm}=1+\frac{\min\{K_{m,p},\eta\}-1}{m},
> \end{aligned}
> ```
>
> where $`X_j\sim\mu_j`$ and $`X_m:=X_0`$. This minimax problem concerns the $`m`$ cycle edges; it is not a claim of an exact value for all pairs or for [eq:definition].

**Corollary** (Common randomness on a bounded target) · `cor:bounded`

> Let $`K\subset\mathbb R^d`$ be a bounded Borel set of diameter $`D_K`$, and $`p>1`$. There is a simultaneous coupling of all laws supported on $`K`$ such that
>
> ```math
> \left\lVert X_\mu-X_\nu\right\rVert_{L^p}
>  \le\left(\frac{pA_d}{p-1}D_K^{p-1}W_1(\mu,\nu)\right)^{1/p}
>  \le\left(\frac{pA_d}{p-1}D_K^{p-1}W_p(\mu,\nu)\right)^{1/p}.
> ```
>
> If $`K`$ contains a nondegenerate planar circle, the exponent $`1/p`$ of $`W_p`$ cannot be increased in a uniform estimate over all laws on $`K`$, for any simultaneous coupling.

<sub>Also in `sharp_transport/sharp_transport.tex`, not listed: 1 definition, 1 lemma.</sub>

## hidden_common_noise_research

**Sharp One-Bit Information Bounds for Hidden Common Noise — Convex entropy radii, equality cases, and fractional resampling** — [`paper.tex`](hidden_common_noise_research/paper.tex)

Packet notes: [`README.md`](hidden_common_noise_research/README.md).

**Theorem** (Sharp information bound for hidden common noise) · `thm:main`

> For every balanced randomized binary summary,
>
> ```math
> \boxed{\quad I(U;Y)\le
>  \psi\!\left(\bar\rho\,\psi^{-1}(I(U;X))\right).\quad}
> ```
>
> For every $`J\in[0,L]`$, this bound is attained with $`I(U;X)=J`$: take $`u(x)=a x_i`$ with $`a=\psi^{-1}(J)`$. In particular, for every balanced deterministic Boolean function $`f`$,
>
> ```math
> I(f(X);Y)\le\psi(\bar\rho).
> ```
>
> In bits the latter bound is $`1-h_2((1-\bar\rho)/2)`$.

**Theorem** (Complete equality classification) · `thm:equality`

> In Theorem [thm:main] the following are all equality cases.
>
> **1\.** If $`\mu((0,1))>0`$, equality holds exactly for soft coordinates $`u(x)=a x_i`$, including $`a=0`$.
>
> **2\.** If $`\mu=(1-q)\delta_0+q\delta_1`$ with $`0<q<1`$, equality holds exactly when $`\left\lvert u(x)\right\rvert`$ is constant. Equivalently, $`u=a f`$ for a balanced Boolean $`f`$ and $`0<a\le1`$, or $`u=0`$.
>
> **3\.** If $`\mu=\delta_0`$ or $`\mu=\delta_1`$, every balanced $`u`$ is an equality case.

**Proposition** (Quantitative radial stability) · `prop:radial-stability`

> Let $`u`$ be a nonzero real field on any finite probability space, with $`\left\lvert u\right\rvert\le1`$, and put $`M=\mathcal R(u)`$. For every $`0<c<1`$,
>
> ```math
> c\mathcal R(u)-\mathcal R(cu)\ge
>  \frac{c(1-c)}{256\mathcal R(u)}\mathop{\mathrm{Var}}(u^2).
> ```
>
> No balance hypothesis is required for this analytic inequality. The constant $`1/256`$ is explicit; no optimality of that constant is claimed.

**Corollary** (An explicit information deficit) · `cor:reset-stability`

> For balanced $`u`$ and $`\mu=(1-q)\delta_0+q\delta_1`$, $`0<q<1`$,
>
> ```math
> \psi\!\left(q\psi^{-1}(\mathcal I(u))\right)-\mathcal I(T_\mu u)
>  \ge\frac{q^2(1-q)}{512}\mathop{\mathrm{Var}}(u^2).
> ```
>
> Thus a small information deficit forces the squared conditional reliability $`u(x)^2`$ to be nearly constant, independently of dimension.

**Theorem** (Sharp nonlocal entropy dissipation) · `thm:generator`

> Let $`u:\Omega_n\to(-1,1)`$ be balanced, and put $`a=\psi^{-1}(\mathcal I(u))`$. Then
>
> ```math
> \boxed{\quad
>  \mathbb E[(\mathop{\mathrm{atanh}} u)\mathcal Lu]\ge
>  \lambda\,a\mathop{\mathrm{atanh}} a.\quad}
> ```
>
> At $`a=0`$ the right side is defined as zero. For every balanced $`u:\Omega_n\to[-1,1]`$ and every $`t\ge0`$,
>
> ```math
> \boxed{\quad
>  \mathcal I(e^{-t\mathcal L}u)
>  \le\psi\!\left(e^{-\lambda t}\psi^{-1}(\mathcal I(u))\right).\quad}
> ```
>
> Interior soft coordinates attain the dissipation bound. Soft coordinates attain the finite-time bound at every initial information level, including the endpoint. Thus the constant and the entire profile are optimal.

**Corollary** (The same optimal profile for every fractional power) · `cor:fractional`

> For $`0<\alpha<1`$, define $`N^\alpha`$ by $`N^\alpha\chi_S=|S|^\alpha\chi_S`$, with $`0^\alpha=0`$. For every balanced interior $`u`$,
>
> ```math
> \mathbb E[(\mathop{\mathrm{atanh}} u)N^\alpha u]\ge a\mathop{\mathrm{atanh}} a,\qquad
>  a=\psi^{-1}(\mathcal I(u)).
> ```
>
> For every balanced $`u`$ with $`\left\lvert u\right\rvert\le1`$,
>
> ```math
> \mathcal I(e^{-tN^\alpha}u)\le
>  \psi\!\left(e^{-t}\psi^{-1}(\mathcal I(u))\right).
> ```
>
> These bounds are exact, independently of $`n`$ and $`\alpha`$. For interior nonzero $`u`$, equality in [eq:fractionalD] forces $`u`$ to be a soft coordinate.

**Corollary** (Several stages with dependent environmental qualities) · `cor:stages`

> Consider finitely many successive stages. Their quality vector $`(R_1,\ldots,R_m)\in[0,1]^m`$ may have arbitrary dependence but is independent of the input and summary. Conditional on this entire vector, the stage and coordinate errors are independent. Then the sharp bound [eq:main] holds with
>
> ```math
> \bar\rho=\mathbb E\left[\prod_{j=1}^mR_j\right].
> ```
>
> If the qualities are independent, this equals $`\prod_j\mathbb E R_j`$.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 3 remarks.</sub>

## injective_polynomial_research

**Polynomial injections with undecidable images — Single-fold universality, efficient inversion off powers, and noncomputable inverse growth** — [`paper.tex`](injective_polynomial_research/paper.tex)

Packet notes: [`README.md`](injective_polynomial_research/README.md).

**Theorem** (Universal square-trace injection) · `thm:main`

> Assume (SF). For every c.e. $`S\subseteq\mathbb N`$, there exist a positive integer $`m`$ and an integer polynomial $`P:\mathbb N^{m+1}\to\mathbb N`$ of degree at most $`2m+18`$ such that:
>
> **(i)** $`P`$ is injective on its entire domain, not just on a Diophantine subset.
>
> **(ii)** For every $`a\in\mathbb N`$, $`a^2\in\mathop{\mathrm{im}} P`$ if and only if $`a\in S`$. If so, the unique preimage has first coordinate $`a`$.
>
> **(iii)** There is a deterministic algorithm which, given a nonsquare $`y\in\mathbb N`$, decides whether $`y\in\mathop{\mathrm{im}} P`$, and if so produces its unique preimage, in time polynomial in $`\log(2+y)`$.
>
> **(iv)** Writing $`U=\lfloor\sqrt X\rfloor`$, for every integer $`X\ge1`$,
>
> ```math
> \#(\mathop{\mathrm{im}} P\cap[0,X])\le U+1+2U(1+\log U).
> ```
>
> In particular the image has asymptotic density zero.
>
> **(v)** For each fixed $`P`$ constructed here, $`\mathop{\mathrm{im}} P\equiv_T S`$. For nonempty proper $`S`$, the equivalence holds under polynomial-time many-one reductions.

*Proof uses an imported input. Proved assuming (SF), the OpenAI family 242 single-fold theorem; also shown equivalent to it (thm:equiv).*

**Corollary** (Arbitrarily sparse universal polynomial images) · `cor:power`

> For each fixed integer $`r\ge2`$, replace [eq:P] by $`P_r=u^r+v`$. All conclusions of Theorem [thm:main] hold with squares replaced by $`r`$th powers, degree at most $`r(m+9)`$, and $`U=\lfloor X^{1/r}\rfloor`$ in the counting bound. In particular, for any fixed $`\epsilon>0`$ there is a polynomial injection with c.e.-complete image having $`O(X^\epsilon)`$ values at most $`X`$.

**Theorem** (Cubic universal line-trace embedding) · `thm:cubic`

> For every c.e. $`S\subseteq\mathbb N`$, assuming (SF), there exist fixed $`m,\ell\ge1`$ and an injective polynomial map
>
> ```math
> G:\mathbb N^{m+1}\longrightarrow\mathbb Z^{1+\ell+\ell m}
> ```
>
> of total degree at most three such that $`G`$ has the exact trace $`\{(a,0,\ldots,0):a\in S\}`$ on the nonnegative first-coordinate axis. Membership and inversion away from that axis are polynomial-time in the full binary query length. Its image has the same Turing degree as $`S`$.

**Corollary** (Nonnegative vector outputs) · `cor:nat`

> A similar line-trace theorem with codomain $`\mathbb N^{m+2}`$ and degree at most five holds, using $`G_+(a,w)=(a,F(a,w),F(a,w)w_1,\ldots,F(a,w)w_m)`$.

**Proposition** (Exact degree of the inverse modulus) · `prop:degree`

> For the polynomial constructed for $`S`$ in Theorem [thm:main], $`H_P\equiv_T S`$ (the same statement holds for $`P_r`$).

**Theorem** (Eventual Busy-Beaver growth) · `thm:bb`

> Assume (SF). There exists a fixed injective integer polynomial $`P:\mathbb N^d\to\mathbb N`$ satisfying Theorem [thm:main], with c.e.-complete image and with the following property:
>
> ```math
> \forall g:\mathbb N\to\mathbb N\text{ total computable},\quad
>  \exists X_0\ \forall X\ge X_0,\qquad H_P(X)>g(X).
> ```
>
> The same property can be arranged for every fixed $`P_r`$ in Corollary [cor:power], using the same underlying $`F`$.

**Corollary** (No effective discrete properness) · `cor:proper`

> For the polynomial in Theorem [thm:bb], there is no total computable $`b`$ such that $`P(z)\le X`$ implies $`\|z\|_\infty\le b(X)`$. In fact no total computable $`b`$ bounds this height for all sufficiently large $`X`$.

**Theorem** (Equivalence with the single-fold theorem) · `thm:equiv`

> Over ordinary classical computability and elementary polynomial arithmetic, the following assertions are equivalent:
>
> **(a)** (SF), in every positive arity.
>
> **(b)** For every c.e. $`S\subseteq\mathbb N`$, there exists an injective integer polynomial $`P:\mathbb N^d\to\mathbb N`$ with $`a^2\in\mathop{\mathrm{im}} P\iff a\in S`$.
>
> **(c)** The full assertion of Theorem [thm:main], for every c.e. $`S\subseteq\mathbb N`$.

**Corollary** (Completeness of range counting)

> For each fixed $`P`$ from Theorem [thm:main], the counting function $`N_P(X)=\#\{z:P(z)\le X\}`$ has the same Turing degree as $`S`$. In particular it can be noncomputable despite its finite values and explicit sublinear upper bound.

**Corollary** (Fixed-polynomial promise problem)

> For a fixed polynomial $`P`$ as in Theorem [thm:bb], the input-only-in-the-target problem of deciding whether $`P(z)=y`$ has a natural solution is c.e.-complete, even under the promise that $`y`$ is a square and that every target has at most one preimage. Its restriction to nonsquares is in deterministic polynomial time.

<sub>Also in `paper.tex`, not listed: 1 definition, 2 lemmas, 1 remark.</sub>

## integral_sums_of_squares_research

**A determinant-parameter quantum algorithm for integral sums of squares** — [`paper.tex`](integral_sums_of_squares_research/paper.tex)

Packet notes: [`README.txt`](integral_sums_of_squares_research/README.txt).

**Theorem** (All representations and minimum length) · `thm:main`

> For every $`G`$ as above and accuracy parameter $`p\geq2`$, with $`\varepsilon=2^{-p}`$, there is a quantum algorithm that outputs a finite list of pairwise inequivalent integer factors of $`G`$ with the following properties.
>
> **(i)** Every factor in the list satisfies $`B^{\mathsf T}B=G`$, on every run.
>
> **(ii)** With probability at least $`1-\varepsilon`$, the list contains every factorization class after removal of zero rows.
>
> **(iii)** Its running time is
>
> ```math
> 2^{O(\log^2(n+D+2)+D^2\log(D+2))}\,
> \mathop{\mathrm{poly}}(\beta+\log(1/\varepsilon)).
> ```
>
> An empty list gives a bounded-error nonexistence decision. Taking the smallest row count in a nonempty list gives $`\ell(G)`$ with probability at least $`1-\varepsilon`$, together with a factor attaining it.

*Proof uses an imported input. Proved in sections oracle-proof using imported Anthropic quantum orthogonal-decomposition algorithm (accepted source theorem).*

**Theorem** (Prescribed excess dimension) · `thm:fixedk`

> Let $`k\geq0`$ and $`N=n+k`$. Deciding and constructing an integer matrix $`B\in\mathbb Z^{N\times n}`$ with $`B^{\mathsf T}B=G`$ can be done, with no false positive and failure probability at most $`\varepsilon`$ on a positive instance, in time
>
> ```math
> 2^{O(\log^2(N+2)+\log^2(D+2)+k^2\log((k+2)(D+2)))}
> \mathop{\mathrm{poly}}(\beta+k+\log(1/\varepsilon)).
> ```
>
> Zero rows are allowed in this fixed-size question. The same bound enumerates all classes with at most $`N`$ nonzero rows when $`k\leq D-1`$, by scanning the smaller excess dimensions as well. Its output is always sound and is complete with probability at least $`1-\varepsilon`$.

*Proof uses an imported input. Same imported Anthropic quantum algorithm; "This proves Theorems main and fixedk".*

**Theorem** (Ambiguity bounded by the determinant) · `thm:count`

> For every rank $`n`$ and every positive-definite integral $`G`$ with determinant $`D`$, the number of inequivalent integral Gram factorizations without zero rows is at most $`F(D)`$. In particular it is $`2^{O(D^2\log(D+2))}`$, independently of $`n`$ and of the sizes of the coefficients of $`G`$.

**Corollary** (Quasipolynomial regimes) · `cor:regimes`

> Fix the error tolerance, or more generally allow $`p\leq\beta^{O(1)}`$. For every fixed $`A>0`$, Theorem [thm:main] runs in quantum quasipolynomial time in $`\beta`$ on inputs satisfying
>
> ```math
> D\leq \bigl(\log_2(\beta+2)\bigr)^A.
> ```
>
> For every fixed excess dimension $`k`$ and fixed $`A>0`$, Theorem [thm:fixedk] is quantum quasipolynomial on $`D\leq\beta^A`$.

<sub>Also in `paper.tex`, not listed: 6 lemmas.</sub>

## ising_locality_and_smooth_volume_2026-11-30

**An inverse-radius obstruction to local sampling at the tree Ising reconstruction threshold** — [`critical_ising_locality.tex`](ising_locality_and_smooth_volume_2026-11-30/critical_ising_locality.tex)

**Exact Volume Complexity Arbitrarily Close to a Euclidean Ball — A direct permanent encoding in analytic strictly convex bodies** — [`smooth_volume_complexity.tex`](ising_locality_and_smooth_volume_2026-11-30/smooth_volume_complexity.tex)

Packet notes: [`README.md`](ising_locality_and_smooth_volume_2026-11-30/README.md).

### `critical_ising_locality.tex`

**Theorem** (Critical obstruction) · `thm:critical`

> Let $`X`$ have the critical free Ising law $`\mu_{b^{-1/2}}`$, and let $`Y`$ have the law of any real radius-$`R`$ IID block factor. Every invariant joining satisfies
>
> ```math
> \mathbb E[(X_o-Y_o)^2]\ \ge\ K_d(R),\qquad
>  K_d(R):=\frac{d\eta_*}{2((d-2)R+d-1)}.
> ```
>
> Consequently:
>
> **(i)** Every exact IID representation satisfies $`\delta_R\ge K_d(R)`$.
>
> **(ii)** Every determining radius for an exact coding satisfies
>
> ```math
> \mathbb P(\mathcal R>R)\ge K_d(R),\qquad R=0,1,2,\ldots.
> ```
>
> In particular $`\mathbb E\mathcal R=\infty`$.
>
> **(iii)** If $`Y`$ is binary, then every invariant joining satisfies
>
> ```math
> \mathbb P(X_o\ne Y_o)\ge\frac{K_d(R)}4.
> ```
>
> Only the covariance identities [eq:isingcov], not the other features of the Ising law, are needed for [eq:criticalmse].

**Theorem** (Below-threshold formula) · `thm:general`

> Let $`0\le\theta\le b^{-1/2}`$ and set $`q=b\theta^2\in[0,1]`$. For an integer $`n>2R`$, define
>
> ```math
> \begin{split}
>  L_n&=an+c,\\
>  m_n(q)&=c q^{n/2},\\
>  V_n(q)&=c\left(1+q^n+a\sum_{j=1}^{n-1}q^j\right).
>  \end{split}
> ```
>
> For every invariant joining of $`X\sim\mu_\theta`$ to a radius-$`R`$ IID block factor $`Y`$,
>
> ```math
> \mathbb E[(X_o-Y_o)^2]\ge
>  B_{d,n}(q):=
>  \left(\frac{m_n(q)}{
>  \sqrt{V_n(q)+L_nm_n(q)}+\sqrt{V_n(q)}}\right)^2.
> ```
>
> In particular, with $`n=2R+1`$,
>
> ```math
> \begin{aligned}
> \mathbb E[(X_o-Y_o)^2]
>  &\ge\frac{c}{L_n}\left(\sqrt{1+q^{n/2}}-1\right)^2,
>  \\
>  \mathbb E[(X_o-Y_o)^2]
>  &\ge K_d(R)q^{2R+1}.
> \end{aligned}
> ```
>
> Every exact determining radius satisfies the same lower bounds for $`\mathbb P(\mathcal R>R)`$.

**Corollary** (Diverging expected radius) · `cor:mean`

> For $`0<q<1`$, every exact determining radius obeys
>
> ```math
> \mathbb E\mathcal R\ge
>  \frac{d\eta_*}{2(d-1)q}
>  \log\frac1{1-q^2}.
> ```
>
> More precisely, there is a constant $`C_d<\infty`$, independent of the coding and of $`q`$ sufficiently close to one, such that
>
> ```math
> \mathbb E\mathcal R\ge
>  \frac{d\eta_*}{2(d-2)}\log\frac1{1-q}-C_d.
> ```
>
> At $`q=1`$ the expected radius is infinite. The conclusions do not presuppose existence of a finitary code at any specified parameter.

**Proposition** (Finite covariance range) · `prop:finiterange`

> Let $`X`$ be any invariant centered field with $`\mathbb E X_uX_v=\theta^{\mathop{\mathrm{dist}}(u,v)}`$ and $`0\le\theta\le b^{-1/2}`$. Let $`Y`$ be an invariant real field with finite second moment such that
>
> ```math
> \mathop{\mathrm{Cov}}(Y_o,Y_v)=0\qquad\text{whenever }\mathop{\mathrm{dist}}(o,v)>2R.
> ```
>
> Then every invariant joining of $`X`$ and $`Y`$ satisfies [eq:exactroot] for every $`n>2R`$, and therefore [eq:strongsimple] and [eq:uniformsimple]. At criticality the squared error is at least $`K_d(R)`$. This includes every field whose random variables on sets separated by distance greater than $`2R`$ are independent, whether or not that field is an IID factor.

**Theorem** (Sharpness for the covariance class) · `thm:gaussian`

> There is an $`\mathop{\mathrm{Aut}}(T_d)`$\-equivariant linear Gaussian IID factor $`G`$ with
>
> ```math
> \mathbb E G_o=0,\qquad \mathbb E G_uG_v=b^{-\mathop{\mathrm{dist}}(u,v)/2}.
> ```
>
> It admits radius-$`R`$ linear block-factor approximations $`G^{(R)}`$ such that
>
> ```math
> \mathbb E[(G_o-G_o^{(R)})^2]
>  \sim\frac{4d}{\pi^2(d-2)}\frac1R\qquad(R\to\infty).
> ```
>
> Thus squared-error approximation has order $`R^{-1}`$ in this covariance class. The process $`G`$ is Gaussian, not Ising.

<sub>Also in `critical_ising_locality.tex`, not listed: 2 definitions, 5 lemmas.</sub>

### `smooth_volume_complexity.tex`

**Theorem** (Near-sphere volume encoding) · `thm:main`

> Let $`n\ge1`$ and $`0<\delta\le(112n^2M_n)^{-1}`$. Define
>
> ```math
> K_{X,\delta}=\left\{(x,y)\in\mathbb R^n\times\mathbb R:
>  \left\lVert x\right\rVert^2\le1,\quad
>  y^2\le(1-\left\lVert x\right\rVert^2)(1+\delta P_X(x))^2\right\}.
> ```
>
> For every $`X\in[-1,1]^{n\times n}`$:
>
> **(i)** $`K_{X,\delta}`$ is a compact convex body with real-analytic boundary and everywhere positive principal curvatures. It is invariant under both $`(x,y)\mapsto(-x,y)`$ and $`(x,y)\mapsto(x,-y)`$, and therefore is centrally symmetric.
>
> **(ii)** It satisfies
>
> ```math
> (1-\delta)\mathbb B^{n+1}\subseteq K_{X,\delta}
>  \subseteq(1+\delta)\mathbb B^{n+1}.
> ```
>
> **(iii)** Its normalized volume is the polynomial
>
> ```math
> V_{n,\delta}(X):=\frac{\mathop{\mathrm{vol}}(K_{X,\delta})}{\kappa_{n+1}}
>  =1+\delta a_n\mathop{\mathrm{per}}(X).
> ```
>
> **(iv)** The two defining polynomials have degree at most $`4n+2`$ in the spatial coordinates and admit an arithmetic-circuit description of size $`O(n^2)`$, with the entries of $`X`$ and the constant $`\delta`$ as coefficients. If these coefficients are rational, their required encoding length is polynomial in the parameter encoding length and $`n`$.
>
> For an integer $`k\ge2`$ and rational $`0<\varepsilon\le1/2`$, the explicit choice
>
> ```math
> \delta=\delta_{n,k,\varepsilon}:=
>  \frac{\varepsilon}{112(2n+1)^{k+2}(4n)^n}
> ```
>
> makes the boundary an $`\varepsilon`$\-small $`C^k`$ perturbation of the sphere, in the extension norm specified in Section [sec:regularity], and puts every principal curvature in $`[1-\varepsilon,1+\varepsilon]`$.

**Corollary** (Arithmetic and border lower bounds) · `cor:lower`

> Accept the repository theorem [eq:input-lower]. For any allowed nonzero choice of $`\delta`$ depending only on $`n`$, each arithmetic circuit computing $`V_{n,\delta}(X)`$ on a nonempty real open subset of $`(-1,1)^{n^2}`$ has more than $`L(n)-4`$ gates for all sufficiently large $`n`$. The identical conclusion holds for formal border circuits computing the polynomial $`V_{n,\delta}`$. In particular it holds with $`\delta=\delta_{n,k,\varepsilon}`$, for every prescribed $`k`$ and $`\varepsilon`$ as above, even when $`\varepsilon`$ decreases with $`n`$.

*Proof uses an imported input. Accept the repository theorem (input-lower); exact part proved from it (s+4&gt;L(n)).*

<sub>Also in `smooth_volume_complexity.tex`, not listed: 1 definition, 2 lemmas.</sub>

## local_global_undecidability

**Undecidable rational points on everywhere locally soluble smooth quadratic complete intersections** — [`paper.tex`](local_global_undecidability/paper.tex)

Packet notes: [`README.md`](local_global_undecidability/README.md).

**Theorem** (Uniform smooth integral model) · `thm:main`

> There is an effective map from every integer polynomial $`f(X_1,\dots,X_n)`$ to a finite list of polynomials $`P_1,\dots,P_r\in\mathbb Z[Z_1,\dots,Z_N]`$ such that the closed subscheme
>
> ```math
> V_f=\mathop{\mathrm{Spec}}\mathbb Z[Z_1,\dots,Z_N]/(P_1,\dots,P_r)
> ```
>
> has the following properties:
>
> **(i)** The list is a regular sequence, and every $`P_i`$ has total degree at most two and coefficients in $`\{-1,0,1\}`$. Every equation involves at most three distinct variables. Optionally, every variable occurs in at most three equations as well.
>
> **(ii)** $`V_f\to\mathop{\mathrm{Spec}}\mathbb Z`$ is smooth of relative dimension $`n+3`$ and every geometric fiber is integral. In particular every reduction modulo a prime is smooth and geometrically integral.
>
> **(iii)** $`V_f(\mathbb R)\ne\varnothing`$ and $`V_f(\mathbb Z_p)\ne\varnothing`$ for every prime $`p`$. Moreover, $`V_f(\mathbb Z/m\mathbb Z)\ne\varnothing`$ for every positive integer $`m`$.
>
> **(iv)** $`V_f(\mathbb Q)\ne\varnothing`$ if and only if $`f`$ has a rational zero.
>
> **(v)** With sparse monomials, binary coefficients and binary exponents, and an explicitly listed set of input variables, the map can be implemented in time polynomial in the input encoding length.

**Corollary** · `cor:undec`

> Assuming (H), rational-point existence is undecidable on the simultaneous promise (i)–(iii) of Theorem [thm:main]. A $`0'`$ oracle solves the promised problem, and conversely any oracle solving the promised problem computes $`0'`$ with all queries inside the promise. The computably indexed set $`\{f:V_f(\mathbb Q)\ne\varnothing\}`$ has Turing degree $`0'`$.

**Corollary** (No effective height bound) · `cor:height`

> Assuming (H), no total computable function of the bit length of a presentation satisfying the promises of Theorem [thm:main] bounds the height of a smallest rational point on every member having a rational point. The statement also holds with the full presentation, rather than its length, as input.

**Corollary** (No complete effective negative certificate system) · `cor:cert`

> Assuming (H), there is no computably enumerable collection of pairs of valid presentations and finite certificates that is sound for absence of rational points on the promised class and complete for all its negative instances. In particular there is no uniform algorithmically checkable finite obstruction system that detects all local–global failures in this class.

**Theorem** · `thm:hyp`

> Assuming (H), rational-point existence has Turing degree $`0'`$ (with the same promise-oracle convention) even for single integral equations of total degree at most $`18`$ defining smooth geometrically integral affine hypersurfaces over $`\mathbb Q`$, with a real point and a nonsingular point modulo every prime, hence an integral $`p`$\-adic point for every prime.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 1 remark.</sub>

## local_inference_hardness_2026-11-30

**Exact local inference near the uniform assignment model — A single matching probability remains algebraically hard under symmetry, double stochasticity, and a fixed uniform diagonal** — [`paper.tex`](local_inference_hardness_2026-11-30/paper.tex)

Packet notes: [`README.md`](local_inference_hardness_2026-11-30/README.md).

**Theorem** (Local scalar inference lower bound) · `thm:main`

> Assume [eq:premise]. There are constants $`c_*>0`$ and $`N_*>0`$ such that, for every $`N\geq N_*`$ and every nonempty relatively open set $`\mathcal O\subset\mathcal S_N^+`$, any rational arithmetic circuit defined on $`\mathcal O`$ and equal there to $`\mu_{12}`$ has size at least
>
> ```math
> \exp\!\left(c_*\,\frac{(\log N)^2}{(\log\log N)^2}\right).
> ```
>
> The same lower bound holds for the worst-case depth of any bounded-depth exact arithmetic computation tree correct on $`\mathcal O`$.

**Corollary** (An arbitrarily small neighborhood is enough) · `cor:arbitrary`

> Let $`(\delta_N)`$ be any sequence with $`0<\delta_N<1`$. The lower bound [eq:main-bound] holds for exact computation of $`\mu_{12}`$ on $`\mathcal S_N(\delta_N)`$, with the same $`c_*`$ and $`N_*`$. No lower bound on the rate at which $`\delta_N`$ tends to zero is needed.

*Proof uses an imported input. Follows from thm:main and imported permanent circuit lower bound (premise P); "no lower bound on rate of delta\_N needed".*

**Theorem** (The finite response already contains the obstruction) · `thm:jet`

> Let $`J_N`$ be the total-degree-$`(N-1)`$ Taylor polynomial at $`H=0`$ of $`H\mapsto\mu_{12}(U_N+H)`$, restricted to $`\mathcal T_N`$. Under the degree-component border lower bound stated in [oai], both the exact arithmetic circuit size and the ordinary border arithmetic circuit size of $`J_N`$ satisfy [eq:main-bound], after possibly changing $`c_*`$ and $`N_*`$. A fixed rational linear coordinate chart for $`\mathcal T_N`$ may be used to regard $`J_N`$ as an ordinary polynomial.

*Proof uses an imported input. Uses degree-component border lower bound imported from [oai]; reduction proved.*

**Theorem** (Restriction-preserving permanent reduction) · `thm:transfer`

> There is an absolute constant $`K`$ with the following property. Let $`N\geq6`$, let
>
> ```math
> n=\lfloor N/2\rfloor-2,\qquad m=n+2,\qquad M=2m\in\{N,N-1\},
> ```
>
> and suppose an $`s`$\-gate rational arithmetic circuit computes $`\mu_{12}`$ on a nonempty relatively open positive patch of $`\mathcal S_N`$. Then the generic permanent $`\mathop{\mathrm{per}}_n`$ has a division-free arithmetic circuit of size at most
>
> ```math
> K N^8(s+1).
> ```
>
> If the given circuit is defined at $`U_N`$, the construction uses the explicit normalization $`\mathop{\mathrm{per}}U_N=N!/N^N`$. For an arbitrary patch a suitable positive rational base matrix is chosen and its permanent is hardwired as one permitted scalar constant.

**Proposition** (Uniform approximation and total variation) · `prop:flat`

> Let $`A`$ be any positive $`N\times N`$ matrix with $`|Na_{ij}-1|\leq\delta<1`$, and put
>
> ```math
> R_\delta=\left(\frac{1+\delta}{1-\delta}\right)^N.
> ```
>
> Then, for every $`i,j`$,
>
> ```math
> \frac{R_\delta^{-1}}N\leq\mu_{ij}(A)\leq\frac{R_\delta}N,
>  \qquad
>  \left|\mu_{ij}(A)-\frac1N\right|\leq\frac{R_\delta-1}{N}.
> ```
>
> If $`\mathrm{Unif}(S_N)`$ denotes the uniform law on permutations, then
>
> ```math
> \mathop{\mathrm{TV}}\bigl(\Pr_A,\mathrm{Unif}(S_N)\bigr)\leq\frac{R_\delta-1}{2}.
> ```
>
> In particular, if $`0\leq\delta\leq1/(10N)`$, then
>
> ```math
> \left|\mu_{ij}(A)-\frac1N\right|\leq6\delta,
>  \qquad
>  \mathop{\mathrm{TV}}\bigl(\Pr_A,\mathrm{Unif}(S_N)\bigr)\leq3N\delta.
> ```

**Proposition** (The matrix itself is spectrally well mixed) · `prop:mix`

> If $`A\in\mathcal S_N(\delta)`$, every eigenvalue of $`A`$ on $`\mathbf 1^\perp`$ has absolute value at most $`\delta`$.

<sub>Also in `paper.tex`, not listed: 6 lemmas, 1 remark.</sub>

## local_probabilities_and_rational_rank

**Local optical probabilities require superpolynomial smooth and algebraic computation** — [`optics/local_optical_probability.tex`](local_probabilities_and_rational_rank/optics/local_optical_probability.tex)

**Undecidable Rational Orthogonal Rank with Complete Local Realizability** — [`orthogonality/rational_orthogonal_rank.tex`](local_probabilities_and_rational_rank/orthogonality/rational_orthogonal_rank.tex)

Packet notes: [`README.txt`](local_probabilities_and_rational_rank/README.txt).

### `optics/local_optical_probability.tex`

**Theorem** (Smooth probability-estimation lower bound) · `thm:main`

> Assume that for some $`c>0`$ and all sufficiently large $`n`$, every real arithmetic circuit for $`\mathop{\mathrm{per}}_n`$ has more than $`n^{c(\log_2 n)^{1/3}}`$ gates, with constants and inputs counted. For every fixed $`r`$, any regular smooth estimator satisfying [eq:success] obeys
>
> ```math
> s+1\ \ge\ C_r^{-1}
>  n^{\,c(\log_2 n)^{1/3}-(r+6)}
> ```
>
> for a constant $`C_r`$ depending only on $`r`$. In particular,
>
> ```math
> s\ge n^{\Omega((\log n)^{1/3})}.
> ```
>
> The threshold in this asymptotic statement depends on $`r`$ and the source lower bound. The estimate is independent of the sizes of the neighborhood, approximation factors, derivatives, and positive success probability.

*Proof uses an imported input. The accepted permanent lower bound proves Theorem main (imported Anthropic/OpenAI); transfer proved.*

**Theorem** (Arithmetic computation with arbitrary divisions) · `thm:rational`

> Assume also the border permanent lower bound in the source repository. Consider a jointly measurable randomized finite arithmetic computation tree with a common finite indexing of paths, using scalar $`+,-,\times,/`$, arbitrary real constants, and comparisons, of bounded worst-case cost $`s`$. Divisions must be valid on an executed successful path. Paths can have poles at the identity and elsewhere. If [eq:success] holds, then
>
> ```math
> s\ge n^{\Omega((\log n)^{1/3})}.
> ```
>
> For success probability bounded below by a positive absolute constant, the same asymptotic lower bound holds for the maximum, over inputs, of the expected running time.

*Proof uses an imported input. The source border lower bound now proves Theorem rational: imported border lower bound plus Burgisser factor bound.*

**Proposition** · `prop:jets`

> The polynomials $`H_{\omega,j}`$ obey [eq:jetprob] with $`a=4^na_n`$, $`b=4^nb_n`$, and $`\delta=\delta_n`$.

Stated in the paper but not proved there:

**Theorem** (Bürgisser's factor bound) · `thm:factor`

> Over a characteristic-zero field, if a nonzero polynomial $`N`$ has an irreducible factor $`g`$ of degree $`d`$, then
>
> ```math
> \underline{\mathcal L}(g)\le C\,d^{10}(\mathcal L(N)+1)
> ```
>
> for an absolute constant $`C`$, with polynomial changes for counting input variables. No bound on the degree of $`N`$ or the multiplicity of $`g`$ in $`N`$ is needed.

*Not proved in the paper. Cited as established theorem of Burgisser (Theorem 1.3); only the exponent is derived, no proof given.*

<sub>Also in `optics/local_optical_probability.tex`, not listed: 1 definition, 6 lemmas.</sub>

### `orthogonality/rational_orthogonal_rank.tex`

**Theorem** (Main theorem) · `thm:main`

> Assume H. There is no algorithm with the following specification. The input consists of a finite graph $`G`$, faithful representations of $`G`$ in each of
>
> ```math
> \mathbb Q(\sqrt2)^3,\quad \mathbb Q(\sqrt{17})^3,\quad
>           \mathbb Q(\sqrt{34})^3,
> ```
>
> and a faithful representation in $`\mathbb Q^4`$. The graph is promised to be a Levi graph of a simple rank-three matroid. In particular, it is connected and bipartite, has no four-cycle, and has diameter at most four. The algorithm must decide whether $`\mathop{\mathrm{forank}}_{\mathbb Q}(G)=3`$ or $`\mathop{\mathrm{forank}}_{\mathbb Q}(G)=4`$.
>
> An effective transformation of any integer polynomial $`f`$ produces such an input with
>
> ```math
> \mathop{\mathrm{forank}}_{\mathbb Q}(G)=3
>        \quad\Longleftrightarrow\quad
>        \exists x\in\mathbb Q^n\; f(x)=0.                       \qquad(1.1)
> ```
>
> The existence and correctness of this transformation hold without H. Every output graph satisfies
>
> ```math
> \mathop{\mathrm{forank}}_{\mathbb R}(G)=\mathop{\mathrm{forank}}_{\mathbb Q_p}(G)=3
>                     \qquad\text{for every prime }p.     \qquad(1.2)
> ```
>
> The three quadratic certificates certify the upper bounds in (1.2).

*Proof uses an imported input. Assume H (OpenAI H10(Q) undecidability); transfer proved; relies on cited Cartwright universality.*

**Proposition** · `prop:equivalence`

> For every infinite field $`F`$ of characteristic zero,
>
> ```math
> \mathop{\mathrm{forank}}_F(G(M))=3
>            \quad\Longleftrightarrow\quad
>        M\text{ is representable over }F.                \qquad(4.2)
> ```

**Corollary** (Symmetric and positive semidefinite rank)

> For every graph produced in Theorem [thm:main],
>
> ```math
> \mathop{\mathrm{mr}}_{\mathbb Q}(H_f)=\mathop{\mathrm{mr}}_{\mathbb Q}^+(H_f)=\mathop{\mathrm{forank}}_{\mathbb Q}(G_f)\in\{3,4\}.
>                                                         \qquad(7.1)
> ```
>
> Under H, either minimum-rank parameter is undecidable on this family even with a rational positive semidefinite matrix of rank at most four supplied in the input. Over $`\mathbb R`$, the positive semidefinite minimum rank is three. Over each $`\mathbb Q_p`$, the symmetric minimum rank is three.

**Corollary** (Exact rational projector synthesis)

> Under H, it is undecidable whether a graph in the main theorem admits pairwise distinct rational symmetric rank-one projectors $`P_a\in M_3(\mathbb Q)`$ such that
>
> ```math
> P_aP_b=0\quad\Longleftrightarrow\quad ab\in E(G).
>                                                         \qquad(7.2)
> ```
>
> A four-dimensional rational solution and a three-dimensional $`\mathbb Q(\sqrt2)`$ solution can be supplied with every input.

**Corollary** (No computable certificate-height bound)

> Assume H. There is no total computable function $`B(N)`$ that bounds the primitive integral coordinate size of a faithful three-dimensional rational representation whenever such a representation exists for an $`N`$\-vertex graph in the constructed family. This remains true if $`B`$ may depend on the full bit length of the input, including all supplied coordinate certificates.

**Proposition**

> For the graph in (8.1),
>
> ```math
> \mathop{\mathrm{forank}}_{\mathbb R}(G)=3,
>                  \qquad \mathop{\mathrm{forank}}_{\mathbb Q}(G)=4.                 \qquad(8.2)
> ```

Stated in the paper but not proved there:

**Theorem** (Effective matroid universality) · `thm:univ`

> From a finite presentation of a finitely generated $`\mathbb Z`$\-algebra $`A`$, one can construct a finite simple rank-three matroid $`M`$ whose realization space has a normalized coordinate model
>
> ```math
> U\subseteq\mathbb A^N\times\mathop{\mathrm{Spec}} A,
> ```
>
> where $`U`$ is open and projects surjectively to $`\mathop{\mathrm{Spec}} A`$. In particular, for every infinite field $`F`$,
>
> ```math
> M\text{ is representable over }F
>        \quad\Longleftrightarrow\quad
>  (\mathop{\mathrm{Spec}} A)(F)\ne\varnothing.                            \qquad(3.1)
> ```

*Not proved in the paper. Stated as "established theorem" from Cartwright's Proposition 5.2/Theorem 5.3; no proof in paper.*

<sub>Also in `orthogonality/rational_orthogonal_rank.tex`, not listed: 1 definition, 4 lemmas.</sub>

## logarithmic_girth_hardcore_circuits

**Arithmetic hardness with fast numerical evaluation on logarithmic-girth cubic bipartite graphs — A transfer theorem for the multivariate independence polynomial** — [`paper.tex`](logarithmic_girth_hardcore_circuits/paper.tex)

Packet notes: [`README.md`](logarithmic_girth_hardcore_circuits/README.md).

**Theorem** (High-girth hardness and evaluation) · `thm:main`

> There is a deterministic polynomial-time construction, on input $`n\ge2`$ (time polynomial in $`n`$, not its binary length), of a connected simple 3-regular bipartite graph $`G_n`$ and a projection $`\pi_n`$ with the following properties. Write $`N=N_n=|V(G_n)|`$.
>
> **(i)** $`n^2\le N\le n^{O(1)}`$ and $`\mathop{\mathrm{girth}}(G_n)\ge c_0\log N`$ for an absolute $`c_0>0`$ for all sufficiently large $`n`$.
>
> **(ii)** $`\pi_n(Z_{G_n})=\mathrm{HC}_n`$ as a polynomial identity over $`\mathbb Z`$, where $`\mathrm{HC}_n`$ is the directed Hamiltonian-cycle polynomial. The only scalar substitutions needed are $`0,1,-1,-2`$. The family and projection do not depend on the characteristic.
>
> **(iii)** Under the November 24 OpenAI lower bound [oa-lb], there is an absolute $`c_1>0`$ such that for every characteristic $`p`$ and every sufficiently large $`n`$ (threshold depending only on $`p`$), exact and ordinary border circuit size over every field of characteristic $`p`$ are at least
>
> ```math
> \exp\left(c_1\frac{(\log N)^2}{(\log\log N)^2}\right).
> ```
>
> Under the independently claimed Anthropic bound [anth-lb] alone, exact and formal Laurent-series border size are at least $`\exp(\Omega((\log N)^{4/3}))`$.
>
> **(iv)** Under the sparse counting-SAT time bound [anth-eth,oa-eth], evaluation at arbitrary elements of any fixed finite commutative ring $`R`$ takes deterministic time $`2^{O_R(N/\sqrt{\log N})}N^{O_R(1)}`$. With the polynomial-space manuscript bound in [oa-eth], the same time bound is possible in polynomial space. For rational activities with signed numerators and positive denominators of at most $`B`$ bits each, the exact answer can be computed in time
>
> ```math
> (N(B+1))^{O(1)}2^{O\left(N(B+1)/\sqrt{\log(2+N(B+1))}\right)}
> ```
>
> and polynomial space under the same source assumption. In particular, $`B=o(\sqrt{\log N})`$ gives $`2^{o(N)}`$ time. These evaluation algorithms apply to all graphs of bounded maximum degree, not just the constructed family.
>
> **(v)** Without these imported results, there is a deterministic relative approximation scheme running in fully polynomial time for rational activities $`x_v\in[0,1]`$. Moreover, for $`0<\eta<1`$ there is a uniformly constructible division-free rational-coefficient circuit of size $`(N/\eta)^{O(1)}`$ whose polynomial $`P_{G_n,\eta}`$ satisfies, simultaneously for all real $`x\in[0,1]^N`$,
>
> ```math
> |P_{G_n,\eta}(x)-Z_{G_n}(x)|\le \eta Z_{G_n}(x).
> ```
>
> The last assertion also holds for all subcubic graphs.

*Proof uses an imported input. Hardness parts assume imported OpenAI permanent/Hamiltonian lower bound and Anthropic counting-SAT; approximation scheme part unconditional.*

**Corollary** (Universal graph family) · `cor:vnp`

> Over every field, the family $`(Z_{G_n})`$ is VNP-complete under polynomial projections, using the classical VNP-completeness of directed Hamiltonian cycle. This conclusion does not require either recent lower-bound theorem. Consequently the recent lower bounds give explicit VNP witnesses of the form of a multiaffine hard-core polynomial on connected cubic bipartite logarithmic-girth graphs.

**Corollary** (Determinants and algebraic branching programs)

> For these $`Z_{G_n}`$, under the same OpenAI source assumption, ordinary border determinantal complexity and ordinary border affine-linear algebraic branching-program size are each at least $`\exp(\Omega((\log N)^2/(\log\log N)^2))`$ in every characteristic.

<sub>Also in `paper.tex`, not listed: 7 lemmas, 1 remark.</sub>

## marked_joint_pd_proof

**A marked joint Poisson–Dirichlet law for consecutive integers** — [`paper.tex`](marked_joint_pd_proof/paper.tex)

Packet notes: [`README.md`](marked_joint_pd_proof/README.md).

**Theorem** (Marked joint Poisson–Dirichlet law) · `thm:main`

> For fixed integers $`r,s\ge2`$, sample $`n`$ uniformly from $`1,\ldots,\lfloor X\rfloor`$. Then, as $`X\to\infty`$,
>
> ```math
> \bigl(\mathbf L(n),\mathbf L(n+1),\Omega(n)\bmod r,
>                    \Omega(n+1)\bmod s\bigr)
>  \ \Longrightarrow\ \mathop{\mathrm{PD}}(1)\otimes\mathop{\mathrm{PD}}(1)\otimes\mathop{\mathrm{Unif}}_r\otimes\mathop{\mathrm{Unif}}_s.
> ```
>
> The two sequence coordinates have the $`\ell^1`$ topology; the two residues have the discrete topology. Thus all four limiting coordinates are independent. The conclusion assumes the analytic results identified in Section [sec:inputs].

*Proof uses an imported input. Assumes analytic results of Section inputs (Inputs A and B, OpenAI families); rest proved.*

**Corollary** (Congruence-refined Dickman law) · `cor:dickman`

> Let $`0<a,b<1`$, $`i\in\mathbb Z/r\mathbb Z`$, and $`j\in\mathbb Z/s\mathbb Z`$. The ordinary natural density of the integers $`n\ge2`$ satisfying
>
> ```math
> P^+(n)\le n^a,\quad P^+(n+1)\le n^b,\quad
>  \Omega(n)\equiv i\pmod r,\quad \Omega(n+1)\equiv j\pmod s
> ```
>
> is exactly
>
> ```math
> \boxed{\displaystyle \frac{\rho(1/a)\rho(1/b)}{rs}},
> ```
>
> where $`\rho`$ is the Dickman–de Bruijn function. In the case $`r=s=2`$, the four Liouville sign pairs have equal asymptotic frequency within every such simultaneous smoothness class. The same density formula holds with $`n^a,n^b`$ replaced by $`X^a,X^b`$ at cutoff $`X`$.

**Theorem** (Uniform finite-bin decoupling) · `thm:tv`

> Fix $`h\ge1`$, $`r,s\ge2`$, $`\delta>0`$, and $`k,l\ge0`$. With $`n`$ uniform on $`1,\ldots,N`$, let $`R_N=(\Omega(n)\bmod r,\Omega(n+h)\bmod s)`$. Then
>
> ```math
> \sup_{E,F}\big\|\mathcal L(C_N,R_N)-
>      \mathcal L(C_N)\otimes\mathop{\mathrm{Unif}}_r\otimes\mathop{\mathrm{Unif}}_s\big\|_{\mathrm{TV}}
>  \longrightarrow 0.
> ```
>
> Here the supremum is over the prime sets above, and total variation is half the sum of the absolute differences of the finite probabilities. In particular, for any such observation, the average conditional total-variation error of the two residues tends to zero. The theorem does not assert a relative error on observations of vanishing probability.

**Theorem** (Uniform marked correlation) · `thm:array`

> Fix $`h\ge1`$, $`\delta>0`$, and roots of unity $`z_1,z_2`$ with at least one different from 1. Uniformly over all the prime weights in [eq:array],
>
> ```math
> \frac1N\sum_{n\le N} f_{1,N}(n)f_{2,N}(n+h)=o(1).
> ```
>
> No decay rate is asserted. The prime weights and prime sets may be selected afresh at each scale subject to [eq:array].

*Proof uses an imported input. Proved using the imported Input A (graph constants/estimates) of the OpenAI sources, accepted as correct.*

**Corollary** (Comparison and symmetry inside residue classes)

> For every pair $`i,j`$ as in Corollary [cor:dickman], the density of $`n`$ with $`P^+(n)<P^+(n+1)`$ and the indicated residues is $`1/(2rs)`$; the reverse comparison has the same density. More generally any continuity set in the two ranked partitions has conditional limiting probability equal to its independent $`\mathop{\mathrm{PD}}(1)`$ product probability, in every residue pair.

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

## mathematical_research_notes

**Infinitely many integral points on smooth quartics and orbit intersections with Veronese varieties** — [`sources/diophantine/integral_orbits.tex`](mathematical_research_notes/sources/diophantine/integral_orbits.tex)

**A degree-three threshold for connected correlations of stationary Gaussian squares** — [`sources/gaussian/stationary-cumulants.tex`](mathematical_research_notes/sources/gaussian/stationary-cumulants.tex)

**Which splitting laws are independent of Lucas ranks?** — [`sources/lucas/lucas.tex`](mathematical_research_notes/sources/lucas/lucas.tex)

**The exponent of many-color Ramsey multiplicity** — [`sources/ramsey/multiplicity.tex`](mathematical_research_notes/sources/ramsey/multiplicity.tex)

Packet notes: [`README.md`](mathematical_research_notes/README.md).

### `sources/diophantine/integral_orbits.tex`

**Theorem** · `thm:quartic`

> There exist a fixed dimension $`d`$ and a fixed polynomial with integer coefficients $`G(T,X_1,\ldots,X_d)`$ such that, for every $`t\in\mathbb N`$, the affine hypersurface $`X_t`$ defined by $`G(t,X)=1`$ has the following properties.
>
> **1\.** Its equation has degree four in $`X`$. The displayed integral model is smooth over $`\mathbb Z`$, and it contains a specified integral point independent of $`t`$.
>
> **2\.** The generic fiber is geometrically integral and rational over $`\mathbb Q(i)`$. It satisfies weak approximation over $`\mathbb Q`$ and has Zariski-dense rational points.
>
> **3\.** The set of parameters $`t`$ for which $`X_t(\mathbb Z)`$ is infinite is $`\Pi^0_2`$\-complete. The parameters with finite $`X_t(\mathbb Z)`$ form a $`\Sigma^0_2`$\-complete set.

*Proof uses an imported input. Deduced from single-fold Diophantine representation theorem (OpenAI family 242, "the deep input").*

**Theorem** · `thm:orbit`

> There exist fixed integers $`m,D`$, a fixed smooth projective geometrically integral variety $`B/\mathbb Q`$, a divisor $`E\cong\mathbb P^D_\mathbb Q`$ in $`B`$, and a point $`p\in E(\mathbb Q)`$ with the following property. Let $`V\subset E`$ be the full fourth Veronese image of $`\mathbb P^m`$. There is a one-parameter polynomial family of integral unimodular shears $`L_t`$ of $`E`$ such that $`p\in L_tV`$ for every $`t\in\mathbb N`$ and
>
> ```math
> \big\{t:\big|(\mathop{\mathrm{Aut}}(B_{\mathbb C})p)\cap L_tV\big|
>   =\infty\big\}
>   \quad\text{is }\Pi^0_2\text{-complete}.
> ```
>
> The action here agrees with that of $`\mathop{\mathrm{Aut}}_{\mathbb Q}(B)`$. The same conclusion holds within $`E`$ for the fixed free abelian group of integral translations of its affine chart.

**Corollary** · `cor:open`

> For a fixed $`m`$ there is a one-parameter family $`U_t`$ of principal open subschemes of $`\mathbb A^m_\mathbb Z`$ such that the omitted hypersurface has degree four and has no real points. Every $`U_t`$ is smooth over $`\mathbb Z`$, and under the given open immersion $`U_t(\mathbb Q)=\mathbb Q^m`$ and $`U_t(\mathbb R)=\mathbb R^m`$. Nevertheless $`\{t:|U_t(\mathbb Z)|=\infty\}`$ is $`\Pi^0_2`$\-complete.

<sub>Also in `sources/diophantine/integral_orbits.tex`, not listed: 3 lemmas.</sub>

### `sources/gaussian/stationary-cumulants.tex`

**Theorem** · `thm`

> For every $`m\ge3`$ there is a polynomial-time construction of $`N=N_m`$ sites with $`m\le N=O(m^2)`$, $`0=t_1<\cdots<t_N=D<4N^2`$, and a stationary Gaussian covariance $`r_x(d)`$ depending affinely on $`m(m-1)`$ parameters $`0\le x_{ij}\le1`$. For an explicitly computable integer $`L\le ND`$ set $`a_m=16^{-N}4^{-L}`$. The following statements hold.
>
> **1\.** $`r_x(0)=1`$, $`r_x(d)=0`$ for $`|d|>D`$, and $`0\le r_x(d)\le 4^{-|d|}/16`$ for $`d\ne0`$. The spectral density, normalized to average one, satisfies $`|f_x(z)-1|\le1/8`$ throughout $`|\mathop{\mathrm{Im}}z|\le\log 2`$.
>
> **2\.** The marked covariance graph is bipartite of maximum degree three. On $`1/2\le x_{ij}\le1`$, each nonzero marked covariance at distance $`d`$ lies in $`[4^{-d}/128,4^{-d}/16]`$. For every $`x`$ in the full cube,
>
> ```math
> K_N(x)=a_m\mathop{\mathrm{HC}}_m(x).
> ```
>
> In particular, every exact real arithmetic circuit for the cumulant even on the open subcube $`(1/2,1)^{m(m-1)}`$, and every formal coefficientwise border circuit for this polynomial, needs
>
> ```math
> \exp\!\bigl(\Omega((\log N)^{4/3})\bigr)
> ```
>
> gates for sufficiently large $`m`$, by the source theorem of Anthropic [anthropic]. Using OpenAI's stronger manuscript theorem [openai], the bound becomes $`\exp\!\bigl(\Omega((\log N)^2/(\log\log N)^2)\bigr)`$.
>
> **3\.** For every centered real Gaussian vector with $`N\ge3`$ and marked covariance graph of maximum degree at most two, $`K_N`$ vanishes unless this graph is a single cycle of length $`N`$. On such a cycle it equals the product of its edge covariances.

*Proof uses an imported input. Cycle formula proved; circuit lower bound clauses rely on imported Anthropic and OpenAI source theorems.*

**Corollary**

> On the subcube $`1/2\le x_{ij}\le1`$, evaluating the joint cumulant to additive error $`a_m 16^{-m}/4`$ is #P-hard under polynomial-time oracle reductions. For each fixed rational $`B>1`$, producing a number $`y`$ satisfying $`K_N/B\le y\le B K_N`$ is NP-hard, even with positive cumulants and with the same marked covariance graph at each fixed $`m`$.

**Theorem** · `sampling`

> Let $`A`$ be a positive $`m\times m`$ matrix. Define its maximum cross ratio
>
> ```math
> R=\max_{i,k,j,\ell}\frac{A_{ij}A_{k\ell}}{A_{i\ell}A_{kj}}\ge1
> ```
>
> and put $`\mu_A(\sigma)=\prod_i A_{i,\sigma(i)}/\mathop{\mathrm{per}}A`$. If $`C(\sigma)`$ counts cycles, its distribution under $`\mu_A`$ is stochastically bracketed by
>
> ```math
> B_{1/R}\ \le_{\rm st}\ C\ \le_{\rm st}\ B_R,\qquad
>  B_\theta=\sum_{q=1}^m B_{q,\theta},\quad
>  B_{q,\theta}\ \text{independent Bernoulli}\!\left(\frac{\theta}{q-1+\theta}\right).
> ```
>
> In particular
>
> ```math
> \frac{\mathop{\mathrm{HC}}_m(A)}{\mathop{\mathrm{per}} A}\ge
>            \prod_{j=1}^{m-1}\frac{j}{j+R}.
> ```
>
> On positive rational matrices of bounded $`R`$ there is a fully polynomial randomized relative approximation scheme for $`\mathop{\mathrm{HC}}_m(A)`$ and, for every fixed positive rational $`\alpha`$, for the $`\alpha`$\-permanent $`\mathop{\mathrm{per}}_\alpha A=\sum_{\sigma}\alpha^{C(\sigma)}\prod_i A_{i,\sigma(i)}`$.

<sub>Also in `sources/gaussian/stationary-cumulants.tex`, not listed: 1 lemma.</sub>

### `sources/lucas/lucas.tex`

**Theorem** (Independence criterion) · `thm:main`

> For finite Boolean combinations $`B`$ of tests $`n\mid I_j(p)`$, the joint density $`\mathop{\mathrm{dens}}(B,\mathop{\mathrm{Frob}}_p\in C)`$ exists. The following are equivalent.
>
> **(i)** Every such $`B`$ and every such $`C`$ satisfy $`\mathop{\mathrm{dens}}(B,\mathop{\mathrm{Frob}}_p\in C)=\mathop{\mathrm{dens}}(B)|C|/|G|`$.
>
> **(ii)** The only totally real abelian extension of $`\mathbb Q`$ contained in $`M`$ is $`\mathbb Q`$.
>
> **(iii)** The image of a complex conjugation generates $`G^{\mathrm{ab}}=G/[G,G]`$.
>
> Assume in addition that every totally real field has its nontrivial Dedekind zeta zeros on $`\Re s=1/2`$. Then the same equivalence holds when $`B`$ ranges over *every* event $`\mathbf I(p)\in S`$, $`S\subseteq\mathbb N^r`$, and every joint density in this assertion exists. It suffices to assume the zeta assertion for the fields $`E_{j,\ell}`$ of Lemma [lem:field], for prime $`\ell`$.

**Theorem** · `thm:exact`

> For any index event $`B`$ covered by Theorem [thm:main], under the corresponding hypotheses,
>
> ```math
> \lim_{x\to\infty}\frac1{\pi(x)}
>  \sum_{\substack{p\leq x\\p\in B}}
>        \big(f(\mathop{\mathrm{Frob}}_p)-f_H(\mathop{\mathrm{Frob}}_p)\big)=0.
> ```
>
> The quotient $`G/H`$ is the smallest Galois quotient through which all these conditional averages factor. There exists an integer $`N`$ such that, conditioned on $`N\mid I_j`$ for every $`j`$, Frobenius in $`M`$ is distributed as the conjugacy class of a uniform element of $`H`$. This last statement is unconditional.

**Corollary** · `cor:example`

> Let $`U_{n+2}=U_{n+1}-2U_n`$ with $`U_0=0,U_1=1`$. Under the restricted zeta input, its primes of maximal rank $`\rho(p)=p-\left(\frac{-7}{p}\right)`$ have density
>
> ```math
> \frac{40}{41}A,\qquad A=\prod_{\ell\ \mathrm{prime}}
>  \left(1-\frac1{\ell(\ell-1)}\right).
> ```
>
> Within any of the three splitting types of $`X^3-2\bmod p`$, the relative density is again $`40A/41`$. Within each of the split and inert primes of $`\mathbb Q(\sqrt{-7})`$ the same relative density holds.

<sub>Also in `sources/lucas/lucas.tex`, not listed: 2 lemmas.</sub>

### `sources/ramsey/multiplicity.tex`

**Theorem** · `thm:main`

> For every $`F`$ as above, in the extended real sense,
>
> ```math
> \lim_{q\to\infty}\frac{-\log c_q(F)}{\log q}
>  =\lim_{q\to\infty}\frac{-\log c_q^{\mathrm{sym}}(F)}{\log q}=s(F)-1.
> ```
>
> If $`s(F)<\infty`$, then $`q^{1-s(F)}\le c_q(F)\le c_q^{\mathrm{sym}}(F)=q^{1-s(F)+o(1)}`$.

**Theorem** · `thm:profile`

> Fix $`W,J`$ and suppose $`t(J_i,W)>0`$ for each nonempty class in the pattern under consideration. Writing $`m=|E(J)|`$, construction (5) satisfies
>
> ```math
> t_\chi(J,V)=(1+o(1))M^{-m}\prod_{i\in\chi(E(J))} t(J_i,W)^k.   \qquad(6)
> ```
>
> The error tends to zero uniformly over prescriptions for $`J`$ for which all factors are positive, including color names that vary with $`q`$.

**Corollary** · `cor:triforce`

> For every fixed $`r\ge3`$,
>
> ```math
> c_q(F_r)=q^{-r+o(1)},\qquad q^r c_q(F_r)\longrightarrow\infty.
> ```
>
> For $`r=3`$ one also has $`c_q(F_3)\le q^{-3}\exp(O(\sqrt{\log q}))`$.

## minimax_bosonic_networks_2026-12-01

**Exact Minimax Entropy and Correlation in Passive Bosonic Networks — Thermal saddle points, majorization design, and a quantitative advantage of phase control** — [`minimax_bosonic_networks.tex`](minimax_bosonic_networks_2026-12-01/minimax_bosonic_networks.tex)

Packet notes: [`README.txt`](minimax_bosonic_networks_2026-12-01/README.txt).

**Theorem** (Exact correlation game) · `thm:main`

> Assume the finite-energy two-input entropy photon-number inequality stated in Section [sec:input]. Then, for every $`U`$,
>
> ```math
> \min_{\rho\in\mathcal A_{\mathbf n}}\mathcal T(U,\rho)
>  =C_U(\mathbf n)
>  :=k\left[\sum_i g((B\mathbf n)_i)-\sum_jg(n_j)\right].
> ```
>
> The product thermal state $`\sigma_{\mathbf n}=\bigotimes_j\tau_{n_j}^{\otimes k}`$ attains this minimum simultaneously for all $`U`$. Moreover,
>
> ```math
> \begin{aligned}
> \max_{U\in U(m)}\min_{\rho\in\mathcal A_{\mathbf n}}\mathcal T(U,\rho)
>  &=\min_{\rho\in\mathcal A_{\mathbf n}}\max_{U\in U(m)}\mathcal T(U,\rho)\\
>  &=V(\mathbf n):=k\left[m g(\bar n)-\sum_jg(n_j)\right].
> \end{aligned}
> ```
>
> Every normalized complex Hadamard matrix $`H`$ forms a saddle point with $`\sigma_{\mathbf n}`$. One example, valid in every dimension, is the Fourier matrix
>
> ```math
> H_{ij}=m^{-1/2}e^{2\pi \mathrm i(i-1)(j-1)/m}.
> ```
>
> The saddle inequalities are
>
> ```math
> \mathcal T(U,\sigma_{\mathbf n})\le
>  \mathcal T(H,\sigma_{\mathbf n})=V(\mathbf n)\le
>  \mathcal T(H,\rho)
> ```
>
> for all $`U`$ and all admissible $`\rho`$.

**Theorem** (Jointly attained marginal minima) · `thm:envelope`

> For every fixed $`U`$ and every $`\rho\in\mathcal A_{\mathbf n}`$,
>
> ```math
> S(\omega_i(U,\rho))\ge k g((B\mathbf n)_i),\qquad 1\le i\le m.
> ```
>
> The input $`\sigma_{\mathbf n}`$ attains all these inequalities simultaneously. Consequently it minimizes every coordinatewise nondecreasing function of the entire output entropy vector.

**Proposition** (Exact network characterization) · `prop:rigidity`

> For a fixed $`\mathbf n`$, $`U`$ is optimal in [eq:value] if and only if
>
> ```math
> B\mathbf n=\bar n\mathbf 1.
> ```
>
> A single $`U`$ is optimal for every nonnegative entropy-photon profile if and only if $`B=J/m`$.

**Proposition** (When a positive guarantee is possible) · `prop:positive`

> Join input indices $`j,\ell`$ whenever some output row has $`B_{ij}B_{i\ell}>0`$. Then $`C_U(\mathbf n)=0`$ exactly when $`\mathbf n`$ is constant on every connected component of this graph. In particular, a connected graph forces positive output total correlation for every nonconstant entropy profile.

**Theorem** (All increasing entropy objectives) · `thm:monotone`

> Let $`\Phi:[0,\infty)^m\to\mathbb R`$ be continuous and coordinatewise nondecreasing, and define $`F_\Phi(U,\rho)=\Phi(S(\omega_1),\ldots,S(\omega_m))`$. Then
>
> ```math
> \begin{aligned}
> \max_U\min_{\rho\in\mathcal A_{\mathbf n}}F_\Phi(U,\rho)
>  &=\min_{\rho\in\mathcal A_{\mathbf n}}\max_U F_\Phi(U,\rho)\\
>  &=\max_{\mathbf y\prec\mathbf n}\Phi(k g(y_1),\ldots,k g(y_m)).
> \end{aligned}
> ```
>
> The thermal product $`\sigma_{\mathbf n}`$ is an optimal adversarial input. A maximizing vector on the right can be implemented by a real orthogonal network, which forms a saddle point with that input.

**Corollary** (Weighted receivers) · `cor:weighted`

> For weights $`w_i\ge0`$, exact minimax weighted output entropy is
>
> ```math
> k\max_{\mathbf y\prec\mathbf n}\sum_i w_i g(y_i).
> ```
>
> If all weights are positive, the maximizing vector is unique by strict concavity; an implementing network and an attaining input need not be unique. Maximizing this concave function over the majorization polytope is a finite convex optimization problem.

*Proof uses an imported input. Follows from thm:main, which assumes finite-energy entropy photon-number inequality (imported).*

**Theorem** (Correlation forced by mixing) · `thm:forcing`

> For $`0\le n_j\le M`$, $`M>0`$, every admissible input obeys
>
> ```math
> \begin{aligned}
> \mathcal T(U,\rho)\ge C_U(\mathbf n)
>  &\ge \frac{k}{2M(M+1)}
>        \bigl(\left\lVert \mathbf n\right\rVert_2^2-\left\lVert B\mathbf n\right\rVert_2^2\bigr)\\
>  &\ge \frac{k(1-\sigma^2)}{2M(M+1)}
>              \left\lVert \mathbf n-\bar n\mathbf 1\right\rVert_2^2,
> \end{aligned}
> ```
>
> where $`\sigma=\|B-J/m\|_{2\to2}\le1`$. Equivalently, with $`W=B^{\mathsf T}B`$,
>
> ```math
> C_U(\mathbf n)\ge\frac{k}{4M(M+1)}
>               \sum_{j,\ell}W_{j\ell}(n_j-n_\ell)^2.
> ```

**Theorem** (Loss of guaranteed optimality) · `thm:deficit`

> Define the deficit of the *guarantee*
>
> ```math
> D_U(\mathbf n)=V(\mathbf n)-C_U(\mathbf n)
>  =k\left[m g(\bar n)-\sum_i g((B\mathbf n)_i)\right].
> ```
>
> If $`0\le n_j\le M`$, $`M>0`$, then
>
> ```math
> D_U(\mathbf n)\ge
>  \frac{k}{2M(M+1)}\left\lVert B\mathbf n-\bar n\mathbf 1\right\rVert_2^2.
> ```
>
> If $`n_j\ge a>0`$, then also
>
> ```math
> D_U(\mathbf n)\le
>  \frac{k}{2a(a+1)}\left\lVert B\mathbf n-\bar n\mathbf 1\right\rVert_2^2.
> ```
>
> For a fixed $`n_0>0`$ and $`v\perp\mathbf 1`$, as $`\epsilon\to0`$,
>
> ```math
> \begin{aligned}
> D_U(n_0\mathbf 1+\epsilon v)
>  &=\frac{k\epsilon^2}{2n_0(n_0+1)}\left\lVert Bv\right\rVert_2^2+O(\epsilon^3),\\
>  C_U(n_0\mathbf 1+\epsilon v)
>  &=\frac{k\epsilon^2}{2n_0(n_0+1)}
>         \bigl(\left\lVert v\right\rVert_2^2-\left\lVert Bv\right\rVert_2^2\bigr)+O(\epsilon^3).
> \end{aligned}
> ```

**Theorem** (Calibration with $`m`$ thermal probes) · `thm:calibration`

> Fix $`a>0,t>0`$. In experiment $`j`$, use product thermal inputs with profile $`\mathbf n^{(j)}=a\mathbf 1+t e_j`$. Let $`D_j=V(\mathbf n^{(j)})-\mathcal T(U,\sigma_{\mathbf n^{(j)}})`$. Then
>
> ```math
> \frac{k t^2}{2(a+t)(a+t+1)}
>  \left\lVert B-J/m\right\rVert_{\mathrm F}^2
>  \le\sum_{j=1}^m D_j
>  \le\frac{k t^2}{2a(a+1)}
>  \left\lVert B-J/m\right\rVert_{\mathrm F}^2.
> ```
>
> The sum is zero exactly when the device is universally optimal.

**Theorem** (Universal real design and Hadamard matrices) · `thm:hadamard`

> A real orthogonal $`O\in O(m)`$ is optimal for every entropy profile if and only if $`\sqrt m\,O`$ is a real Hadamard matrix: a sign matrix $`A\in\{-1,1\}^{m\times m}`$ satisfying $`AA^{\mathsf T}=mI`$. Such a matrix can exist only when $`m=1,2`$, or $`4\mid m`$. Complex Fourier mixers are universally optimal for every $`m`$.

**Corollary** (Explicit phase-control advantage) · `cor:phase`

> For odd $`m\ge3`$, every real mixer has, on the thermal probes of Theorem [thm:calibration],
>
> ```math
> \sum_{j=1}^m D_j\ge
>  \frac{k t^2}{8m^2(a+t)(a+t+1)}.
> ```
>
> At least one probe has deficit at least the right side divided by $`m`$. A complex Fourier mixer has zero deficit on every probe.

**Theorem** (Prescribed energy does not alter the game) · `thm:energy`

> Additionally prescribe finite total mean photon numbers $`E_j`$ for the input ports. The admissible set is nonempty exactly when
>
> ```math
> E_j\ge k n_j\quad\text{for all }j.
> ```
>
> Under this condition, the marginal envelope, the correlation saddle value, and the increasing-objective formula [eq:general-design] are unchanged, provided coherent displacements are allowed.

**Corollary** (No entanglement guarantee from these data alone)

> The correlation minima above can always be attained by outputs separable across all output ports, including with the exact energies of Theorem [thm:energy]. Thus a positive value $`V(\mathbf n)`$ does not imply a positive universally guaranteed entanglement measure.

<sub>Also in `minimax_bosonic_networks.tex`, not listed: 1 definition, 5 lemmas.</sub>
