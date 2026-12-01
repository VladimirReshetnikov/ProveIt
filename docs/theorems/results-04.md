# Incoming results, part 4 of 7

Theorem, proposition and corollary statements from the packets `minimax_bosonic_networks_2026-12-01` to `prime_splitting_gumbel_research`. [`README.md`](README.md) explains how they were extracted and what the proof notes mean.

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

> Join input indices $`j,\ell`$ whenever some output row has $`B_{ij}B_{i\ell}\gt 0`$. Then $`C_U(\mathbf n)=0`$ exactly when $`\mathbf n`$ is constant on every connected component of this graph. In particular, a connected graph forces positive output total correlation for every nonconstant entropy profile.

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

> For $`0\le n_j\le M`$, $`M\gt 0`$, every admissible input obeys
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
> If $`0\le n_j\le M`$, $`M\gt 0`$, then
>
> ```math
> D_U(\mathbf n)\ge
>  \frac{k}{2M(M+1)}\left\lVert B\mathbf n-\bar n\mathbf 1\right\rVert_2^2.
> ```
>
> If $`n_j\ge a\gt 0`$, then also
>
> ```math
> D_U(\mathbf n)\le
>  \frac{k}{2a(a+1)}\left\lVert B\mathbf n-\bar n\mathbf 1\right\rVert_2^2.
> ```
>
> For a fixed $`n_0\gt 0`$ and $`v\perp\mathbf 1`$, as $`\epsilon\to0`$,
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

> Fix $`a\gt 0,t\gt 0`$. In experiment $`j`$, use product thermal inputs with profile $`\mathbf n^{(j)}=a\mathbf 1+t e_j`$. Let $`D_j=V(\mathbf n^{(j)})-\mathcal T(U,\sigma_{\mathbf n^{(j)}})`$. Then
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

> A real orthogonal $`O\in O(m)`$ is optimal for every entropy profile if and only if $`\sqrt m\,O`$ is a real Hadamard matrix: a sign matrix $`A\in\lbrace -1,1\rbrace ^{m\times m}`$ satisfying $`AA^{\mathsf T}=mI`$. Such a matrix can exist only when $`m=1,2`$, or $`4\mid m`$. Complex Fourier mixers are universally optimal for every $`m`$.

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

## multiquadratic_rank_patterns

**A sharp classification of minimal elliptic-curve rank patterns in real multiquadratic extensions — Boolean cubic rigidity, simultaneous realization, and full BSD in every subfield** — [`rank_patterns.tex`](multiquadratic_rank_patterns/rank_patterns.tex)

Packet notes: [`README.md`](multiquadratic_rank_patterns/README.md).

**Theorem** (Classification and universality) · `thm:main`

> Assume the two repository inputs in Section [sec:inputs]. For every $`r\ge1`$ and every $`c\in\lbrace 0,1\rbrace`$ there exists an elliptic curve $`E_{r,c}/\mathbb Q`$ of analytic and algebraic rank $`c`$ such that the following are equivalent for a Boolean function $`q:V\to\mathbb F_2`$ with $`q(0)=c`$:
>
> **1\.** There exist a curve $`E/\mathbb Q`$ and a totally real multiquadratic extension $`K/\mathbb Q`$ as above for which
>
> ```math
> a(E^{(d_x)})=R(E^{(d_x)})=q(x)\quad\text{for all }x\in V.
> ```
>
> **2\.** There are a Boolean polynomial $`Q`$ of degree at most two and homogeneous linear forms $`A,B,C`$ on $`V`$ with $`q=Q+ABC`$.
>
> **3\.** The fixed curve $`E_{r,c}`$ realizes the pattern in (1) for infinitely many collectively linearly disjoint such extensions. Full BSD, including finiteness of $`\mathop{\mathrm{Sha}}`$, holds for this curve over every intermediate field of each extension.
>
> More precisely, for a subspace $`U\le V`$ let $`F_U=\mathbb Q(\sqrt{d_x}:x\in U)`$. In the realizations of (3),
>
> ```math
> \mathop{\mathrm{rank}} E_{r,c}(F_U)=\mathop{\mathrm{ord}}_{s=1}L(E_{r,c}/F_U,s)=\sum_{x\in U}q(x),
> ```
>
> where the sum is in $`\mathbb Z`$. Collectively linearly disjoint means the compositum of any $`m`$ distinct constructed fields has degree $`2^{rm}`$.

*Proof uses an imported input. Assumes accepted inputs G (Goldfeld density) and B (full BSD in low corank); rest proved.*

**Proposition** (Root-number cubic rigidity) · `prop:rigid`

> For any elliptic curve over $`\mathbb Q`$ and any totally real multiquadratic extension as above, write $`w(E^{(d_x)})=(-1)^{q_w(x)}`$. Then $`q_w=Q+ABC`$, where $`Q`$ has degree at most two and $`A,B,C`$ are homogeneous linear forms.

**Corollary** (Universal eighth-degree rank gap) · `cor:gap`

> Let $`r\ge3`$, let $`E/\mathbb Q`$ and $`K/\mathbb Q`$ be as in Theorem [thm:main], and suppose every constituent has analytic and algebraic rank equal in $`\lbrace 0,1\rbrace`$. Put $`D=[K:\mathbb Q]=2^r`$. Then either $`\mathop{\mathrm{rank}} E(K)\in\lbrace 0,D\rbrace`$ or
>
> ```math
> D/8\le\mathop{\mathrm{rank}} E(K)\le 7D/8.
> ```
>
> The inequalities are sharp in every such degree, even with full BSD over all subfields, and the lower and upper extremes each occur for a fixed curve independent of $`r`$.

**Corollary** (An impossible cubic pattern) · `cor:impossible`

> For $`r\ge6`$, $`q=x_1x_2x_3+x_4x_5x_6`$ is not an elliptic-curve root-number pattern on the characters of a real multiquadratic extension.

**Corollary** (Finite local spectrum for a fixed curve)

> Fix $`E/\mathbb Q`$ and let $`S`$ be its odd bad primes. Put $`M_E=3+2|S|`$. In any degree-$`2^r`$ extension in the minimal-constituent regime, the normalized rank $`2^{-r}\mathop{\mathrm{rank}} E(K)`$ belongs to a finite set depending only on $`E`$, and the rank is divisible by $`2^{\max(0,r-M_E)}`$.

<sub>Also in `rank_patterns.tex`, not listed: 5 lemmas.</sub>

## near_identity_permanent

**Permanent Hardness Arbitrarily Close to the Identity — A precision separation on positive definite, symmetric, constant-diagonal stochastic matrices** — [`paper.tex`](near_identity_permanent/paper.tex)

Packet notes: [`README.md`](near_identity_permanent/README.md).

**Theorem** (Near-identity hardness) · `thm:main`

> For every $`N\ge6`$, set $`n=\lfloor(N-4)/2\rfloor`$. There is an explicitly given affine map $`B_{N,r}(X,t)`$ of $`n^2+1`$ real variables, mapping $`[-1,1]^{n^2+1}`$ into $`\mathcal S_{N,r}`$, with the following properties.
>
> **1\.** Every $`B\in\mathcal S_{N,r}`$ has $`\mathop{\mathrm{spec}}(B)\subset[1-2r,1]`$, $`\|B-I\|_2\le2r`$, $`\kappa_2(B)\le(1-2r)^{-1}`$, and
>
> ```math
> 0\le \mathop{\mathrm{per}}(B)-(1-r)^N\le18r^2(1-r)^N.
> ```
>
> **2\.** Assuming [oa, Theorem 1.1], there are absolute $`c\gt 0,N_0`$ such that for all $`N\ge N_0`$ and all $`r\in(0,1/8]`$, every exact real arithmetic circuit for the permanent on $`\mathcal S_{N,r}`$ has size at least
>
> ```math
> \exp\!\left(c\frac{(\log N)^2}{(\log\log N)^2}\right).
> ```
>
> In fact the degree-$`D`$ component of $`F_{N,r}(X,t)=\mathop{\mathrm{per}}(B_{N,r}(X,t))`$, with $`D=2n+4`$, has this lower bound on complex degree-component border size. Here $`r`$ may depend arbitrarily on $`N`$, and the bound is independent of $`r`$.
>
> **3\.** For $`r=2^{-h}`$ with integer $`h\ge3`$, computing the permanent of rational matrices in $`\mathcal S_{N,r}`$ is #P-hard under polynomial-time Turing reductions whenever $`h=h(N)`$ is polynomially bounded and polynomial-time computable. The same is true of producing rational outputs with additive error at most $`2^{-L}`$, where
>
> ```math
> L=D\bigl(h+1+3\lceil\log_2N\rceil\bigr)+6n+10.
> ```
>
> The reduction makes at most $`5(2n+1)`$ oracle queries of matrix order $`N=2n+4`$ (or $`2n+5`$). Each queried entry has bit length $`O(h+\log N)`$.

*Proof uses an imported input. Items 1 and 3 proved; item 2 explicitly assumes OpenAI Theorem 1.1 permanent circuit lower bound.*

**Corollary** (Determinantal representations) · `cor:det`

> Under [eq:input], no polynomial-order affine-linear determinant represents $`F`$ exactly or approaches $`F`$ coefficientwise. In either case the required order is at least of the form [eq:lb], with a possibly smaller constant $`c`$.

**Corollary** (Exact adaptive arithmetic) · `cor:adaptive`

> Assume [eq:input]. The same type of lower bound holds on the parameter cube for worst-case operation count of exact real arithmetic decision programs with $`+,-,\times,/`$ and three-way comparisons, even with arbitrary real constants. This also holds for randomized programs with a uniform worst-case operation budget and positive probability of exact success on a set of inputs of positive measure, provided the seed is independent of the input and the events are measurable.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

## noncomputable_thermal_equilibrium

**Noncomputable thermal equilibrium in a fixed gapped polynomial system — A spectral realization theorem from single-fold Diophantine representations** — [`paper.tex`](noncomputable_thermal_equilibrium/paper.tex)

Packet notes: [`README.md`](noncomputable_thermal_equilibrium/README.md).

**Theorem** (Fixed-system thermal noncomputability) · `thm:main`

> Assume the single-fold representation theorem stated in Section [sec:input]. There exist a finite integer $`R`$ and one fixed $`h\in\mathbb Z[X_1,\ldots,X_R]`$, of degree at most five, such that $`H=h(N_1,\ldots,N_R)`$ has all of the following properties.
>
> **(i)** $`H`$ is nonnegative and self-adjoint. Its unique ground state is the vacuum $`\lvert\mathbf0\rangle`$, its ground energy is zero, and its spectral gap is exactly one.
>
> **(ii)** $`H`$ is a finite sum of positive, strongly commuting terms, each acting on at most four modes. Every term vanishes on the vacuum, so the system is frustration free. Every occupation-basis vector is an eigenvector.
>
> **(iii)** $`H`$ has compact resolvent. Writing $`M=\lfloor E\rfloor`$, its eigenvalue count, with multiplicity, satisfies
>
> ```math
> \mathcal N_H(E)\le
>  1+M+\mathbf1_{M\ge1}\binom{M-1+R}{R}\qquad(E\ge0).
> ```
>
> **(iv)** For every $`\beta\gt 0`$, the Gibbs operator is trace class. With $`q=e^{-\beta}`$,
>
> ```math
> 1\le Z_H(\beta):=\mathop{\mathrm{Tr}} e^{-\beta H}
>  \le \frac1{1-q}+\frac{q}{(1-q)^R}.
> ```
>
> **(v)** For every positive computable $`\beta`$,
>
> ```math
> Z_H(\beta)\equiv_{\mathrm T}\mathbf0'.
> ```
>
> For the same system, one fixed single-mode projection $`\Pi_0`$ satisfies
>
> ```math
> \mathop{\mathrm{Tr}}(\Pi_0\rho_\beta)\equiv_{\mathrm T}\mathbf0',\qquad
>  \rho_\beta=Z_H(\beta)^{-1}e^{-\beta H}.
> ```
>
> **(vi)** The maps $`e^{-itH}`$ and $`e^{-\beta H}`$ are uniformly computable in the strong sense on computable vectors, for computable $`t`$ and positive computable $`\beta`$. Moreover $`e^{-2\pi iH}=I`$ exactly.
>
> **(vii)** Every Gibbs state is fully separable. All its Hamiltonian-energy moments are finite, whereas
>
> ```math
> \mathop{\mathrm{Tr}}(T^\alpha\rho_\beta)=\infty
>  \qquad\text{for every }\alpha\gt 0,\ \beta\gt 0.
> ```

*Proof uses an imported input. Assumes imported single-fold Diophantine representation theorem (OpenAI family 242); transfer proved in sections.*

**Proposition** (Degree and locality) · `prop:locality`

> The polynomial $`h`$ has integer coefficients and degree at most five. Its number-operator realization is a sum of positive strongly commuting terms, each supported on at most four modes.

**Proposition** (Compact resolvent and effective dimension bound) · `prop:count`

> Inequality [eq:count-main] holds. In particular, $`H`$ has compact resolvent.

**Corollary** (Spectral multiplicities encode the set) · `cor:mult`

> There is a computable sequence $`(r_m)_{m\ge1}`$ of nonnegative integers such that the multiplicity $`\mu_m`$ of the integer energy $`m`$ is
>
> ```math
> \mu_0=1,\qquad \mu_m=r_m+\mathbf1_S(m-1)\quad(m\ge1).
> ```
>
> Consequently the full multiplicity sequence is Turing equivalent to $`S`$.

**Proposition** (Analyticity and finite energy moments) · `prop:analytic`

> The function $`Z_H(\beta)`$ is holomorphic on $`\Re\beta\gt 0`$. For every real $`\beta\gt 0`$ and every real $`p\ge0`$,
>
> ```math
> \mathop{\mathrm{Tr}}(H^p e^{-\beta H})\lt \infty.
> ```
>
> The Gibbs entropy is finite.

**Theorem** (Thermal degree identity) · `thm:degree`

> For the Hamiltonian associated with $`S`$, every positive computable $`\beta`$ satisfies
>
> ```math
> Z_H(\beta)\equiv_{\mathrm T} S.
> ```
>
> There is one fixed projection on the selector mode with the same degree.

**Corollary** (No effective Fock cutoff) · `cor:cutoff`

> For the complete instance and any fixed positive computable $`\beta`$, there is no computable function $`L(k)`$ that guarantees
>
> ```math
> \sum_{T(\mathbf n)\gt L(k)}e^{-\beta h(\mathbf n)}\le2^{-k}
>  \quad\text{for all }k.
> ```
>
> There is no computable occupation cutoff giving trace-norm convergence of the normalized finite-ball Gibbs states either.

**Proposition** (Strong computability of evolution) · `prop:evolution`

> For a computable vector $`\psi\in\mathcal H_R`$, the vectors $`e^{-itH}\psi`$ and $`e^{-\beta H}\psi`$ are computable uniformly in a computable name for $`\psi`$, computable $`t\in\mathbb R`$, and computable $`\beta\gt 0`$. Also $`e^{-2\pi iH}=I`$.

**Proposition** (Effective zero-temperature limit) · `prop:cooling`

> Despite its noncomputability at every positive computable temperature, $`\rho_\beta`$ converges to the known vacuum with the explicit estimate
>
> ```math
> \|\rho_\beta-\lvert\mathbf0\rangle\langle\mathbf0\rvert\|_1
>  =2\left(1-\frac1{Z_H(\beta)}\right)
>  \le 2\left(\frac q{1-q}+\frac q{(1-q)^R}\right).
> ```
>
> For $`0\lt \varepsilon\le1`$, it suffices to take
>
> ```math
> \beta\ge\log\max\lbrace 2R,8/\varepsilon\rbrace
> ```
>
> to make the trace-norm distance at most $`\varepsilon`$.

**Theorem** (All positive occupation moments diverge) · `thm:moments`

> If $`S`$ is noncomputable, equation [eq:occupation-main] holds for all real $`\alpha\gt 0`$ and $`\beta\gt 0`$.

**Proposition** (Effective confinement is a sufficient condition) · `prop:momentcriterion`

> Let a diagonal nonnegative Hamiltonian have computable basis energies and finite Gibbs trace at a computable $`\beta\gt 0`$. If, for some positive computable $`\alpha`$,
>
> ```math
> \sum_{\mathbf n}(1+T(\mathbf n))^\alpha
>                   e^{-\beta h(\mathbf n)}\lt \infty,
> ```
>
> then its partition function is a computable real. This is a statement about the fixed system, without a uniform promise algorithm for finding the moment bound.

**Theorem** (Harmonic regularization) · `thm:regularization`

> For the complete instance define $`H_\epsilon=H+\epsilon T`$.
>
> **(i)** For every positive computable $`\epsilon`$ and $`\beta`$, the partition function $`Z_{\epsilon}(\beta)`$, the Gibbs state in trace norm, and the selector probability $`p_{0,\epsilon}(\beta)`$ are computable, uniformly in these parameters. The vacuum remains the unique ground state and the gap is at least one.
>
> **(ii)** As $`\epsilon\downarrow0`$, $`Z_{\epsilon}(\beta)\uparrow Z_H(\beta)`$, and the normalized Gibbs states converge in trace norm to $`\rho_\beta`$. For fixed positive computable $`\beta`$, there is no computable convergence modulus along $`\epsilon_n=2^{-n}`$ for the partition function, the selector probability, or the Gibbs state in trace norm.
>
> **(iii)** For every real $`\beta\gt 0`$ and $`\alpha\gt 0`$,
>
> ```math
> \limsup_{\epsilon\downarrow0}
>  \frac{Z_H(\beta)-Z_\epsilon(\beta)}{\epsilon^\alpha}=\infty.
> ```
>
> Also
>
> ```math
> \lim_{\epsilon\downarrow0}
>        \bigl(-\partial_\epsilon Z_\epsilon(\beta)\bigr)=\infty.
> ```
>
> **(iv)** $`H_\epsilon`$ is bounded below if and only if $`\epsilon\ge0`$.

**Theorem** (Common-architecture realization) · `thm:universal`

> There is a fixed finite number $`R`$ and a computable family of integer polynomials $`(h_a)_{a\in\mathbb N}`$, all of number-operator degree at most five, with a common positive four-mode architecture, such that:
>
> **(i)** Every $`H_a=h_a(N)`$ has the known vacuum as its unique ground state, gap exactly one, compact resolvent, and the uniform bounds [eq:count-main] and [eq:heat-main] with this same $`R`$.
>
> **(ii)** For every positive computable $`\beta`$,
>
> ```math
> Z_{H_a}(\beta)\equiv_{\mathrm T}\mathop{\mathrm{Tr}}(\Pi_0\rho_{a,\beta})\equiv_{\mathrm T} W_a.
> ```
>
> Thus every computably enumerable Turing degree occurs.
>
> **(iii)** The dependence of every polynomial coefficient on $`a`$ has degree at most two. All parameter dependence can be confined to one squared input-wire constraint before multiplication by $`1+T`$.

<sub>Also in `paper.tex`, not listed: 1 accepted input, 5 lemmas, 1 remark.</sub>

## normalization_query_phase_diagram_2026-12-01

**Optimal query exponents for log-concave normalization — A product sampling reduction and a curvature–accuracy phase diagram** — [`normalization_complexity.tex`](normalization_query_phase_diagram_2026-12-01/normalization_complexity.tex)

Packet notes: [`README.txt`](normalization_query_phase_diagram_2026-12-01/README.txt).

**Theorem** (Upper bound) · `thm:main-upper`

> Under the accepted sampling theorem, for every fixed $`\eta\gt 0`$ there is $`K_\eta\lt \infty`$ such that, for all $`d\ge2`$, $`0\lt \beta\le1`$, and $`0\lt \varepsilon\le1/4`$,
>
> ```math
> \boxed{Q_{\mathrm{norm}}(d,\beta,\varepsilon)
>  \le K_\eta d^\eta
>         \left(1+\frac{\beta^2d}{\varepsilon^2}\right)^{1+\eta}.}
> ```
>
> More precisely, let
>
> ```math
> m=\max\left\lbrace 1,\left\lceil64\beta^2d/\varepsilon^2\right\rceil\right\rbrace .
> ```
>
> If $`S(D)`$ caps a $`1/10`$\-TV sampler for $`\mathcal V_{D,1}`$, one run of the algorithm uses at most $`m[S(dm)+1]`$ original queries and succeeds with probability at least $`139/160`$. Success $`1-\delta`$, for $`0\lt \delta\lt 1/2`$, costs an additional factor $`O(\log(1/\delta))`$.

**Theorem** (Lower bound, with all parameters visible) · `thm:main-lower`

> For every fixed integer $`k\ge5`$, there are positive constants $`c_k,A_k`$ such that, whenever $`d\ge2k`$, $`0\lt \beta\le1`$, $`0\lt \varepsilon\le1/4`$, and $`d\beta\ge A_k\varepsilon`$,
>
> ```math
> \boxed{Q_{\mathrm{norm}}(d,\beta,\varepsilon)
>  \ge c_k\beta^{2k/(k+4)}
>        d^{(k-4)/(k+4)}\varepsilon^{-2k/(k+4)}.}
> ```
>
> This lower bound permits arbitrary randomized adaptive queries and unrestricted computation between them.

**Corollary** (Exact power-law phase diagram) · `cor:phase`

> Fix $`a,b\ge0`$ and $`0\lt \varepsilon_0\le1/4`$. Set $`\beta_d=d^{-b}`$ and $`\varepsilon_d=\varepsilon_0d^{-a}`$. Under the accepted sampler,
>
> ```math
> \boxed{\displaystyle
>  \lim_{d\to\infty}
>  \frac{\log\!\left(1+Q_{\mathrm{norm}}(d,\beta_d,\varepsilon_d)\right)}{\log d}
>  =\max\lbrace 0,1+2a-2b\rbrace .}
> ```
>
> If $`b\ge a+1/2`$, a bounded number of queries suffices. In the open range $`a+1/2\lt b\lt a+1`$, exactly one query is optimal for all sufficiently large $`d`$. If $`b\gt a+1`$, zero queries are optimal for all sufficiently large $`d`$. These bounded-, one-, and zero-query upper bounds are unconditional.

**Proposition** (Gaussian importance sampling) · `prop:direct`

> If $`0\lt \beta\le1`$ and $`\beta^2d\le1`$, then for all $`0\lt \varepsilon\le1/4`$,
>
> ```math
> Q_{\mathrm{norm}}(d,\beta,\varepsilon)
>  \le \max\lbrace 1,\lceil64\beta^2d/\varepsilon^2\rceil\rbrace .
> ```
>
> More specifically, one Gaussian sample gives a relative-$`\varepsilon`$ estimate with failure probability at most $`(e^{\beta^2d}-1)/\varepsilon^2`$.

**Theorem** (Uniform curvature-sensitive lower bound) · `thm:curvature-lower`

> For each integer $`k\ge5`$, there are constants $`c_k,C_k\gt 0`$ such that the following holds. Suppose
>
> ```math
> d\ge2k,\qquad 0\lt \beta\le1,\qquad 0\lt \varepsilon\le1/4,
>  \qquad d\beta\ge C_k\varepsilon.
> ```
>
> Any randomized algorithm that, for every $`V\in\mathcal V_{d,\beta}`$, estimates $`Z_V=\int e^{-V(x)}\,dx`$ to relative error $`\varepsilon`$ with probability at least $`2/3`$, must have worst-case query budget at least
>
> ```math
> c_k\,\beta^{2k/(k+4)}
>        d^{(k-4)/(k+4)}\varepsilon^{-2k/(k+4)}.
> ```
>
> The constants are independent of $`\beta`$, $`d`$, and $`\varepsilon`$.

**Proposition** (Zero queries, including randomized algorithms) · `prop:zero`

> For every $`d\ge2`$, $`0\le\beta\le1`$, and $`0\lt \varepsilon\lt 1`$,
>
> ```math
> \boxed{Q_{\mathrm{norm}}(d,\beta,\varepsilon)=0
>  \quad\Longleftrightarrow\quad
>  \varepsilon\ge\tanh\left(\frac d4\log(1+\beta)\right).}
> ```
>
> The same characterization holds for any required success probability strictly greater than $`1/2`$.

**Proposition** (One-query strip) · `prop:one`

> Fix $`a,b\ge0`$ and $`0\lt \varepsilon_0\le1/4`$. If
>
> ```math
> a+\tfrac12\lt b\lt a+1,
> ```
>
> then $`Q_{\mathrm{norm}}(d,d^{-b},\varepsilon_0d^{-a})=1`$ for all sufficiently large $`d`$. If $`b\ge a+1/2`$, the query budget is bounded independently of $`d`$. If $`b\gt a+1`$, it is zero eventually.

<sub>Also in `normalization_complexity.tex`, not listed: 1 definition, 3 lemmas, 1 remark.</sub>

## numerical_hardness_and_spin_currents_2026-12-01

**Sharp kinetic energy with matrix currents — Exact current elimination, singular densities, and equality cases in one dimension** — [`nonabelian_spin_current.tex`](numerical_hardness_and_spin_currents_2026-12-01/nonabelian_spin_current.tex)

**Border Hardness Forces Numerical Anti-Concentration — Adaptive, randomized arithmetic approximation of the permanent** — [`robust_arithmetic_lower_bounds.tex`](numerical_hardness_and_spin_currents_2026-12-01/robust_arithmetic_lower_bounds.tex)

Packet notes: [`README.txt`](numerical_hardness_and_spin_currents_2026-12-01/README.txt).

Imported inputs, stated below but not proved in the packet: Theorem (Imported spectral input) `thm:input`.

### `nonabelian_spin_current.tex`

**Theorem** (Sharp matrix density–current bound) · `thm:main`

> Assume the inequality in Theorem [thm:input]. Every admissible $`\Gamma`$ satisfies
>
> ```math
> \boxed{\displaystyle
>  T(\Gamma)\geq\frac{\pi^2}{4}\int_{\mathbb R}\mathop{\mathrm{tr}} R^3\,dx
>                    +\int_{\mathbb R}\mathcal Q_R(J)\,dx.}
> ```
>
> The constants are independent of $`m`$, $`\mathop{\mathrm{Tr}}\Gamma`$, and the rank of $`\Gamma`$. The coefficient $`\pi^2/4`$ cannot be increased, and the coefficient $`1`$ of the current term cannot be increased while retaining the stated density coefficient.

**Theorem** (Exact constrained-search identity) · `thm:search`

> Suppose $`R\in L^1\cap L^\infty`$ is positive semidefinite, $`P_0JP_0=0`$ almost everywhere, and
>
> ```math
> A_*:=\mathcal S_R^\dagger J\in L^2_{\mathrm{loc}}(\mathbb R;\mathop{\mathrm{Herm}}_m),
>  \qquad E_J:=\int_{\mathbb R}\mathcal Q_R(J)\,dx\lt \infty.
> ```
>
> Let $`U`$ be the locally absolutely continuous solution of $`U'=iA_*U`$, $`U(0)=I`$, and put $`\widetilde R=U^*RU`$. Then
>
> ```math
> \boxed{\mathcal F(R,J)=E_J+\mathcal F(\widetilde R,0).}
> ```
>
> Multiplication by $`U^*`$ gives an energy-preserving-up-to-$`E_J`$ bijection between the two admissible classes. It preserves the full occupation spectrum, so the same identity holds after fixing particle number, imposing the projection condition, or prescribing occupations. This theorem does not require Theorem [thm:input].

**Theorem** (Rigidity in the regular-connection class) · `thm:equality`

> Assume both parts of Theorem [thm:input]. Let $`\Gamma`$ be admissible and suppose its optimal connection $`A_*=\mathcal S_R^\dagger J`$ belongs to $`L^2_{\mathrm{loc}}`$. Equality holds in [eq:main] if and only if $`\Gamma`$ is the orthogonal projection onto the span of
>
> ```math
> \psi_j(x)=U(x)V e_j g_{a_j,b_j}(x),\qquad 1\leq j\leq k\leq m,
> ```
>
> where $`V`$ is a constant unitary matrix, $`U`$ is a locally $`H^1`$ unitary matrix function, $`a_j\gt 0`$, and the additional derivative energy is finite:
>
> ```math
> \sum_{j=1}^k\int g_{a_j,b_j}^2\left\lVert U'Ve_j\right\rVert^2\lt \infty.
> ```
>
> The zero projection is included by allowing $`k=0`$. There is no claim here of an equality classification when $`A_*`$ fails the stated local regularity condition; the inequality itself has no such condition.

**Corollary** (Sharpness and occupation rigidity)

> Both coefficients in [eq:main] are optimal. A nonzero equality state in Theorem [thm:equality] has integer particle number $`k\leq m`$ and every nonzero occupation equals one.

Stated in the paper but not proved there:

**Theorem** (Imported spectral input) · `thm:input`

> For a measurable positive semidefinite Hermitian $`m\times m`$ potential $`W`$ satisfying $`\int_{\mathbb R}\mathop{\mathrm{tr}} W^{3/2}\lt \infty`$, let $`H_W=-d^2/dx^2-W`$ be its quadratic-form realization. Then
>
> ```math
> \mathop{\mathrm{Tr}}(H_W)_-\leq L\int_{\mathbb R}\mathop{\mathrm{tr}} W^{3/2}\,dx,
>  \qquad L=\frac{4}{3\sqrt3\,\pi}.
> ```
>
> Equality holds precisely when, for a constant unitary matrix $`V`$,
>
> ```math
> W(x)=V\mathop{\mathrm{diag}}\bigl(3a_1^2\mathop{\mathrm{sech}}^2(2a_1(x-b_1)),\ldots,
>               3a_k^2\mathop{\mathrm{sech}}^2(2a_k(x-b_k)),0,\ldots,0\bigr)V^*,
> ```
>
> where $`0\leq k\leq m`$, $`a_j\gt 0`$, and $`b_j\in\mathbb R`$. Each nonzero channel has one negative eigenvalue, $`-a_j^2`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `nonabelian_spin_current.tex`, not listed: 3 lemmas, 2 remarks.</sub>

### `robust_arithmetic_lower_bounds.tex`

**Theorem** (Positive-input numerical hardness) · `thm:headline`

> Assume the border circuit lower bound stated in `anthropics/formal-math/vp-vnp/Statement.lean`, at the commit specified in Section [sec:source]. There exist $`\gamma\gt 0`$ and $`n_0`$ such that, for every $`n\geq n_0`$, put
>
> ```math
> S_n=\left\lfloor n^{\gamma(\log_2 n)^{1/3}}\right\rfloor,
>  \qquad \alpha_n=\frac{1}{2^{S_n}+n}.
> ```
>
> There is a finite $`C_n\gt 0`$, depending on $`n`$ but on no algorithm, such that every randomized real arithmetic decision program $`\mathcal A`$ of depth at most $`S_n`$ obeys
>
> ```math
> \mathbb P\left\lbrace
>   \left|\mathcal A(A)-\mathop{\mathrm{perm}}(A)\right|\leq\varepsilon\mathop{\mathrm{perm}}(A)
>  \right\rbrace
>  \leq \min\lbrace 1,C_n\varepsilon^{\alpha_n}\rbrace
>  \qquad(\varepsilon\gt 0),
> ```
>
> where the entries of $`A`$ are independently uniform on $`[1,2]`$, and the program's random seed is independent of $`A`$. All real constants may depend arbitrarily on $`n`$ and $`\varepsilon`$. A different program may be chosen for every precision.
>
> The same assertion holds for the Hamiltonian cycle polynomial
>
> ```math
> \mathop{\mathrm{HC}}_n(A)=\sum_{\substack{\sigma\in S_n\\\sigma\text{ is one cycle}}}
>              \prod_{i=1}^n a_{i,\sigma(i)}.
> ```

*Proof uses an imported input. Assumes imported border lower bound MainTheoremApprox (anthropics/formal-math); closes with "This proves Theorem headline".*

**Proposition** (Gap from border hardness) · `prop:gap`

> If $`\underline{\mathop{\mathrm{size}}}_{\mathbb C}(F)\gt G(s,N,d)`$, then
>
> ```math
> 0\lt \eta_{F,s,K}\lt \infty,
>  \qquad 1\leq B_{s,K}\lt \infty.
> ```
>
> For $`K=[-1,1]^N`$ one may take the explicit upper bound
>
> ```math
> B_{s,K}\leq \sqrt{\binom{N+2^s}{N}}.
> ```
>
> For $`K=[1,2]^N`$ one may take
>
> ```math
> B_{s,K}\leq 2^{2^s}\sqrt{\binom{N+2^s}{N}}.
> ```

**Theorem** (Uniform numerical anti-concentration) · `thm:main`

> Let $`N\geq1`$, $`s\geq0`$, and $`F\in\mathbb R[x_1,\ldots,x_N]`$ have degree at most $`d`$. Suppose
>
> ```math
> \underline{\mathop{\mathrm{size}}}_{\mathbb C}(F)\gt 100(s+N+1)(d+1)^2.
> ```
>
> For $`K`$ as above, define $`D,L,\eta_{F,s,K},B_{s,K}`$ by [eq:parameters]–[eq:den], and set
>
> ```math
> C_{F,s,K}=4N\,3^s\left(\frac{B_{s,K}}{\eta_{F,s,K}}\right)^{1/L}.
> ```
>
> Every randomized arithmetic decision program $`\mathcal A`$ of depth at most $`s`$ satisfies
>
> ```math
> \mathbb P_{X,R}\lbrace
>   \mathcal A(X;R)\text{ is defined and }
>   \left|\mathcal A(X;R)-F(X)\right|\leq\varepsilon
>  \rbrace
>  \leq\min\lbrace 1,C_{F,s,K}\varepsilon^{1/L}\rbrace
> ```
>
> for all $`\varepsilon\gt 0`$, where $`X`$ is uniform on $`K`$ and $`R`$ is independent of $`X`$.

**Corollary** (Other continuous input laws) · `cor:density`

> If the input law $`\nu`$ has density at most $`M`$ relative to $`\mu_K`$, the right side of [eq:main] may be replaced by $`\min\lbrace 1,M C_{F,s,K}\varepsilon^{1/L}\rbrace`$. For every absolutely continuous law on $`K`$, even without a bounded density, the supremum success probability over all depth-$`s`$ programs tends to zero as $`\varepsilon\downarrow0`$.

**Corollary** (Expected-operation tradeoff) · `cor:expected`

> Under the hypotheses of Theorem [thm:main], any randomized arithmetic program, of arbitrary running time, satisfies
>
> ```math
> \mathbb P\lbrace \text{valid output with error at most }\varepsilon\rbrace
>  \leq \frac{\mathbb E T}{s+1}
>        +C_{F,s,K}\varepsilon^{1/(2^s+d)}.
> ```
>
> The assertion is trivial when $`\mathbb E T=\infty`$.

**Corollary** (Precision-uniform lower bound) · `cor:precision`

> Suppose for every $`\varepsilon\gt 0`$ an algorithm $`\mathcal A_\varepsilon`$ has absolute-error success probability at least $`p\gt 0`$ on the fixed input distribution. Then, whenever [eq:hardness] holds,
>
> ```math
> \liminf_{\varepsilon\downarrow0}\mathbb E T_\varepsilon\geq p(s+1).
> ```
>
> In particular, a uniform expected-operation bound $`q`$ for all precisions implies $`q\geq p(s+1)`$.

**Corollary** (Expected cost on positive matrices) · `cor:permexpected`

> For every sufficiently large $`n`$, any family of algorithms that achieves relative-error success probability at least $`p\gt 0`$ for every tolerance $`\varepsilon\gt 0`$ on uniformly random $`[1,2]`$ matrices obeys
>
> ```math
> \liminf_{\varepsilon\downarrow0}\mathbb E T_{n,\varepsilon}
>  \geq p\left(\left\lfloor
>         n^{\gamma(\log_2 n)^{1/3}}\right\rfloor+1\right).
> ```
>
> This holds for either $`\mathop{\mathrm{perm}}_n`$ or $`\mathop{\mathrm{HC}}_n`$ in the stated arithmetic model.

**Proposition** (Relative perturbation bound) · `prop:conditioning`

> Let $`F`$ be either $`\mathop{\mathrm{perm}}_n`$ or $`\mathop{\mathrm{HC}}_n`$, let every entry of $`A`$ be positive, and suppose $`0\leq\tau\lt 1`$ and $`\left|E_{ij}\right|\leq\tau A_{ij}`$ for every $`i,j`$. Then
>
> ```math
> (1-\tau)^n F(A)\leq F(A+E)\leq(1+\tau)^n F(A).
> ```
>
> Its first-order componentwise relative condition number is at most $`n`$.

**Proposition** (Effective threshold) · `prop:effective`

> Suppose $`F`$ has rational coefficients, $`K`$ is an axis-aligned cube with rational endpoints, $`s,N,d`$ are given integers, and $`\underline{\mathop{\mathrm{size}}}_{\mathbb C}(F)\gt G(s,N,d)`$. For every rational $`p\in(0,1)`$, a terminating algorithm produces a rational $`\varepsilon_0\gt 0`$ such that every randomized depth-$`s`$ program has absolute-error success probability at most $`p`$ for every $`0\lt \varepsilon\leq\varepsilon_0`$ on a uniformly distributed input in $`K`$.

<sub>Also in `robust_arithmetic_lower_bounds.tex`, not listed: 1 definition, 5 lemmas.</sub>

## partial_transpose_rank

**Sharp partial-transpose rank tradeoffs** — [`paper.tex`](partial_transpose_rank/paper.tex)

Packet notes: [`README.md`](partial_transpose_rank/README.md).

**Theorem** (Exact asymmetric three-factor frontier) · `thm:ellipse`

> Under the two inputs of Section [sec:inputs], over every field,
>
> ```math
> (\alpha,\beta)\text{ is attainable}
>  \quad\Longleftrightarrow\quad
>  \alpha\ge3\ \ \text{or}\ \ \alpha^2+3\beta^2\ge12.
> ```
>
> The same region holds for algebraic border decompositions over the algebraic closure of the field.

*Proof uses an imported input. Assumes inputs EP (Euclidean prices) and SC (shifted crossing) from OpenAI manuscript; proof section follows, ends "completes the proof".*

**Corollary** (A missing type has a polynomial cost) · `cor:missing`

> For
>
> ```math
> \mathrm I_{n^3}=A_1^{\Gamma_1}+A_2^{\Gamma_2}+A_3^{\Gamma_3},
> ```
>
> the minimum of $`\mathop{\mathrm{rank}} A_1+\mathop{\mathrm{rank}} A_2+\mathop{\mathrm{rank}} A_3`$, and the minimum possible largest rank, are both $`n^{2+o(1)}`$. With all four types available, the corresponding exponent is $`\sqrt3`$. Hence the ratio between the restricted and unrestricted optimal rank costs is $`n^{2-\sqrt3+o(1)}`$.

*Proof uses an imported input. Immediate alpha=0 case of thm:ellipse (β\_min = 2), conditional on EP and SC inputs; no separate proof environment.*

**Corollary** (Asymptotic vector obstruction) · `cor:vector`

> Suppose $`d_i=N^{t_i+o(1)}`$ with fixed $`t_i\gt 0`$. If a fixed collection of cuts has an exact decomposition with rank budgets $`N^{a_\epsilon+o(1)}`$, then, for every choice of unit vectors $`x_i`$, at least one allowed cut type satisfies
>
> ```math
> a_\epsilon\ge
>  \left\|\sum_i\epsilon_i t_i x_i\right\|.
> ```
>
> Here it is enough to rule out strict inequality in the reverse direction on every allowed cut; absent cuts are omitted.

**Corollary** (Three-factor hierarchy) · `cor:hierarchy`

> The exponent depends only on $`k=|\mathcal C|`$ and equals
>
> ```math
> R_{\mathcal C}(n)=n^{\theta_k+o(1)},\qquad
>  (\theta_1,\theta_2,\theta_3,\theta_4)
>  =(3,\sqrt5,2,\sqrt3).
> ```
>
> The same holds for algebraic border rank.

**Theorem** (Two equal wire rates) · `thm:weightedthree`

> Let the three local dimensions be $`\lceil N^u\rceil,\lceil N^u\rceil,\lceil N^v\rceil`$, where $`u,v\gt 0`$ are fixed. Forbid the ordinary type, leaving the three singleton partial-transpose types. The minimum total preferred rank and the minimum largest preferred rank have exponent
>
> ```math
> R(u,v)=\frac{v+\sqrt{v^2+8u^2}}{2}.
> ```
>
> The formula holds over every field and in the algebraic border model.

**Theorem** (Finite hexagon bound) · `thm:finitehex`

> Let $`n\ge2`$, $`L=\log_2n`$, and suppose the ordinary type is absent. If the three preferred ranks are $`r_1,r_2,r_3`$ and $`a_j=\log_2\max(1,r_j)`$, then
>
> ```math
> \sum_{j=1}^3
>  2^{-(2L-a_j)_+^2/(6L)}\ge1.
> ```
>
> Consequently
>
> ```math
> \max_j a_j\ge2L-\sqrt{6L\log_2 3}.
> ```
>
> These bounds also hold for the corresponding algebraic border allocations.

**Theorem** (Two-type region) · `thm:two`

> Fix $`s,t\gt 0`$, with $`m=\lceil N^s\rceil`$ and $`n=\lceil N^t\rceil`$. The identity
>
> ```math
> \mathrm I_{mn}=A+B^\Gamma,\qquad
>  \mathop{\mathrm{rank}} A\le N^{\alpha+o(1)},\quad
>  \mathop{\mathrm{rank}} B\le N^{\beta+o(1)}
> ```
>
> is attainable for all large $`N`$ over every field precisely when
>
> ```math
> \alpha\ge s+t
>  \quad\text{or}\quad
>  \beta\ge s+t
>  \quad\text{or}\quad
>  \alpha^2+\beta^2\ge2(s^2+t^2).
> ```
>
> The same region holds in the algebraic border model.

**Proposition** (Finite square-rank uncertainty) · `prop:finite2`

> For $`d\ge2`$ and $`\mathrm I_{d^2}=A+B^\Gamma`$, write
>
> ```math
> \ell=\log_2d,\quad a=\log_2\max(1,\mathop{\mathrm{rank}} A),\quad
>  b=\log_2\max(1,\mathop{\mathrm{rank}} B).
> ```
>
> Then
>
> ```math
> \sqrt{a^2+b^2}\ge2\ell-2^{7/4}\sqrt{\ell}.
> ```
>
> More precisely, for $`-1\lt c\lt 1`$, let
>
> ```math
> p_\pm=\ell\sqrt{2\pm2c},\quad
>  W(c)=\sqrt{2+2c}+\sqrt{2-2c}.
> ```
>
> Then
>
> ```math
> 2^{-(p_+-a)_+^2/(2\ell W(c))}
>  +2^{-(p_--b)_+^2/(2\ell W(c))}\ge1.
> ```
>
> The same statements hold for algebraic border allocations.

**Theorem** (Multiplicative cancellation bound) · `thm:cancel`

> Suppose
>
> ```math
> F=\sum_t A_t^{\Gamma_{S_t}}
> ```
>
> is entrywise nonnegative and has total entry mass one, with real matrices $`A_t`$. Define
>
> ```math
> R=\sum_t\mathop{\mathrm{rank}} A_t,\quad
>  \eta=\sum_t\sum_{i,j}\max\lbrace -(A_t)_{ij},0\rbrace ,\quad
>  \delta=d_{\mathrm{TV}}(F,P)=\frac12\sum_{i,j}|F_{ij}-P_{ij}|.
> ```
>
> Then
>
> ```math
> R(1+2\eta)\ge D(1-\delta)^2.
> ```
>
> For complex summands, the same conclusion holds with $`1+2\eta`$ replaced by $`\kappa=\sum_t\|A_t\|_{\mathrm{ent},1}`$, provided the sum $`F`$ is still a probability array.

**Corollary** (Necessary instability of rank-optimal representations)

> For an exact decomposition of $`P`$, its entrywise summand condition number
>
> ```math
> \kappa=\sum_t\|A_t\|_{\mathrm{ent},1}
> ```
>
> satisfies $`\kappa\ge D/R`$. Consequently a three-type decomposition of $`P=\mathrm I_{n^3}/n^3`$ with total rank $`n^{2+o(1)}`$ has
>
> ```math
> \kappa\ge n^{1-o(1)}.
> ```
>
> An unrestricted rank-optimal four-type decomposition has
>
> ```math
> \kappa\ge n^{3-\sqrt3-o(1)}.
> ```
>
> For real summands, $`\eta=(\kappa-1)/2`$.

**Proposition** (Affine rank–error–cancellation bound) · `prop:affine`

> Under the real hypotheses of Theorem [thm:cancel],
>
> ```math
> \frac RD+\eta+\frac32\delta\ge1.
> ```
>
> The coefficients of $`\eta`$ and $`\delta`$ are separately sharp, and simultaneous equality occurs on grids dense in the triangle $`\eta,\delta\ge0`$, $`\eta+\delta\le1/2`$.

<sub>Also in `paper.tex`, not listed: 1 definition, 5 lemmas, 1 remark.</sub>

## pit-from-permanent-hardness

**Deterministic identity testing in time $`2^{n^{o(1)}}`$ for arithmetic circuits and for the closure of $`\mathsf{VP}`$** — [`paper/paper.tex`](pit-from-permanent-hardness/paper/paper.tex)

Packet notes: [`README.md`](pit-from-permanent-hardness/README.md).

**Theorem** (main theorem; uses Input [in:B]) · `t:main`

> There are constants $`C\gt 0`$ and $`N_0`$ and a deterministic algorithm that, given $`N\ge N_0`$ in unary, outputs in time $`\exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)`$ a set $`\mathcal{H}_N\subseteq\mathbb{Z}^N`$ with the following property: for every field $`F`$ of characteristic zero, $`\mathcal{H}_N`$ is a hitting set for $`\mathcal{C}_F(N,N,N)`$. In particular $`|\mathcal{H}_N|\le \exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)=2^{N^{o(1)}}`$.

**Theorem** (uses only the Lean-checked Input [in:A]) · `t:mainA`

> The statement of Theorem [t:main] holds with $`\exp\exp\bigl(C(\ln N)^{3/4}\bigr)`$ in place of $`\exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)`$.

**Theorem** (hardness to hitting sets) · `t:general`

> Let $`F`$ be a field of characteristic zero, and let $`m\ge 2`$ and $`N\ge 2`$ be integers with
>
> ```math
> \underline{L}_F(\mathrm{PERM}_m) \gt  (m+1)^4 N^9 .
> ```
>
> Then for all $`n,s,d\le N`$ the set $`G_{m,n}\bigl(\lbrace 0,1,\dots,d\rbrace ^{U}\bigr)\subseteq\mathbb{Z}^n`$, where $`|U|\lt 2m^4`$, is a hitting set for $`\mathcal{C}_F(n,s,d)`$. It has at most $`(d+1)^{2m^4}`$ points, and their coordinates are nonnegative integers below $`m!\,d^m+1`$.

**Theorem** (conditional; uses Input [in:C]) · `t:ports`

> Suppose that characteristic zero admits ports. Then there are constants $`C`$ and $`N_0`$ such that the statement of Theorem [t:main] holds with $`\exp\bigl((\ln N)^{C}\bigr)`$ in place of $`\exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)`$; that is, $`\mathcal{C}_F(N,N,N)`$ has explicit hitting sets of quasi-polynomial size.

**Corollary** (identity testing) · `c:pit-intro`

> There is a deterministic algorithm that decides whether an arithmetic circuit with integer constants, of size $`s`$ and syntactic degree at most $`d`$, computes the zero polynomial, in time $`\exp\exp\bigl(O(\sqrt{\ln N}\,\ln\ln N)\bigr)`$ times a polynomial in the bit length of the constants, where $`N=\max(2s,d)`$. The bound holds at every input length.

*Proof uses an imported input. Proved in Applications section from hitting sets (t:main), which uses imported Input B (OpenAI Theorem 1.1); "This proves Corollary c:pit-intro".*

**Corollary** (Edmonds's problem) · `c:edmonds-intro`

> The rank over $`\mathbb{Q}(x_1,\dots,x_n)`$ of a $`\nu\times\nu`$ matrix whose entries are affine linear forms in $`x_1,\dots,x_n`$ with integer coefficients can be computed deterministically in time $`\exp\exp\bigl(O(\sqrt{\ln(\nu+n)}\,\ln\ln(\nu+n))\bigr)`$ times a polynomial in the bit length of the coefficients. In particular one can decide in this time whether the determinant of such a matrix vanishes identically.

**Corollary** (Exact Matching) · `c:em-intro`

> There is a deterministic algorithm that, given a graph on $`\nu`$ vertices whose edges are colored red and blue and an integer $`k`$, decides whether the graph has a perfect matching with exactly $`k`$ red edges, in time $`\exp\exp\bigl(O(\sqrt{\ln\nu}\,\ln\ln\nu)\bigr)=2^{\nu^{o(1)}}`$.

**Theorem** (reconstruction) · `t:recon`

> Let $`F`$ be a field of characteristic zero, let $`m\ge2`$ and $`n,s,d\ge1`$, and let $`f\in\mathcal{C}_F(n,s,d)`$ be nonzero. If $`f\circ G_{m,n}=0`$ in $`F[z_u:u\in U]`$, then
>
> ```math
> \underline{L}_F(\mathrm{PERM}_m)\;\le\;B(m,n,s,d):=(m+1)^4(d+1)^3\bigl(s+3+3n^{3/2}\bigr).
> ```

**Corollary** (hitting sets from hardness) · `c:hit`

> Let $`F`$ be a field of characteristic zero, $`m\ge2`$ and $`n,s,d\ge1`$, and suppose that $`\underline{L}_F(\mathrm{PERM}_m)\gt B(m,n,s,d)`$. Then
>
> ```math
> \mathcal{H}=G_{m,n}\bigl(\lbrace 0,1,\dots,d\rbrace ^U\bigr)\subseteq\mathbb{Z}^n
> ```
>
> is a hitting set for $`\mathcal{C}_F(n,s,d)`$. It has at most $`(d+1)^{\ell}\le(d+1)^{2m^4}`$ points, whose coordinates are integers between $`0`$ and $`m!\,d^m`$, and it can be listed with $`O\bigl((d+1)^{\ell}\,n\,2^mm^2\bigr)`$ arithmetic operations on integers of at most $`m\log(md+1)+1`$ bits, after computing the design in time polynomial in $`m`$ and $`n`$.

**Corollary** · `c:pit`

> There is a deterministic algorithm that, given a circuit $`\Phi`$ of size $`s`$ whose inputs are variables and integers of absolute value less than $`2^b`$ and whose output has syntactic degree at most $`d`$, decides whether $`\Phi`$ computes the zero polynomial in time $`T(N)\cdot b^{O(1)}`$, where $`N=\max(2s,d)`$.

<sub>Also in `paper/paper.tex`, not listed: 1 definition, 3 inputs, 5 lemmas, 6 remarks.</sub>

## polynomial_gibbs_trace_2026-11-30

**Quintic Gibbs ensembles with prescribed computability — Known ground states, an exact spectral gap, and halting-complete thermal probabilities** — [`polynomial_gibbs_trace.tex`](polynomial_gibbs_trace_2026-11-30/polynomial_gibbs_trace.tex)

Packet notes: [`README.md`](polynomial_gibbs_trace_2026-11-30/README.md).

**Theorem** (Universal polynomial realization, relative to $`\mathsf{SF}`$) · `thm:main`

> Assume the single-fold representation theorem $`\mathsf{SF}`$ of Section [sec:source]. There are a finite integer $`M`$ and one polynomial
>
> ```math
> h\in\mathbb Z[A,X_0,\ldots,X_{M-1}],\qquad \deg h\le5,
> ```
>
> with the following properties. For every $`a\in\mathbb N_0`$, put $`h_a(\mathbf n)=h(a,\mathbf n)`$ and let $`H_a`$ act diagonally on $`\ell^2(\mathbb N_0^M)`$ with eigenvalue $`h_a(\mathbf n)`$ at $`\lvert \mathbf n\rangle`$.
>
> **(i)** $`h_a(\mathbf n)\in\mathbb N_0`$, the sole zero is $`\mathbf n=\boldsymbol 0`$, and
>
> ```math
> h_a(j,0,\ldots,0)=j\quad(j\in\mathbb N_0).
> ```
>
> **(ii)** $`H_a`$ is self-adjoint on its natural maximal domain, has compact resolvent, and $`\mathop{\mathrm{spec}}(H_a)=\mathbb N_0`$ as a set. The vacuum and the first excited state are unique and explicitly known. In particular, $`\mathop{\mathrm{gap}}(H_a)=1`$.
>
> **(iii)** For every real $`\beta\gt 0`$,
>
> ```math
> Z_a(\beta)=\mathop{\mathrm{Tr}}(e^{-\beta H_a})\lt \infty.
> ```
>
> For every positive computable $`\beta`$,
>
> ```math
> \mathop{\mathrm{deg}}_{\mathrm T} Z_a(\beta)=\mathop{\mathrm{deg}}_{\mathrm T} W_a.
> ```
>
> **(iv)** The vacuum probability in the Gibbs state $`e^{-\beta H_a}/Z_a(\beta)`$, its free energy $`-\beta^{-1}\log Z_a(\beta)`$, and the thermal expectation of one fixed one-mode projection all have degree $`\mathop{\mathrm{deg}}_{\mathrm T} W_a`$ at every positive computable $`\beta`$.
>
> The integers in the polynomial, its mode count, and its expression are independent of $`a`$ and $`\beta`$.

*Proof uses an imported input. Explicitly "relative to SF" (imported single-fold theorem, family 242); implication proved, input not.*

**Corollary** (Exact range of thermal degrees) · `cor:classification`

> Under $`\mathsf{SF}`$, the possible Turing degrees of finite partition functions of computable polynomial lattice energies at positive computable inverse temperatures are exactly the c.e. degrees. All of them already occur within the family in Theorem [thm:main], with its common finite mode count, quintic degree bound, known vacuum, and spectrum $`\mathbb N_0`$.

*Proof uses an imported input. Under the imported theorem SF; short argument given after statement using thm:main.*

**Theorem** (Regularization and occupation) · `thm:regularization-summary`

> For the same family, let $`\widehat N`$ be total occupation and put
>
> ```math
> H_{a,\varepsilon}=H_a+\varepsilon\widehat N,\qquad \varepsilon\ge0.
> ```
>
> Then $`\mathop{\mathrm{gap}}(H_{a,\varepsilon})=1+\varepsilon`$. For positive computable $`\varepsilon`$ and $`\beta`$, its partition function and Gibbs state are computable. As $`\varepsilon\downarrow0`$, the heat operators converge in trace norm, the normalized Gibbs states converge in trace norm, and the Hamiltonians converge in norm resolvent. If $`W_a`$ is nonrecursive, norm-resolvent convergence has no computable modulus; the thermal convergences have no computable modulus at any positive computable $`\beta`$. In that case, for every $`\beta,p\gt 0`$,
>
> ```math
> \mathop{\mathrm{Tr}}(\widehat N^p e^{-\beta H_a})=\infty,
>  \qquad
>  \mathop{\mathrm{Tr}}(H_a^k e^{-\beta H_a})\lt \infty\quad(k\in\mathbb N_0).
> ```

*Proof uses an imported input. Under the imported theorem SF; proved via sections on regularization and occupation.*

**Proposition** (Properness on the lattice) · `prop:proper`

> Every sublevel set $`\lbrace \mathbf n:h_a(\mathbf n)\le L\rbrace`$ is finite. The sole state of energy zero is $`\boldsymbol 0`$, and the sole state of energy one is $`(1,0,\ldots,0)`$.

**Corollary** (All unnormalized energy moments) · `cor:derivatives`

> For every $`k\in\mathbb N_0`$ and every positive computable $`\beta`$, the finite quantity $`\mathop{\mathrm{Tr}}(H_a^k e^{-\beta H_a})`$ has degree $`\mathop{\mathrm{deg}}_{\mathrm T} W_a`$.

**Proposition** (Strong computability) · `prop:dynamics`

> For computable real time $`\tau`$, the unitary $`e^{-i\tau H_a}`$ is strongly computable. For computable $`\beta\gt 0`$, the contraction $`e^{-\beta H_a}`$ is strongly computable. Neither statement requires a computable trace.

**Proposition** (Convergence without a computable modulus) · `prop:no-modulus`

> Fix $`a`$ with $`W_a`$ nonrecursive and a positive computable $`\beta`$. Then
>
> ```math
> Z_{a,\varepsilon}(\beta)\uparrow Z_a(\beta)
>  \quad(\varepsilon\downarrow0),
> ```
>
> but there is no computable convergence modulus, even along $`\varepsilon=2^{-k}`$. The corresponding heat operators and Gibbs states converge in trace norm without a computable modulus.

**Proposition** · `prop:resolvent`

> For every $`a`$,
>
> ```math
> \left\lVert (H_a+1)^{-1}-(H_{a,\varepsilon}+1)^{-1}\right\rVert\longrightarrow0
>  \quad(\varepsilon\downarrow0).
> ```
>
> If $`W_a`$ is nonrecursive, this convergence has no computable modulus along $`\varepsilon=2^{-k}`$.

**Theorem** (All computable unbounded occupation penalties diverge) · `thm:occupation`

> Let $`W_a`$ be nonrecursive. If $`g:\mathbb N_0\to[0,\infty)`$ is computable, nondecreasing, and unbounded, then for every real $`\beta\gt 0`$,
>
> ```math
> \mathop{\mathrm{Tr}}\bigl(g(\widehat N)e^{-\beta H_a}\bigr)=\infty.
> ```
>
> In particular, every positive real power of occupation has infinite expectation in the normalized Gibbs state.

**Corollary** (Singular response at zero penalty)

> For nonrecursive $`W_a`$ and every $`\beta\gt 0`$,
>
> ```math
> \lim_{\varepsilon\downarrow0}
>  \frac{Z_a(\beta)-Z_{a,\varepsilon}(\beta)}{\varepsilon}=+\infty.
> ```
>
> Thus the right derivative with respect to the penalty coefficient is $`-\infty`$ at zero, although the partition function is continuous there and the spectral gap stays at least one.

<sub>Also in `polynomial_gibbs_trace.tex`, not listed: 1 definition, 3 lemmas.</sub>

## prime_constellation_packing

**Almost-complete packings by growing polynomial-difference grids** — [`prime_constellations.tex`](prime_constellation_packing/prime_constellations.tex)

Packet notes: [`README.md`](prime_constellation_packing/README.md).

**Theorem** (Local packing) · `thm:packing`

> Let $`h\in\mathbb Z[x]`$ have degree at least two, positive leading coefficient, and a root in $`(\mathbb Z/m\mathbb Z)^\times`$ for every $`m\ge1`$. Fix $`k\ge3`$ and $`0\lt \theta\lt 1`$. There are constants $`\lambda,\gamma\gt 0`$ and $`X_0`$ such that, for every integer $`X\ge X_0`$ and every subset $`A`$ of any interval of $`X`$ consecutive integers, there is a collection of pairwise disjoint separated grids contained in $`A`$ with
>
> ```math
> r=\lfloor\lambda\log\log X\rfloor,\qquad
>  d_i=h(q_i)\gt 0,\quad q_i\in\mathbb P,
> ```
>
> where all $`q_i`$ within a grid are distinct. Every grid lies within a subinterval of length $`L=\lceil\exp((\log X)^\theta)\rceil`$. The uncovered set $`R`$ satisfies
>
> ```math
> |R|\le X\exp(- (\log X)^\gamma)+L.
> ```
>
> The constants are independent of the interval and the subset. In particular the number of points in each grid is at least $`(k/2)(\log X)^{\lambda\log 2}`$.

**Theorem** (Uniform Frobenius packing) · `thm:frob`

> For $`h(x)=(x-1)^2`$, fix $`k,\theta`$ as above and take the resulting $`\lambda,\gamma`$. Fix $`0\lt \tau\lt \gamma`$. Let $`E/\mathbb Q`$ be a finite Galois extension, either totally real or CM, with degree $`n`$ and absolute discriminant $`\Delta`$. For each integer $`X`$ sufficiently large, uniformly in such $`E`$, assume
>
> ```math
> n\le\exp((\log X)^\tau),\qquad
>  \log\Delta+n\log(2X)\le\frac{\sqrt X}{(\log X)^2}.
> ```
>
> Then, simultaneously for every conjugacy class $`\mathcal C\subset\mathop{\mathrm{Gal}}(E/\mathbb Q)`$, all but an $`o(1)`$ fraction of the primes $`X\lt p\le2X`$ unramified in $`E`$ with $`\mathop{\mathrm{Frob}}_p=\mathcal C`$ can be partitioned into grids [eq:grid] with steps $`(q_i-1)^2`$ and $`r,L`$ as in Theorem [thm:packing]. The fraction left out is
>
> ```math
> O\bigl(n\log X\exp(- (\log X)^\gamma)\bigr)=o(1),
> ```
>
> with an absolute implied constant for sufficiently large $`X`$ (threshold depending on the fixed parameters). Packings for distinct classes are disjoint. The generator primes $`q_i`$ need not have the specified Frobenius class.

**Proposition** (Grid threshold) · `prop:threshold`

> Assume [eq:indep]–[eq:sparse] and [eq:sz]. For each fixed $`k\ge3`$, there exist $`\eta\gt 0`$ and $`N_0`$ such that whenever $`N\ge N_0`$, $`|B|\ge\delta N`$ and
>
> ```math
> b^r(\log(1/\delta)+U)\le\eta(\log N)^{\varepsilon_k},
> ```
>
> $`B\subset[N]`$ contains a separated $`k`$\-layer grid with $`r`$ proper steps in $`\mathcal D`$.

**Corollary** (Almost all primes)

> For each fixed $`k\ge3`$, $`0\lt \theta\lt 1`$, almost all primes in $`(X,2X]`$ can be partitioned into grids of size $`k2^{\lfloor\lambda\log\log X\rfloor}`$, of diameter at most $`L`$, with binary steps $`(q_i-1)^2`$. More generally the same holds for every subset of those primes of relative density bounded below by a positive constant. The leftover estimate is uniform over subsets.

**Corollary** (An amplified reciprocal-sum theorem) · `cor:harmonic`

> Fix $`h,k,\theta`$ as above. For every $`A\subset\mathbb N`$ there is a disjoint collection of separated grids in $`A`$ with $`r=\lfloor\lambda\log\log X\rfloor`$ in the dyadic interval $`(X,2X]`$, $`X=2^m`$, such that the exceptional set $`R`$ satisfies, for every fixed $`B\ge0`$,
>
> ```math
> \sum_{n\in R}\frac{(\log(2+n))^B}{n}\lt \infty.
> ```
>
> In particular, if the corresponding weighted reciprocal sum for $`A`$ diverges, then infinitely many of the grids occur, with unbounded dimension, and the union of the grids still has divergent weighted reciprocal sum.

**Corollary** (Growing modulus)

> With the same parameters and $`0\lt \tau\lt \gamma`$, for every integer modulus $`1\le m\le\exp((\log X)^\tau)`$, simultaneously in every reduced residue class modulo $`m`$, almost all primes in $`(X,2X]`$ in that class can be partitioned into separated grids with shifted-prime-square steps, with the uniform bound of Theorem [thm:frob] (using $`n=\varphi(m)`$).

**Corollary** (Many independent quadratic restrictions) · `cor:quad`

> Fix $`M\gt 0`$ and $`0\lt \tau\lt \gamma`$. Let $`s=s(X)`$ be an integer with $`s\log2\le(\log X)^\tau`$. Let $`d_1,\ldots,d_s`$ be positive squarefree integers at most $`X^M`$, independent modulo $`(\mathbb Q^\times)^2`$. For each sign vector $`\boldsymbol\sigma\in\lbrace -1,1\rbrace ^s`$, simultaneously, almost all primes $`p\in(X,2X]`$ satisfying
>
> ```math
> p\nmid 2\prod_i d_i,\qquad \left(\frac{d_i}{p}\right)=\sigma_i\quad(1\le i\le s)
> ```
>
> can be packed into grids with $`k2^r`$ distinct primes, as above. Every sign vector has asymptotically $`X/(2^s\log X)`$ such primes, uniformly. In particular one may impose a growing number of independent quadratic residue or nonresidue conditions on every vertex of the grid.

<sub>Also in `prime_constellations.tex`, not listed: 2 lemmas, 1 remark.</sub>

## prime_fingerprints

**Small primes distinguish number fields in prescribed progressions — A normal-closure-free quantitative theorem from totally real ERH** — [`paper.tex`](prime_fingerprints/paper.tex)

Packet notes: [`README.md`](prime_fingerprints/README.md).

**Theorem** (Progression-local prime test) · `thm:pair`

> Let $`K,L`$ be totally real or CM fields. Write $`N=d_K+d_L`$, $`D=D_KD_L`$, and let $`B`$ be a positive integer divisible by every prime dividing $`D`$. Put
>
> ```math
> U=2N\log D+N^2\log(3q)+N\log B,
>  \qquad X=(2\cdot10^6\varphi(q)U)^2.
> ```
>
> Assume (E). Exactly one of the following holds:
>
> **(i)** $`a_K(p)=a_L(p)`$ for every prime $`p\nmid Bq`$ with $`p\equiv a\pmod q`$;
>
> **(ii)** for every real $`x\ge X`$, there is such a prime $`x/2\lt p\lt x`$ with $`a_K(p)\ne a_L(p)`$.
>
> In case (ii) the number of these distinguishing primes in $`(x/2,x)`$ is at least
>
> ```math
> \frac{x}{8\varphi(q)\max(d_K,d_L)^2\log x}.
> ```
>
> Consequently the first distinguishing prime outside $`Bq`$, if any, is less than $`X`$.

**Corollary** (Finite polynomial-time prime fingerprints) · `cor:algorithm`

> Let $`f,g\in\mathbb Z[T]`$ be monic irreducible polynomials with nonzero discriminants defining totally real or CM fields. Put $`D'=|\mathop{\mathrm{disc}}(f)\mathop{\mathrm{disc}}(g)|`$ and $`N=\deg f+\deg g`$. To test arithmetic equivalence it suffices to compare
>
> ```math
> \deg\gcd(f\bmod p,T^p-T),\qquad\deg\gcd(g\bmod p,T^p-T)
> ```
>
> for every prime $`p\nmid D'`$ less than $`(2\cdot10^6(3N\log D'+N^2\log 3))^2`$. For a prescribed class modulo $`q`$, the same test with the cutoff $`(2\cdot10^6\varphi(q)(3N\log D'+N^2\log(3q)))^2`$ decides equality of the counts at all good primes in that class. The procedure is deterministic and polynomial in the dense coefficient input length and the numerical modulus $`q`$; in particular it is polynomial for fixed $`q`$. It is not claimed to be polynomial in $`\log q`$ alone.

**Theorem** (Virtual permutation character test) · `thm:virtual`

> Let $`E_1,\ldots,E_s`$ be finite étale algebras whose field factors are totally real or CM. Let $`c_i\in\mathbb Z`$, not all zero, omitting zero coefficients. Define
>
> ```math
> v(p)=\sum_i c_i a_{E_i}(p),\quad
>  N=\sum_i|c_i|d_{E_i},\quad L=\sum_i|c_i|\log D_{E_i}.
> ```
>
> Let $`B`$ contain all ramified primes of all $`E_i`$, and set
>
> ```math
> U=2NL+N^2\log(3q)+N\log B,\qquad X=(2\cdot10^6\varphi(q)U)^2.
> ```
>
> Assume (E). For each reduced class $`a`$, the integer $`m_a`$ of ([eq:m]), with $`v(g)=\sum_i c_i|\mathop{\mathrm{Fix}}_{X_i}(g)|`$, is zero exactly when $`v(p)=0`$ for every $`p\nmid Bq`$ in that class. If $`m_a\gt 0`$, then for every $`x\ge X`$,
>
> ```math
> \#\lbrace x/2\lt p\lt x:p\nmid Bq,\ p\equiv a\pmod q,\ v(p)\ne0\rbrace
>  \ \ge\ \frac{m_a x}{8\varphi(q)M_0^2\log x},
> ```
>
> where $`M_0`$ is any positive bound for $`|v(g)|`$ (one may use $`M_0=N`$). Moreover the integer $`m_a`$ can be recovered exactly by rounding the normalized smoothed prime sum in ([eq:rounding]) below.

**Corollary** (Bounded-degree identities) · `cor:poly`

> Let $`P(t_1,\ldots,t_r)=\sum_\alpha b_\alpha t^\alpha`$ be a nonzero integral polynomial, and $`F_i`$ totally real or CM fields. Write $`d_i=d_{F_i}`$, $`D_i=D_{F_i}`$. Define
>
> ```math
> n_\alpha=\prod_i d_i^{\alpha_i},\quad
>  N_P=\sum_\alpha |b_\alpha|n_\alpha,\quad
>  L_P=\sum_\alpha |b_\alpha|n_\alpha\sum_i\frac{\alpha_i\log D_i}{d_i}.
> ```
>
> Let $`B`$ contain the primes dividing $`\prod_i D_i`$. Use the cutoff in ([eq:generalU]) with $`N=N_P,L=L_P`$. For each reduced residue class, the equality $`P(a_{F_1}(p),\ldots,a_{F_r}(p))=0`$ holds at every good prime if and only if it holds at every good prime up to that cutoff in the class. If false, it fails at many primes in every subsequent dyadic interval. For fixed degree of $`P`$, and coefficients of polynomially bounded total absolute value, this is a polynomial bound in the degrees, log discriminants, number of monomials and numerical modulus. For arbitrary binary coefficients it can be pseudopolynomial in their magnitudes.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 1 remark.</sub>

## prime_polynomial_cubes

**Growing-dimensional polynomial Hilbert cubes of completely split primes in short intervals — A power-saving recurrence transfer from pairs to proper cubes** — [`prime_cubes.tex`](prime_polynomial_cubes/prime_cubes.tex)

Packet notes: [`README.md`](prime_polynomial_cubes/README.md).

**Theorem** (Splitting-prime cubes in every short interval) · `thm:split`

> Let $`K/\mathbb Q`$ be a fixed finite Galois extension that is totally real or CM. Let $`h`$ be as above. Assume Inputs P and Z below. There is a constant $`\lambda_h\geq2`$ such that for any fixed $`0\lt \theta\lt 1`$, all sufficiently large integers $`X`$ admit distinct primes $`p_1,\ldots,p_r`$ with $`d_i=h(p_i)\gt 0`$, where
>
> ```math
> r=\left\lfloor\frac{\theta\log\log X}{\log\lambda_h}\right\rfloor,
> ```
>
> with the following properties. Put $`H=\lceil\sqrt X(\log X)^3\rceil`$. There is a set $`B`$ of at least $`X^{1/2-o(1)}`$ integers such that:
>
> **1\.** For every $`b\in B`$, the $`2^r`$ integers in $`b+\mathcal S_r`$ are distinct primes in $`(X,X+H]`$, all completely split in $`K`$.
>
> **2\.** The cubes $`b+\mathcal S_r`$, $`b\in B`$, are pairwise disjoint.
>
> **3\.** The diameter of each cube is at most
>
> ```math
> \exp\bigl(O_{K,h,\theta}((\log X)^\theta\log\log X)\bigr).
> ```
>
> For each fixed $`r`$, the same conclusion holds with diameter $`(\log X)^{O_{K,h,r}(1)}`$ and at least $`H/(\log X)^{O_{K,h,r}(1)}`$ disjoint translates. All implicit constants and the large-$`X`$ threshold may depend on the displayed fixed parameters.

**Corollary** (Simultaneous congruences) · `cor:cong`

> For any fixed integer $`M\geq1`$ and $`h(T)=(T-1)^k`$, Theorem [thm:split] can additionally require that every vertex prime be $`1\pmod{M^k}`$ and every direction prime $`p_i`$ be $`1\pmod M`$.

**Theorem** (Quantitative proper-cube transfer) · `thm:transfer`

> Suppose [eq:assumptions] holds. Define
>
> ```math
> \begin{aligned}
> \lambda&=1+a/c,\quad b_0=\log(4B_0)+a\log2+(a/c)\log(8C),\quad q_0=(a/c)\log3,\\
>  K_0&=\frac{b_0}{\lambda-1}+\frac{q_0}{(\lambda-1)^2},\\
>  K_1&=K_0+\log(8C)+\frac{\log3}{\lambda-1}+c\log2.
> \end{aligned}
> ```
>
> Let $`A\subseteq[1,N]`$ have density $`\delta\gt 0`$, and set $`V=\log(1/\delta)+K_1`$. For every integer $`r\geq1`$ such that
>
> ```math
> \lambda^{r-1}V\leq c\log N,
> ```
>
> there are $`d_1,\ldots,d_r\in D`$ giving a proper cube and a set $`T\subseteq[1,N]`$ of common bases with
>
> ```math
> \begin{aligned}
> \lvert T\rvert&\geq N\exp\bigl(-\lambda^r(\log(1/\delta)+K_0)\bigr),\\
>  d_i&\leq \exp(\lambda^{i-1}V/c)\qquad(1\leq i\leq r),\\
>  t+\mathcal S_r&\subseteq A\qquad(t\in T).
> \end{aligned}
> ```
>
> The diameter is at most $`r\exp(\lambda^{r-1}V/c)`$, and at least $`\lvert T\rvert/3^r`$ of the translates may be chosen pairwise disjoint.

**Corollary** (Polynomially sparse sets still contain cubes) · `cor:sparse`

> Under [eq:assumptions], fix $`r\geq1`$ and $`0\lt \eta\lt c/\lambda^{r-1}`$. For all sufficiently large $`N`$, every $`A\subseteq[1,N]`$ with $`\lvert A\rvert\geq N^{1-\eta}`$ contains a proper $`r`$\-cube with all directions in $`D`$. In particular every coloring of $`[1,N]`$ with at most $`\lfloor N^\eta\rfloor`$ colors has a monochromatic such cube. For any $`s\gt 1-c/\lambda^{r-1}`$, every set $`A\subseteq\mathbb N`$ for which $`\sum_{n\in A}n^{-s}=\infty`$ contains such a cube.

**Proposition** · `prop:polynomial`

> Assume Input P. For a prime-intersective polynomial $`h`$ as above, the set
>
> ```math
> D_h=\lbrace h(p):p\in\mathbb P,\ h(p)\gt 0\rbrace
> ```
>
> satisfies [eq:assumptions] with $`a=1/k`$ and some $`0\lt c\leq1/k`$. In particular, Theorem [thm:transfer] and Corollary [cor:sparse] apply with $`\lambda_h=1+1/(kc)\geq2`$.

<sub>Also in `prime_cubes.tex`, not listed: 2 lemmas.</sub>

## prime_progressions_research

**Prime progressions whose common difference generates every residue group — Uniform multiplicative orders for growing families of rational numbers** — [`paper.tex`](prime_progressions_research/paper.tex)

Packet notes: [`README.md`](prime_progressions_research/README.md).

**Theorem** (Prime progressions with a common primitive-root step) · `thm:progressions`

> For each fixed integer $`k\ge2`$, there are positive constants $`\eta_k,C_k,A_k,x_k`$ such that every real $`x\ge x_k`$ admits at least $`\eta_k x/(\log x)^2`$ arithmetic progressions
>
> ```math
> p_0,p_0+d,\ldots,p_0+(k-1)d
> ```
>
> with pairwise disjoint sets of terms, satisfying all of the following:
>
> **1\.** Every term is a prime in $`(x,2x)`$ congruent to $`3`$ modulo $`8`$.
>
> **2\.** $`d\gt 0`$ and $`\mathop{\mathrm{ord}}_{p_i}(d)=p_i-1`$ for every term $`p_i`$.
>
> **3\.** Their diameters obey
>
> ```math
> (k-1)d\le \exp\!\left(C_k(\log\log x)^{A_k}\right)=x^{o(1)}.
> ```
>
> **4\.** For any two different terms $`p_i,p_j`$,
>
> ```math
> \left(\frac{\mathop{\mathrm{ord}}_{p_i}(p_j)}{p_i-1},
>        \frac{\mathop{\mathrm{ord}}_{p_j}(p_i)}{p_j-1}\right)
>  \in\left\lbrace \left(1,\frac12\right),
>              \left(\frac12,1\right)\right\rbrace .
> ```
>
> The constants depend on $`k`$, which is fixed before $`x`$ tends to infinity.

**Theorem** (A growing family with only the quadratic obstruction) · `thm:uniform`

> There are absolute constants $`c\gt 0`$ and $`x_0`$ such that for every real $`x\ge x_0`$ there is a set $`\mathcal G_x`$ of at least $`c x/L^2`$ primes in $`(x,2x)`$ with the following properties. Each $`p\in\mathcal G_x`$ is $`3`$ modulo $`8`$; put $`m_p=(p-1)/2`$. Then:
>
> **1\.** For every two distinct integers $`1\le a,b\le H`$,
>
> ```math
> \mathop{\mathrm{ord}}_p(a/b)=
>  \begin{cases}
>  m_p,&\left(\frac{ab}{p}\right)=1,\\
>  2m_p,&\left(\frac{ab}{p}\right)=-1.
>  \end{cases}
> ```
>
> **2\.** For every integer $`a`$ with $`2\le |a|\le B`$,
>
> ```math
> \mathop{\mathrm{ord}}_p(a)=
>  \begin{cases}
>  m_p,&\left(\frac{a}{p}\right)=1,\\
>  2m_p,&\left(\frac{a}{p}\right)=-1.
>  \end{cases}
> ```
>
> The rational conclusion also holds for $`-a/b`$ when $`a\ne b`$, with its own quadratic character. The excluded rationals $`1`$ and $`-1`$ have their usual exceptional orders.

*Proof uses an imported input. Proved from accepted repository inputs R029 and R159 (zero-free region, smoothed estimate); ends "This proves all parts".*

**Corollary** (Exact classification of all power-map collisions) · `cor:powers`

> For $`p\in\mathcal G_x`$, $`m=(p-1)/2`$, and every integer exponent $`j`$, the map $`F_j:\lbrace 1,\ldots,H\rbrace \to\mathbb F_p^\times`$, $`F_j(a)=a^j`$, satisfies
>
> | Condition on $`j`$ | Complete description of $`F_j`$ |
> | --- | --- |
> | $`m\nmid j`$ | Injective |
> | $`j\equiv m\pmod{2m}`$ | $`F_j(a)=\left(\frac{a}{p}\right)`$ |
> | $`j\equiv0\pmod{2m}`$ | $`F_j(a)=1`$ |
>
> In particular, $`1^j,2^j,\ldots,H^j`$ are pairwise distinct modulo $`p`$ simultaneously for every $`1\le j\lt (p-1)/2`$. For $`H\ge4`$, the first positive exponent with a collision is exactly $`(p-1)/2`$.

**Corollary** (Every pair gives a generator of the square subgroup) · `cor:squares`

> For $`p\in\mathcal G_x`$, every ratio of two distinct members of $`\lbrace 1^2,2^2,\ldots,H^2\rbrace`$ generates the full group $`(\mathbb F_p^\times)^2`$ of quadratic residues.

**Corollary** (A directed cycle in every three consecutive terms) · `cor:cycle`

> In any progression supplied by Theorem [thm:progressions], three consecutive terms $`a,a+d,a+2d`$ satisfy
>
> ```math
> \mathop{\mathrm{ord}}_a(a+d)=a-1,\quad
>  \mathop{\mathrm{ord}}_{a+d}(a+2d)=a+d-1,\quad
>  \mathop{\mathrm{ord}}_{a+2d}(a)=a+2d-1.
> ```
>
> Every reverse order is half the corresponding maximum.

<sub>Also in `paper.tex`, not listed: 5 lemmas, 3 remarks.</sub>

## prime_splitting_gumbel_research

**A Gumbel law for collecting all simultaneous prime-splitting patterns — An explicit squarefree-discriminant family of totally real quartic fields** — [`prime_splitting.tex`](prime_splitting_gumbel_research/prime_splitting.tex)

Packet notes: [`README.md`](prime_splitting_gumbel_research/README.md).

**Theorem** (Arithmetic sampling and limiting local law) · `th:local`

> Under (SF) and (TR), the following hold.
>
> **1\.** $`|S_T|\sim cT`$ for an explicit $`c\gt 0`$. Every $`K_n`$ for $`n\in S_T`$ is a totally real quartic $`S_4`$\-field with ring of integers $`\mathbb Z[X]/(f_n)`$ and discriminant $`F(n)`$. Distinct parameters give nonisomorphic fields. Moreover $`|\mathcal U_{r,T}|=|S_T|^r+O_r(|S_T|^{r-1})`$, and for each independent tuple the compositum $`N=N_{n_1}\cdots N_{n_r}`$ is totally real with $`\mathop{\mathrm{Gal}}(N/\mathbb Q)\cong S_4^r`$.
>
> **2\.** Define
>
> ```math
> \begin{aligned}
> \rho_p&=\#\lbrace a\bmod p^2:F(a)\equiv0\pmod{p^2}\rbrace ,\\
> B_{p,C}&=\#\lbrace a\bmod p:F(a)\not\equiv0\pmod p,\ f_a\bmod p\text{ has type }C\rbrace ,\\
> q_{p,C}&=\frac{p B_{p,C}}{p^2-\rho_p},\qquad
> q_{p,*}=1-\sum_{C\in\mathcal C}q_{p,C}.
> \end{aligned}
> ```
>
> Here $`*`$ denotes ramification. In the limit $`T\to\infty`$, every fixed finite collection of splitting labels is independent across primes and coordinates, with probabilities $`q_{p,C}`$ or $`q_{p,*}`$. For large $`p`$,
>
> ```math
> q_{p,C}=w_C+O(p^{-1/2})\quad(C\in\mathcal C).
> ```
>
> **3\.** In the independent limiting model, put $`q_{p,\mathbf c}=\prod_i q_{p,c_i}`$. Denote the resulting completion prime and index by $`M_r`$ and $`J_r=\pi(M_r)`$. The joint law of all least primes $`L_{\mathbf c}`$ converges to that model, with convergence of every fixed mixed polynomial moment. In fact, for fixed $`r`$, every $`a\gt 0`$, and $`0\lt \theta\lt 1/2`$,
>
> ```math
> \mathbb E e^{a M_{r,T}^{\theta}}\longrightarrow\mathbb E e^{a M_r^{\theta}}\lt \infty.
> ```
>
> Explicitly, for $`k\ge 0`$,
>
> ```math
> \mathbb P(J_r\le k)=\sum_{A\subseteq\mathcal C^r}(-1)^{|A|}\prod_{j=1}^k\left(1-\sum_{\mathbf c\in A}q_{p_j,\mathbf c}\right).
> ```

**Theorem** (Extreme-value law) · `th:gumbel`

> Under the same inputs, put $`b_r=24^r/3`$. For each real $`x`$,
>
> ```math
> \lim_{r\to\infty}\lim_{T\to\infty}\mathbb P(J_{r,T}/b_r-\log r\le x)=e^{-e^{-x}}.
> ```
>
> For every nonnegative integer $`m`$, the iterated $`m`$th moments of the normalized variable converge to those of a standard Gumbel variable. In particular,
>
> ```math
> \begin{aligned}
> \lim_{T\to\infty}\mathbb E J_{r,T}&=b_r(\log r+\gamma+o(1)),\\
> \lim_{T\to\infty}\mathop{\mathrm{Var}}(J_{r,T})&=b_r^2(\pi^2/6+o(1)),
> \end{aligned}
> ```
>
> where $`o(1)`$ is as $`r\to\infty`$. In iterated probability,
>
> ```math
> \frac{M_{r,T}}{(24^r/3)\,r\log 24\,\log r}\longrightarrow 1.
> ```

*Proof uses an imported input. Proved under imported (SF) squarefree-values theorem and (TR) totally real ERH; coupon-collector sections prove the law.*

**Corollary**

> For every $`n`$ of squarefree $`F(n)`$, the real quadratic field $`\mathbb Q(\sqrt{F(n)})`$ admits an everywhere unramified Galois extension of group $`A_4`$. There are $`\gg X^{1/4}`$ distinct such real quadratic discriminants at most $`X`$ in the displayed family. For every fixed $`r`$ and every prescribed finite collection of admissible prime/coordinate labels, tuples satisfying those labels and having group $`S_4^r`$ occur with the positive product density whenever each individual required label has positive local probability.

<sub>Also in `prime_splitting.tex`, not listed: 6 lemmas.</sub>
