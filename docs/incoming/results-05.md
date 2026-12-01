# Incoming results, part 5 of 7

Theorem, proposition and corollary statements from the packets `projection_dimension_research` to `sextic-prime-densities`. [`README.md`](README.md) explains how they were extracted and what the proof notes mean.

## projection_dimension_research

**Countable projection-dimension spectra and arithmetic singularity of Cantor convolutions** — [`projection_spectrum.tex`](projection_dimension_research/projection_spectrum.tex)

Packet notes: [`README.md`](projection_dimension_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported one-dimensional theorem, family 148) `thm:import`.

**Theorem** (Countable spectrum and exact incidence strata) · `thm:spectrum`

> With the above notation:
>
> **(i)** For every $`v\in S^{d-1}`$,
>
> ```math
> \mathop{\mathrm{dim}}_{\mathrm H}\nu_v=\min\left(1,\frac{1}{\chi}\inf_{n\ge1}\frac{H(R_n,v\cdot A_n)}n\right).
> ```
>
> **(ii)** The sets $`\mathscr S_W`$ partition $`S^{d-1}`$, are countably many, and each is residual and of full surface measure in its own sphere $`S^{d-1}\cap W^\perp`$. The value of $`\mathop{\mathrm{dim}}_{\mathrm H}\nu_v`$ is constant on each stratum. Consequently *the spectrum of all one-dimensional projection dimensions is countable*, even if exceptional directions themselves are uncountable.
>
> **(iii)** If $`W_1\subseteq W_2`$, the value on $`\mathscr S_{W_2}`$ is no greater than that on $`\mathscr S_{W_1}`$. The generic value on $`\mathscr S_{\lbrace 0\rbrace }`$ is
>
> ```math
> D_*=\min(1,\mathop{\mathrm{dim}}_{\mathrm H}\mu).
> ```
>
> **(iv)** For every real $`0\lt t\le D_*`$, the strict sublevel set
>
> ```math
> \lbrace v\in S^{d-1}:\mathop{\mathrm{dim}}_{\mathrm H}\nu_v\lt t\rbrace
> ```
>
> is *exactly* a countable union of intersections of the sphere with proper real linear subspaces. Each subspace has a finite certificate consisting of equal-contraction affine-map collisions and an entropy inequality at a single word length. In particular the strict dimension-drop locus ($`t=D_*`$) has this form. In the plane it is at most countable; in arbitrary dimension $`d\ge2`$ it has Hausdorff dimension at most $`d-2`$ (if nonempty).

*Proof uses an imported input. Proofs of (i)-(iv) given but rest on imported entropy-rate dimension theorem (OpenAI family 148).*

**Corollary** (Simultaneous and analytic-curve projection theorem) · `cor:simultaneous`

> For any countable family of finite scalar-homothetic self-similar measures in a fixed $`\mathbb R^d`$, there is a single residual full-surface-measure set of directions on which every measure has its maximal possible projection dimension. For $`d=2`$ the complement is countable. If $`\gamma:J\to S^{d-1}`$ is a real-analytic direction curve on an open interval $`J`$ whose image is not contained in any linear hyperplane through zero, then, for all but countably many $`s\in J`$, every member of the family has maximal projection dimension at $`\gamma(s)`$.

**Proposition** (Transcendental exceptional slopes) · `prop:trans`

> **(i)** $`\mathop{\mathrm{dim}}_{\mathrm H}\eta_t=1`$ for every $`t\notin\mathbb Q(r)`$, including every algebraic irrational $`t`$.
>
> **(ii)** $`\mathop{\mathrm{dim}}_{\mathrm H}\eta_t=1`$ for every rational $`t\notin\lbrace -1,0,1\rbrace`$.
>
> **(iii)** For every integer $`k\ge0`$,
>
> ```math
> \mathop{\mathrm{dim}}_{\mathrm H}\eta_{r^k}=\frac{3\log2}{2\log(1/r)}\lt 1.
> ```
>
> In particular the exceptional slope set contains infinitely many transcendental numbers ($`k\ge1`$). The dimension at zero is $`\log2/\log(1/r)`$.

**Theorem** (Arithmetic dimension, Fourier, and category dichotomy) · `thm:arith`

> Assume [eq:bm]. For every direction $`v`$ the following are equivalent:
>
> **(a)** $`v`$ is rational-projective;
>
> **(b)** $`\mathop{\mathrm{dim}}_{\mathrm H}\nu_v\lt 1`$;
>
> **(c)** $`\nu_v`$ is not Rajchman.
>
> In these cases $`\nu_v`$ is singular. All other directions have dimension exactly one and are Rajchman. For surface-almost every direction, $`\nu_v`$ has an $`L^2`$ density. Nevertheless a residual subset of directions has all of the following properties simultaneously: $`\nu_v`$ is singular, exact-dimensional of dimension one, and Rajchman. Moreover, for any prescribed countable family of positive functions $`\rho_j(T)\to0`$ as $`T\to\infty`$, this residual subset can be chosen so that
>
> ```math
> \limsup_{T\to\infty}\frac{|\widehat\nu_v(T)|}{\rho_j(T)}=\infty\qquad\text{for every }j.
> ```
>
> The countable family may include every inverse power $`T^{-1/k}`$, so the residual singular measures can have no positive power-law Fourier decay.

*Proof uses an imported input. Dimension half uses imported family 148 entropy formula; Fourier and category parts proved here.*

**Proposition** (Explicit Fourier-to-dimension gap) · `prop:gap`

> For any nonzero integer vector $`a`$, and any positive integer $`N`$ with $`2\pi b^{-N}\le\delta_a/2`$,
>
> ```math
> \mathop{\mathrm{dim}}_{\mathrm H}\nu_a\le 1-\frac{\delta_a^2}{8N\log b}\lt 1.
> ```

**Proposition** (Computable rational projection dimensions) · `prop:compute`

> For a nonzero integer vector $`a`$, put
>
> ```math
> R=(m-1)\sum_i|a_i|,\qquad K=2+\left\lfloor\frac{R}{b-1}\right\rfloor,
>  \qquad H_n(a)=H(S_n(a)).
> ```
>
> For every $`n\ge1`$ one has
>
> ```math
> \max\left(0,\frac{H_n(a)-\log K}{n\log b}\right)
>  \le\mathop{\mathrm{dim}}_{\mathrm H}\nu_a\le \min\left(1,\frac{H_n(a)}{n\log b}\right).
> ```
>
> The interval has width at most $`\log K/(n\log b)`$. Every term is computable to arbitrary precision from exact integer convolution counts. This is an effective approximation, not a claim of polynomial time in $`n`$ or in the binary length of $`a`$.

**Theorem** (Effective singular, full-dimensional slopes) · `thm:effective`

> Under [eq:bm], in the planar chart $`\nu_t=\mathop{\mathrm{Law}}(X_1+tX_2)`$, let $`J`$ be any nonempty open interval with rational endpoints and let $`\rho:[1,\infty)\to(0,\infty)`$ be a positive gauge tending to zero, whose values at positive integers are uniformly computable reals. There exists a computable Liouville number $`t\in J`$ such that $`\nu_t`$ is singular, exact-dimensional of dimension one, Rajchman, and
>
> ```math
> \limsup_{T\to\infty}|\widehat\nu_t(T)|/\rho(T)=\infty.
> ```
>
> The construction is a terminating algorithm for each finite precision, with no useful complexity bound asserted.

Stated in the paper but not proved there:

**Theorem** (Imported one-dimensional theorem, family 148) · `thm:import`

> Let $`f_i(x)=r_i x+t_i`$, where $`0\lt |r_i|\lt 1`$, with probabilities $`p_i\gt 0`$ summing to one. Let $`G_n=f_{I_1}\circ\cdots\circ f_{I_n}`$, where the $`I_j`$ are independent with distribution $`(p_i)`$. Entropy is computed on the actual composed affine maps (coincident maps are merged). If $`\nu`$ is the self-similar law, then
>
> ```math
> \mathop{\mathrm{dim}}_{\mathrm H}\nu=\min\left(1,\frac{h}{\chi}\right),\quad
>  h=\inf_{n\ge1}\frac{H(G_n)}n,\quad
>  \chi=-\sum_i p_i\log |r_i|.
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `projection_spectrum.tex`, not listed: 2 lemmas, 2 remarks.</sub>

## proveit_flat_square_and_companion_theorems

**Convex geometry** — [`ellipsoid/harmonic_ellipsoid.tex`](proveit_flat_square_and_companion_theorems/ellipsoid/harmonic_ellipsoid.tex)

**A flat square that escapes every Hilbert–Schmidt ellipsoid** — [`plane/flat_square.tex`](proveit_flat_square_and_companion_theorems/plane/flat_square.tex)

**One list of rational squares with every infinite compact zero-dimensional accumulation space** — [`squares/universal_square_packings.tex`](proveit_flat_square_and_companion_theorems/squares/universal_square_packings.tex)

Packet notes: [`READ_ME.txt`](proveit_flat_square_and_companion_theorems/READ_ME.txt).

### `ellipsoid/harmonic_ellipsoid.tex`

**Theorem** (Weighted coordinate spans) · `th:main`

> Every curve of length $`L`$ in $`\mathbb R^d`$ has an ordered orthonormal frame $`u_1,\ldots,u_d`$ satisfying
>
> ```math
> \sum_{j=1}^d j^2 w(u_j)^2\le L^2.
> ```
>
> Consequently a single translation and proper rotation put it inside
>
> ```math
> E_d(L)=\biggl\lbrace x:\sum_{j=1}^d (2j x_j)^2\le L^2\biggr\rbrace .
> ```

**Corollary** · `cor:width`

> With $`n=d+1`$,
>
> ```math
> \frac1d\sqrt{\frac{n}{2\lfloor n^2/4\rfloor}}\ \le\ T_d\ \le\
>           \sqrt{\frac{6}{d(d+1)(2d+1)}} .
> ```

**Theorem** · `th:vol`

> ```math
> \kappa_d\,d^{-d/2}(d+1)^{-(d+1)/2}\ \le\ U_d\ \le\
>        \frac{\kappa_d}{2^d d!}.
> ```
>
> The $`d`$th root of the ratio of the upper bound to the lower bound tends to $`e/2`$.

**Theorem** · `th:hilb`

> The compact set $`D((1/(2j))_j)`$ contains an isometric copy of every curve of length at most one in a real Hilbert space. More generally, some finite dilation of $`D(a)`$ has this property if and only if $`\inf_{j\ge1} j a_j\gt 0`$.

<sub>Also in `ellipsoid/harmonic_ellipsoid.tex`, not listed: 1 lemma.</sub>

### `plane/flat_square.tex`

**Theorem** · `main`

> For every $`\varepsilon\gt 0`$ there is a $`C^1`$ embedding $`G:Q\to\mathbb R^2\oplus\ell^2`$ such that
>
> **(i)** $`\|G-\iota\|_{C^1}\lt \varepsilon`$, where $`\iota(x)=(x,0)`$,
>
> **(ii)** $`\langle DG(x)v,DG(x)w\rangle=\langle v,w\rangle`$ everywhere,
>
> **(iii)** for every Hilbert–Schmidt ellipsoid $`E`$, $`|G^{-1}(E)|=0`$.
>
> In particular, countably many such ellipsoids cannot cover the image. On the embedded surface, Riemannian area is exactly area in the parameter square.

**Theorem** · `exact`

> The least enclosing cost is $`\mathcal E_2(F_b(Q))=\sqrt2\sum_{k\in I} b_k`$ in the extended nonnegative reals. If the sum diverges, then $`F_b^{-1}(E)`$ has measure zero for every translated Hilbert–Schmidt ellipsoid $`E`$.

**Theorem** · `rate`

> For all $`m\geq1`$,
>
> ```math
> M_1(m)=\tfrac12,\qquad
>  M_2(m)\asymp\sqrt{\log(2+m)},\qquad
>  M_p(m)\asymp_p m^{1/2-1/p}\quad (p\geq3).
> ```

**Proposition** · `dini`

> Let $`f:Q\to H`$ be $`C^1`$ and suppose the modulus of continuity $`\omega`$ of $`Df`$ satisfies $`\int_0^1\omega(t)\,\mathrm d t/t\lt \infty`$. Then $`\mathcal E_2(f(Q))\lt \infty`$. In particular every $`C^{1,\alpha}`$ square, $`\alpha\gt 0`$, lies in some Hilbert–Schmidt ellipsoid.

### `squares/universal_square_packings.tex`

**Theorem** · `univ`

> For every infinite compact metrizable zero-dimensional space $`X`$, the unit square admits a packing by the stock [stock], with all vertices rational and disjoint tile interiors. The uncovered set equals the tile accumulation set and is homeomorphic to $`X`$. Its area is zero.

**Theorem**

> A packing using the stock [stock] has a Cantor uncovered set $`K`$ carrying a probability measure $`\mu`$ and constants $`c,C\gt 0`$ with
>
> ```math
> c h(r)\le\mu(B(x,r))\le C h(r)
>  \qquad(x\in K,\ 0\lt r\le1/2).
> ```
>
> In particular $`0\lt \mathcal H^{h}(K)\lt \infty`$, and the minimum number of radius-$`r`$ balls covering $`K`$ is of order $`\log(1/r)`$ as $`r\downarrow0`$.

**Theorem**

> For $`0\lt r\le1/2`$,
>
> ```math
> N_E(r)=O_R\big((1+\log(1/r))^{d-1}\big).
> ```
>
> In particular $`E`$ has upper box dimension zero whenever it is nonempty.

<sub>Also in `squares/universal_square_packings.tex`, not listed: 1 lemma.</sub>

## quadratic_preimage_trees

**How often does a prime see a prescribed quadratic preimage tree?** — [`arboreal.tex`](quadratic_preimage_trees/arboreal.tex)

Packet notes: [`README.txt`](quadratic_preimage_trees/README.txt).

**Theorem** (Orbit-prime sparsity) · `thm:primes`

> Assume the totally real zeta input specified below. Put $`f(x)=x^2-3`$ and fix $`a\in\mathbb Z`$. Let $`\mathcal P_a`$ consist of primes dividing at least one nonzero $`f^{\circ j}(a)`$, $`j\ge0`$. Then, for $`X,Y\ge3`$,
>
> ```math
> \#\lbrace p\le X:p\in\mathcal P_a\rbrace \ll_a \frac{X}{(\log X)^{3/2}},
>  \qquad
>  \sum_{\substack{p\gt Y\\p\in\mathcal P_a}}\frac1p\ll_a\frac1{\sqrt{\log Y}} .
> ```
>
> The positive integers coprime to every nonzero orbit term have natural density $`\prod_{p\in\mathcal P_a}(1-1/p)\gt 0`$.

**Theorem** (Sharp law for complete trees) · `thm:main`

> Assume the totally real zeta input. For $`c=3`$,
>
> ```math
> d_{\mathrm{TV}}(\nu_X,\mu)\asymp (\log X)^{-1/2}.
> ```
>
> More generally let $`G_c`$ be the Galois image acting on the infinite binary tree of algebraic preimages of $`0`$, and suppose it has finite index in $`\mathop{\mathrm{Aut}}(\mathbb T)`$. Let $`\mu_{G_c}`$ be the law of the subtree fixed vertex by vertex by a Haar-random element of $`G_c`$. Then
>
> ```math
> d_{\mathrm{TV}}(\nu_X,\mu_{G_c})\asymp_c (\log X)^{-1/2}.
> ```
>
> Both conclusions concern the entire tree, with no cutoff in its height. The upper estimate for orbit primes in Theorem [thm:primes], including its two consequences, holds for every such $`c`$, with constants also depending on $`c`$.

**Proposition** (One uniform estimate per plane shape) · `prop:one`

> Assume the totally real zeta input. For any integer $`c\ge3`$, any full finite plane tree $`T`$ with $`m`$ splits, and $`X\ge3`$,
>
> ```math
> \left|\sum_{p\le X} w_T(\mathcal T_p)
>    -\pi(X)\,\mathbb E_{\mu_{G_c}}w_T\right|
>  \ll_c (m+1)\sqrt X\log^2(2X)+2^m .
> ```
>
> The constant is independent of the shape and $`m`$. This estimate holds for arbitrary arboreal image $`G_c`$.

**Corollary** (Root counts at growing depth) · `cor:root`

> If $`n=n(X)\to\infty`$ and $`n=o(\sqrt{\log X})`$, then, under the assumptions of Theorem [thm:main],
>
> ```math
> \mathbb P_{p\le X}(Z_n\gt 0)\sim \frac{2\rho}{n},\qquad
>  \mathcal L_{p\le X}\!\left(\frac{2 Z_n}{n}\,\mid\, Z_n\gt 0\right)
>   \ \Longrightarrow\ \mathrm{Exp}(1).
> ```
>
> The exponential law here has mean one. Uniformly for every integer $`n\ge1`$, $`\mathbb P_{p\le X}(Z_n\gt 0)\ll_c 1/n+1/\sqrt{\log X}`$.

**Theorem** (Simultaneous orbit avoidance) · `thm:simul`

> Suppose $`c\ge3`$ has finite-index image and assume the totally real zeta input. For every fixed $`C\gt 0`$,
>
> ```math
> P_c\left(X,Xe^{-C\sqrt{\log X}}\right)
>  \ll_{c,C} \frac{X}{(\log X)^{3/2}} .
> ```
>
> More generally, fix $`\delta\gt 0`$. The set of primes $`p\ge 3`$ that divide any nonzero orbit term from a seed in
>
> ```math
> |a|\le p\exp\!\left[-(\log\log p)^{1+\delta}\right]
> ```
>
> has convergent reciprocal sum.

**Theorem** (Least realizing primes) · `thm:least`

> Every such tree occurs. For each $`\varepsilon\gt 0`$, all sufficiently large $`m`$ satisfy
>
> ```math
> L_c(m)\le(16+\varepsilon)^m,\qquad
>  \gamma\le \liminf_{m\to\infty}L_c(m)^{1/m}
>     \le \limsup_{m\to\infty} L_c(m)^{1/m}\le16.
> ```
>
> Here $`\gamma=2.48325\ldots`$ is the exponential growth constant for unordered full binary trees.

<sub>Also in `arboreal.tex`, not listed: 1 lemma.</sub>

## quantile_product_research

**A Truly Subcubic Index for Exact Weighted Quantiles of Pairwise Matrix Sums** — [`quantile_product.tex`](quantile_product_research/quantile_product.tex)

Packet notes: [`README.md`](quantile_product_research/README.md).

**Theorem** (Index for weighted sum distributions) · `thm:main`

> Under the selected-entry data-structure premise in Section [sec:premise], set
>
> ```math
> \delta=\frac7{3000},\qquad \beta=\frac{479}{18000}.
> ```
>
> There is a randomized preprocessing algorithm taking $`\widetilde O(n^{3-\delta})`$ worst-case time and space. After preprocessing, a deterministic query algorithm answers interval masses and weighted selections exactly for every input and every preprocessing tape. With probability at least $`1-n^{-12}`$, simultaneously all queries take $`\widetilde O(n^{1-\delta})`$ time; on the complementary event every query still takes $`\widetilde O(n)`$ time. Consequently any sequence of $`Q`$ queries, even adaptive to the index, takes total expected time
>
> ```math
> \widetilde O\bigl(n^{3-\delta}+Qn^{1-\delta}\bigr).
> ```
>
> The same total bound holds with the stated high probability. The guarantee is for each fixed input, not for a single random family working for all possible real inputs.

*Proof uses an imported input. Sections 3–6, combining Lemmas lem:prob, lem:local, lem:prefix, lem:prune; uses the imported selected-entry premise (Alman–Vassilevska Williams, Corollary 26).*

**Corollary** (Batched quantile product) · `cor:batch`

> Given a rank matrix $`R_{ij}`$ (one admissible rank for each pair) and/or a pair of threshold matrices, all $`n^2`$ requested quantiles and interval masses can be computed in $`\widetilde O(n^{3-7/3000})`$ expected time, with the same simultaneous high-probability bound. The same is true for any polylogarithmic number of queries per pair. The unweighted median-plus product is a special case, as is exact weighted all-pairs negative-triangle counting in a complete tripartite graph with real weights and factored integer masses.

*Proof uses an imported input. Immediate from Theorem thm:main, which uses the imported selected-entry premise.*

**Proposition** (Tradeoff) · `prop:trade`

> More generally, for any fixed $`437/1000\lt \theta\lt 1/2`$, taking $`D=\lfloor n^{1/18}\rfloor`$ and $`d=\lfloor D^\theta\rfloor`$ gives
>
> ```math
> P=\widetilde O\left(n^{3-\min(0.063,1-2\theta)/18}\right),\qquad
>  T=\widetilde O\left(n^{1-(\theta-0.437)/18}\right).
> ```
>
> In this construction $`\theta=0.479`$ maximizes the common saving for $`n^2`$ queries.

**Corollary** (Long-integer bit-cost bound) · `cor:bit`

> Suppose the input values and queried real thresholds are signed integers of at most $`L`$ bits. In a random-access bit-cost model (with address overhead charged), the index has worst-case preprocessing bit cost
>
> ```math
> \widetilde O(n^{3-\delta}+Ln^{2+\beta})
> ```
>
> and exact queries have expected bit cost $`\widetilde O(n^{1-\delta}+Ln^{1-\beta})`$. Here polylogarithmic factors may depend on $`n+L`$. Thus for one query per pair the total expected bit cost is
>
> ```math
> \widetilde O(n^{3-\delta}+Ln^{3-\beta}).
> ```
>
> These claims are not a multitape Turing-machine bound.

**Corollary** (Exact interval-conditioned sampling)

> Given $`(i,j)`$ and a real interval of positive mass, sample a middle index with probability exactly proportional to $`w_{ij}(k)`$ among the keys whose values belong to that interval. This takes $`\widetilde O(n^{1-\delta})`$ expected time per sample after the same preprocessing.

<sub>Also in `quantile_product.tex`, not listed: 5 lemmas.</sub>

## quantum_decorrelation_2026-11-28

**The exact copy cost of erasing quantum correlations — A sharp minimax theorem and the finite-time profile of random recombination** — [`paper.tex`](quantum_decorrelation_2026-11-28/paper.tex)

Packet notes: [`README.txt`](quantum_decorrelation_2026-11-28/README.txt).

**Theorem** (Exact minimax copy cost) · `thm:minimax`

> For every $`n\ge2`$, every integer $`m\ge1`$, and every choice of fixed local dimensions at least two,
>
> ```math
> \boxed{\displaystyle
>  \inf_{\Phi\in\mathfrak C_m}\;
>  \sup_{\rho:\mathop{\mathrm{TC}}(\rho)\gt 0}
>  \frac{\mathop{\mathrm{TC}}\bigl(\Phi(\rho^{\otimes m})\bigr)}{\mathop{\mathrm{TC}}(\rho)}
>  =\frac{(n-m)_+}{n-1}.}
> ```
>
> Here $`(x)_+=\max\lbrace x,0\rbrace`$. The infimum is achieved by an explicit routing channel. For $`m\lt n`$, its sharpness is already witnessed in the limit by classically correlated states supported on two basis vectors of $`n`$ qubits.

**Proposition** (Optimal construction) · `prop:construction`

> For $`1\le m\le n`$, set $`k=n-m+1`$. The routing rule
>
> ```math
> Q_{n,m}(\rho)=\binom nk^{-1}\sum_{|B|=k}
>  \left(\rho_B\otimes\bigotimes_{i\notin B}\rho_i\right)
> ```
>
> is induced by a channel in $`\mathfrak C_m`$ and satisfies
>
> ```math
> \mathop{\mathrm{TC}}(Q_{n,m}(\rho))\le\frac{n-m}{n-1}\mathop{\mathrm{TC}}(\rho).
> ```
>
> More generally, the same bound holds when one fixes *any* partition into $`m`$ nonempty blocks, relabels its sites by a uniform random permutation, and routes the resulting blocks from distinct copies.

**Corollary** (Exact resource requirement) · `cor:resource`

> For $`0\le\theta\le1`$, the smallest number of copies permitting the universal guarantee $`\mathop{\mathrm{TC}}(\Phi(\rho^{\otimes m}))\le\theta\mathop{\mathrm{TC}}(\rho)`$ while preserving all one-site marginals is
>
> ```math
> m_{\min}(\theta)=\left\lceil n-\theta(n-1)\right\rceil.
> ```
>
> In particular, universal exact decorrelation requires and is achievable with exactly $`n`$ copies.

**Theorem** (Pure-input minimax law) · `thm:pure-minimax`

> Under the dimensional assumptions of Theorem [thm:minimax],
>
> ```math
> \inf_{\Phi\in\mathfrak C_m}
>  \sup_{\substack{\rho\ \mathrm{pure}\\\mathop{\mathrm{TC}}(\rho)\gt 0}}
>  \frac{\mathop{\mathrm{TC}}\bigl(\Phi(\rho^{\otimes m})\bigr)}{\mathop{\mathrm{TC}}(\rho)}
>  =
>  \begin{cases}
>  1,&m=1,\\[2pt]
>  (n-m)_+/n,&m\geq2.
>  \end{cases}
> ```
>
> For $`2\leq m\leq n`$, the same symmetrized routing channel as in Theorem [thm:minimax] attains this bound.

**Theorem** (Sharp quantum partition contraction) · `thm:partition`

> Put
>
> ```math
> \eta(\nu)=\max_{\substack{F\subseteq V\\ |F|\ge2}}
>        \frac{|F|-\mathbb E N_{\mathcal P}(F)}{|F|-1}.
> ```
>
> For every density matrix $`\rho`$,
>
> ```math
> \mathop{\mathrm{TC}}(\mathcal R_\nu(\rho))\le\eta(\nu)\mathop{\mathrm{TC}}(\rho).
> ```
>
> For fixed local dimensions at least two, the constant is optimal:
>
> ```math
> \sup_{\rho:\mathop{\mathrm{TC}}(\rho)\gt 0}
>  \frac{\mathop{\mathrm{TC}}(\mathcal R_\nu(\rho))}{\mathop{\mathrm{TC}}(\rho)}=\eta(\nu).
> ```
>
> The same supremum is obtained using only classical binary distributions embedded as diagonal density matrices.

**Corollary** (Exchangeable partition laws) · `cor:exchangeable`

> If the distribution of $`\mathcal P`$ is invariant under all site permutations, and $`K=|\mathcal P|`$, then
>
> ```math
> \eta(\nu)=\frac{n-\mathbb E K}{n-1}.
> ```

**Theorem** (Finite-time quantum entropy profile) · `thm:profile`

> For $`n\ge2`$ and every integer $`t\ge0`$, the exact coefficient is
>
> ```math
> \sup_{\rho:\mathop{\mathrm{TC}}(\rho)\gt 0}
>  \frac{\mathop{\mathrm{TC}}(\mathcal R^t(\rho))}{\mathop{\mathrm{TC}}(\rho)}
>  =\eta_n(t)=
>  \frac{n-M\bigl[1-(1-1/M)^n\bigr]}{n-1},\qquad M=2^t.
> ```
>
> The supremum is unchanged if it is restricted to classical $`n`$\-bit states.

**Proposition** (A common family of near-extremizers) · `prop:uniform-witness`

> For $`n\ge2`$, take [eq:rare-bit] with $`\varepsilon_n=e^{-n^2}`$. The following explicit estimate holds:
>
> ```math
> 0\le\eta_n(t)-
>  \frac{\mathop{\mathrm{TC}}(\mathcal R^t(\rho_{\varepsilon_n}))}{\mathop{\mathrm{TC}}(\rho_{\varepsilon_n})}
>  \le\frac{\log2+1/n}{n-1}\le\frac3n
>  \qquad\text{for every integer }t\ge0.
> ```

**Proposition** (Weighted donors) · `prop:weighted-donors`

> Suppose every site has dimension at least two. The exact worst-case total-correlation coefficient of $`\mathcal R_w`$ is
>
> ```math
> \eta_n(w)=
>  \frac{n-\kappa_n(w)}{n-1},
>  \qquad
>  \kappa_n(w)=\sum_{j=1}^{M}\bigl[1-(1-w_j)^n\bigr].
> ```
>
> If $`p`$ and $`q`$ are probability vectors, then
>
> ```math
> \mathcal R_p\circ\mathcal R_q=\mathcal R_{p\otimes q},
>  \qquad (p\otimes q)_{a,b}=p_aq_b.
> ```
>
> For a fixed number $`M`$ of available donors, equal weights uniquely minimize [eq:weighted-coefficient].

**Theorem** (Sharp submodular gap) · `thm:submodular`

> Every normalized submodular $`s`$ satisfies
>
> ```math
> G(s)\ge\kappa R(s).
> ```
>
> The coefficient $`\kappa`$ is optimal, even for entropy functions of binary random variables. Neither monotonicity of $`s`$ nor positivity of $`\kappa`$ is required.

**Proposition** (No uniform finite entanglement-erasure time) · `prop:ghz-persistence`

> For $`n`$ qubits, set
>
> ```math
> q_n(w)=\sum_j w_j^n,
>  \qquad b_n(w)=\kappa_n(w)-q_n(w).
> ```
>
> The state
>
> ```math
> |\psi_\varepsilon\rangle
>    =\sqrt{1-\varepsilon}\,|0^n\rangle
>       +\sqrt{\varepsilon}\,|1^n\rangle
> ```
>
> retains genuine $`n`$\-partite entanglement after $`\mathcal R_w`$ whenever
>
> ```math
> 0\lt \varepsilon\lt
>  \frac{4q_n(w)^2}{b_n(w)^2+4q_n(w)^2}.
> ```
>
> In particular, for every fixed finite number of binary uniform recombination rounds, some $`n`$\-qubit input remains genuinely entangled after those rounds.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

## quantum_energy_density_2026-12-01

**Subexponential approximation of quantum energy density from exact counting — Arbitrary bounded-degree interactions, vanishing density error, and explicit positive tensor states** — [`quantum_energy_density.tex`](quantum_energy_density_2026-12-01/quantum_energy_density.tex)

Packet notes: [`README.txt`](quantum_energy_density_2026-12-01/README.txt).

**Theorem** (Ground-energy density and a variational state) · `thm:ground`

> Accept the source counting theorem stated in Section [sec:four-counts]. For every fixed $`k,D,p\ge1`$ there is a deterministic classical algorithm which, on an input as above and rational $`0\lt \varepsilon\le1`$, returns rational numbers $`L,U`$ and a finite positive tensor-state description $`\sigma`$ such that
>
> ```math
> L\le E_0(H)\le U,\qquad U-L\le\varepsilon n,\qquad
>  \mathop{\mathrm{Tr}}(H\sigma)=U,\quad \sigma\succeq0,\quad\mathop{\mathrm{Tr}}\sigma=1.
> ```
>
> With
>
> ```math
> S=n\varepsilon^{-1-1/(2p)}\bigl(1+\log(1/\varepsilon)\bigr),
> ```
>
> its time is
>
> ```math
> \mathop{\mathrm{poly}}_{k,D,p}(B+n+\mathop{\mathrm{bits}}(\varepsilon)+S)
>  \;2^{O_{k,D,p}(S/\sqrt{\log(2+S)})}.
> ```
>
> The tensor description uses $`O_{k,D,p}(n\varepsilon^{-1-1/(2p)})`$ bounded-arity rational gates, whose entries have $`O_{k,D,p}(1+\log(1/\varepsilon))`$ bits, together with an exact positive rational normalization. It is a compact description of a state, not a promise of efficient physical preparation.

**Corollary** (Vanishing ground-energy density error) · `cor:vanishing`

> For every fixed $`0\lt a\lt 1/2`$, the interval width in [eq:ground-output] can be at most
>
> ```math
> \frac{n}{(\log(2+n))^a}
> ```
>
> with running time $`\mathop{\mathrm{poly}}(B)2^{o(n)}`$. In particular, for every fixed $`0\lt \delta\lt 1/2`$, accuracy $`n/(\log(2+n))^{1/2-\delta}`$ is attainable in time
>
> ```math
> \mathop{\mathrm{poly}}(B)\;2^{O_{k,D,\delta}
>  (n\log\log(3+n)/(\log(2+n))^{\delta/2})}.
> ```
>
> For computable exponents, use a rational dyadic tolerance within a factor of two and below the displayed target. For an arbitrary fixed real exponent, first fix a slightly larger rational exponent; the resulting stronger accuracy satisfies the stated target.

**Theorem** (Free energy at arbitrary specified temperature) · `thm:free`

> Under the same source assumption, for every fixed $`k,D,p`$ and rational $`\beta\gt 0`$, $`0\lt \varepsilon\le1`$, a deterministic algorithm returns a certified rational interval for $`F_H(\beta)`$ of width at most $`\varepsilon n`$. Its time has the form [eq:ground-runtime], with the exponential parameter replaced by
>
> ```math
> S_\beta=
>  n(1+\beta\varepsilon^{-1/(2p)})
>  \bigl(1+\log(1/\varepsilon)+\log^+(1/\beta)\bigr),
> ```
>
> and with $`\mathop{\mathrm{bits}}(\beta)`$ included in the polynomial factor. Here $`\log^+(x)=\max\lbrace 0,\log x\rbrace`$. Consequently, for each fixed rational $`\beta\gt 0`$ and each fixed $`a\gt 0`$, free-energy density error $`(\log(2+n))^{-a}`$ is attainable in $`\mathop{\mathrm{poly}}(B)2^{o(n)}`$ time. One can take any fixed order parameter $`p\gt a`$.

*Proof uses an imported input. Proof relative to accepted clause-sensitive #3SAT bound (Anthropic formal-math); proved in section "Free energy and lower temperatures".*

**Theorem** (Four-count contraction) · `thm:four-count`

> Fix an integer $`k\geq1`$. Consider a tensor contraction described by $`G`$ gates of arity at most $`k`$ on Boolean wires, with fixed boundary conditions or with selected input and output wires identified for a trace. Suppose every matrix entry has the form
>
> ```math
> D_g^{-1}(a+ic),\qquad a,c\in\mathbb Z,
>  \qquad |a|,|c|\lt 2^B,
> ```
>
> where each $`D_g`$ is a positive integer and $`B\geq0`$ is given. Write $`\mathcal D=\prod_gD_g`$. Let $`w`$ be the number of Boolean wire segments, including free boundary segments, and let $`S=(w+G+1)(B+1)`$. There are four parsimoniously constructed $`3`$\-CNF formulas of size $`O_k(S)`$ whose model counts $`C_0,C_1,C_2,C_3`$ satisfy
>
> ```math
> \mathcal D Z=(C_0-C_2)+i(C_1-C_3).
> ```
>
> Their construction takes time polynomial in the input length and $`S`$. Consequently, under [eq:source-count], $`Z`$ is computed exactly in deterministic time
>
> ```math
> \mathop{\mathrm{poly}}(L+S+1)\,
>  2^{O_k(S/\sqrt{\log(2+S)})}.
> ```
>
> For bounded-arity circuits, $`w=O_k(G+n)`$, where $`n`$ is the number of qubits. Identity wires may be suppressed, so this estimate includes circuits with many idle qubits.

<sub>Also in `quantum_energy_density.tex`, not listed: 1 definition, 3 lemmas.</sub>

## quartic_integral_points

**Universal integral-point complexity on smooth quartics with weak approximation — Finite fibers, noncomputable bounds, and $`\Sigma^0_2`$\-complete finiteness** — [`paper.tex`](quartic_integral_points/paper.tex)

Packet notes: [`README.md`](quartic_integral_points/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Single-fold representation, assumed) `thm:input`.

**Theorem** (Finite-fiber transfer) · `thm:main`

> Assume the single-fold representation theorem (Theorem [thm:input]). For every r.e. relation $`S\subseteq\mathbb N^d\times\mathbb N^k`$, $`d,k\ge1`$, there is an integer $`N`$ and a total computable map $`a\mapsto F_a\in\mathbb Z[z_1,\ldots,z_N]`$ of total degree exactly four, such that, writing $`\mathcal X_a=V(F_a)`$ over $`\mathbb Z`$ and $`X_a=(\mathcal X_a)_{\mathbb Q}`$:
>
> **(i)** $`X_a`$ is smooth and geometrically integral;
>
> **(ii)** $`X_a(\mathbb Q)`$ contains explicit rational points and $`X_a`$ satisfies weak approximation;
>
> **(iii)** for every prime $`p`$, $`\mathcal X_a(\mathbb Z_p)`$ contains a point whose reduction modulo $`p`$ has a unit partial derivative of $`F_a`$;
>
> **(iv)** the projection $`\pi`$ to the first $`k`$ coordinates satisfies
>
> ```math
> \pi(\mathcal X_a(\mathbb Z))=S_a:=\lbrace b\in\mathbb N^k:(a,b)\in S\rbrace ,
> ```
>
> and each fiber over $`S_a`$ is nonempty and finite. In particular the integral set is finite if and only if $`S_a`$ is finite.
>
> The same assertions hold for a computable family of smooth affine complete intersections of quadrics in a fixed ambient dimension, with an isomorphism of the integral models.

*Proof uses an imported input. Assumes imported single-fold representation theorem (thm:input, stated as assumed); proof section follows.*

**Theorem** (Computability consequences) · `thm:consequences`

> Under the same assumption there is a fixed ambient dimension and a computable family of quartics satisfying (i)–(iii) of Theorem [thm:main], in which:
>
> **(a)** integral-point existence is $`\Sigma^0_1`$\-complete even when every input has finitely many integral points;
>
> **(b)** no total computable function of the defining polynomial bounds the number of integral points, or their maximum coordinate height, even when a specific integral point is supplied and the integral set is promised finite;
>
> **(c)** deciding whether the integral-point set is finite is $`\Sigma^0_2`$\-complete (and infinitude is $`\Pi^0_2`$\-complete), even with an explicitly supplied integral point.
>
> The fixed dimension may be chosen common to all the reductions, by using a universal r.e. relation. Completeness for promise problems here means many-one hardness by reductions whose outputs satisfy the promise, together with the stated arithmetic-hierarchy upper bound on the ambient encoding problem.

*Proof uses an imported input. Assumes same single-fold theorem; Computability consequences section gives the arguments.*

**Corollary** (Quadratic complete intersections) · `cor:quad`

> The transfer can be realized by a smooth affine complete intersection of quadrics, isomorphic to the quartic over $`\mathbb Z`$.

Stated in the paper but not proved there:

**Theorem** (Single-fold representation, assumed) · `thm:input`

> For every r.e. set $`T\subseteq\mathbb N^r`$ with $`r\ge1`$, there exist $`m\ge1`$ and $`P\in\mathbb Z[A_1,\ldots,A_r,W_1,\ldots,W_m]`$ such that, for every $`c\in\mathbb N^r`$,
>
> ```math
> \#\lbrace w\in\mathbb N^m:P(c,w)=0\rbrace =\begin{cases}1&c\in T,\\0&c\notin T.\end{cases}
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 4 lemmas, 2 remarks.</sub>

## ramsey-circle

**Quadratic images and sharp thresholds for Ramsey sets on a circle** — [`ramsey-circle.tex`](ramsey-circle/ramsey-circle.tex)

Packet notes: [`README.md`](ramsey-circle/README.md).

**Theorem** · `thm:squares`

> Fix a finite nonempty $`A\subset\mathbb Q`$ and a transcendental $`t\in\mathbb R`$. The set
>
> ```math
> \lbrace \mathop{\mathrm{c}}((t+a)^2):a\in A\rbrace
> ```
>
> is Ramsey. If $`|A|=n`$, its minimum number of Möbius images of algebraic sets in a cover is $`\lceil n/3\rceil`$. Every four labels have transcendental cross-ratio. If $`n\ge5`$, the field generated by all cross-ratios is exactly $`\mathbb Q(t)`$.

**Theorem** · `thm:maps`

> Let $`f:\mathbb P^1\to\mathbb P^1`$ be a real rational map of degree at most two. For every finite nonempty set $`S`$ of real algebraic projective points, $`\mathop{\mathrm{c}}(f(S))`$ is Euclidean Ramsey.

**Corollary** · `cor:fivewise`

> There exists a countable dense set of points on the unit circle all of whose finite nonempty subsets are Ramsey, such that the projective parameters of every five distinct points are algebraically independent over $`\mathbb Q`$. No four of its points embed isometrically in a finite transitive Euclidean set. For any $`n\ge5`$ of its points, their ordered projective configuration has moduli of transcendence degree exactly two over $`\mathbb Q`$.

**Corollary** · `cor:extend-five`

> Any five prescribed algebraically independent real chart parameters occur in a dense set having all the properties of Corollary [cor:fivewise].

**Theorem** · `thm:translates`

> Let $`t`$ be a transcendental real number, $`d=\max(\deg P,\deg Q)`$, and $`n=|A|`$. Then $`\mathcal C(f,t,A)`$ is Euclidean Ramsey if and only if
>
> ```math
> d\le 2\qquad\text{or}\qquad n\le 8.
> ```
>
> If $`t`$ is real algebraic, the configuration is Ramsey for every $`d`$ and $`n`$, taking projective values at poles.

**Corollary** · `cor:algebraic-shifts`

> Theorem [thm:translates] holds for a real rational function with algebraic coefficients and distinct real algebraic shifts.

**Theorem** · `thm:seven-derivations`

> Suppose seven distinct finite parameters $`t_1,\ldots,t_7`$ give a Ramsey circle set. If $`F=\mathbb Q(t_1,\ldots,t_7)`$ has transcendence degree at least six, then four of the points have an algebraic cross-ratio.

**Corollary** · `cor:five-sharp`

> For each $`n\ge7`$, five is the greatest $`k`$ for which some $`n`$\-point Ramsey circle set has $`k`$\-wise algebraically independent stereographic parameters.

**Corollary** · `cor:moduli-upper`

> If a Ramsey circle set of size at least seven has transcendental cross-ratio on every quadruple, its cross-ratio field has transcendence degree at most two. The generic degree-two construction attains two.

**Theorem** · `thm:rigidity`

> A Ramsey circle set with $`n\ge7`$ has cross-ratio transcendence degree at most three. Among sets for which this degree is at least three, the Ramsey sets are precisely those covered by two Möbius images of algebraic sets. At degree three the partition of a Ramsey set into two such blocks is unique up to interchange. Its algebraic quartets are exactly the within-block quartets.

<sub>Also in `ramsey-circle.tex`, not listed: 3 lemmas.</sub>

## ramsey-multiplicity

**Ramsey multiplicity from the Sidorenko exponent** — [`paper.tex`](ramsey-multiplicity/paper.tex)

Packet notes: [`README.txt`](ramsey-multiplicity/README.txt).

**Theorem** (Many colours) · `thm:main`

> For every such $`F`$,
>
> ```math
> \lim_{q\to\infty}\frac{\log(1/c_q(F))}{\log q}=\sigma(F)-1 .
> ```
>
> For all $`q\ge2`$ one has $`c_q(F)\ge q^{1-\sigma(F)}`$. Each single finite host $`G`$ with ratio $`\alpha=\log t(F,G)/\log p(G)`$ gives a constant $`C_G`$ independent of $`q`$ such that $`c_q(F)\le C_G q^{1-\alpha}`$.

**Theorem** (Prescribed proportions) · `thm:weighted`

> Let $`\sigma=\sigma(F)\gt 1`$. For every sequence of finite palettes with $`\max_i\lambda_i\to0`$,
>
> ```math
> \frac{\log c(F;\boldsymbol\lambda)}{\log A_\sigma(\boldsymbol\lambda)}\longrightarrow 1 .
> ```
>
> The same conclusion holds if, for each fixed palette, each vertex must have asymptotic incident colour proportions $`\lambda_i`$, with convergence uniform over vertices.

**Proposition** (Simultaneous bounds for individual colours) · `prop:sim`

> For any finite palette $`\boldsymbol\lambda`$ there is a random colouring of complete $`r`$\-graphs of every order, consistent under restriction to vertex subsets, such that each edge has colour $`i`$ with probability $`\lambda_i`$, and for any fixed injective copy of $`F`$
>
> ```math
> \mathbb P(\text{all its edges have colour }i)\ \le\ C(p,\alpha)\lambda_i^\alpha,\qquad
>  C(p,\alpha)=\Gamma(1+\alpha)(2/p)^\alpha.
> ```
>
> Counts on disjoint sets of vertices are independent. The resulting limiting proportions and per-colour bounds are attainable simultaneously by deterministic sequences of colourings.

**Corollary** · `cor:graph`

> There is a real $`0\lt \Delta\le10`$ such that
>
> ```math
> c_q(B)=q^{-65-\Delta+o(1)},\qquad \Delta=\sigma(B)-66.
> ```
>
> For a diffuse prescribed palette the logarithm of the optimum is asymptotic to $`\log\sum_i\lambda_i^{66+\Delta}`$, even under the vertex degree condition of Theorem [thm:weighted].

**Corollary**

> For fixed $`k,r`$ as above,
>
> ```math
> c_q(D_{k,r})=q^{-k-1/(r-k)+o(1)}\qquad(q\to\infty).
> ```
>
> In particular the ratio to the independent-colouring value is $`q^{-1/(r-k)+o(1)}`$.

**Corollary**

> For each fixed $`r\ge3`$,
>
> ```math
> q^r c_q(T_r)\longrightarrow\infty,\qquad c_q(T_r)=q^{-r+o(1)}.
> ```
>
> There is an absolute constant $`C`$ such that, for all sufficiently large $`q`$,
>
> ```math
> c_q(T_3)\le q^{-3}\exp\!\bigl(C\sqrt{\log q}\bigr).
> ```

<sub>Also in `paper.tex`, not listed: 1 lemma.</sub>

## ramsey_frequency_threshold

**Exact Euclidean Ramsey thresholds for sampled trigonometric moment curves** — [`ramsey_frequency_threshold.tex`](ramsey_frequency_threshold/ramsey_frequency_threshold.tex)

Packet notes: [`README.md`](ramsey_frequency_threshold/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (OpenAI tensor criterion [openai]) `thm:criterion`.

**Theorem** (Frequency-sumset threshold) · `thm:main`

> Let $`S\subset\mathbb Z`$ be finite and nonempty. If $`z`$ is transcendental and $`|z|=1`$, the points [eq:points] indexed by $`S`$ are distinct and
>
> ```math
> \lbrace p(n;z):n\in S\rbrace \text{ is Ramsey}\quad\Longleftrightarrow\quad |S|\le L(D).
> ```
>
> If $`z`$ is algebraic and $`|z|=1`$, the set is Ramsey without any cardinality restriction (coincident points, if any, are counted only once).

*Proof uses an imported input. Proved from imported OpenAI tensor criterion (thm:criterion, assumed correct); sufficiency and necessity sections.*

**Corollary** · `cor:rationalrank`

> When the $`q_j`$ and the distinct arguments $`n_i`$ are integers, the same rank conclusion holds for the matrix of $`n_i^b x^{q_j n_i}`$ over $`K(x)`$, for any characteristic-zero subfield $`K\subset\mathbb C`$. Here $`x`$ is an indeterminate.

**Corollary** (Consecutive harmonics) · `cor:consecutive`

> For $`f_j=j`$ ($`1\le j\le k`$), the precise threshold is $`8k`$. In particular the $`8k+1`$ consecutive points of [eq:points] with $`z=e^i`$ form a non-Ramsey configuration all of whose proper nonempty subsets are Ramsey. The same holds for *any* sample of $`8k+1`$ distinct integer indices.

**Corollary** (Extremal frequencies) · `cor:extreme`

> For any $`k`$ positive distinct frequencies, one has the sharp bounds
>
> ```math
> 8k\le L(D)\le4k^2+2k+2.
> ```
>
> The lower bound is attained by consecutive frequencies, and the upper bound is attained by $`f_j=5^{j-1}`$.

**Corollary** (Arbitrarily large minimal non-Ramsey spherical sets) · `cor:minimal`

> For every frequency set as above and every transcendental unit $`z`$, every sample of size $`L(D)+1`$ is an inclusion-minimal non-Ramsey set. Moreover the infinite orbit contains arbitrarily close points, yet every subset of size $`L(D)+1`$ is non-Ramsey, no matter how short its arc on the trigonometric curve.

Stated in the paper but not proved there:

**Theorem** (OpenAI tensor criterion [openai]) · `thm:criterion`

> Suppose $`A=\lbrace u_1,\dots,u_s\rbrace \subset\mathbb R^d`$ consists of distinct points, $`s\ge2`$, $`d\ge1`$, with full affine span. Set $`F=\mathbb Q((u_i)_j:i,j)`$, $`B=F\otimes_\mathbb Q F`$, and let $`\mu:B\to F`$ be multiplication. Write $`v_i=(1,u_i)^T`$, and use superscripts $`L,R`$ for the first and second tensor copies. Then $`A`$ is Ramsey if and only if there is a matrix $`P\in M_{d+1}(B)`$ such that
>
> ```math
> (v_i^L)^T P v_i^R=0\quad(1\le i\le s),\qquad
> \mu(P_{ab})=\delta_{ab}\quad(1\le a,b\le d).
> ```
>
> The augmented index $`0`$ is unrestricted in the second condition.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `ramsey_frequency_threshold.tex`, not listed: 3 lemmas.</sub>

## rank_interaction_counting

**Subexponential exact partition functions for low-rank interaction systems** — [`main.tex`](rank_interaction_counting/main.tex)

Packet notes: [`README.md`](rank_interaction_counting/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Anthropic clique contraction, assumed) `thm:clique`; Theorem (OpenAI Boolean contraction, assumed) `thm:bool`.

**Theorem** (Rank-sensitive exact counting) · `thm:main`

> Assume the uniform clique-contraction theorem in Section [sec:upstream]. One deterministic algorithm computes [eq:Z], for every instance as above, in bit time
>
> ```math
> \boxed{L^{O(1)}2^{O(\Phi(s)+B)}.}
> ```
>
> The hidden constants are absolute once the upstream algorithm is fixed. No rank decomposition is supplied by the user; ranks and factorizations are computed in polynomial time. No restriction on signs, domain sizes, or weight bit lengths is needed. In particular $`B=0`$ if every weighted degree is at most $`\lceil s^{9/10}\rceil`$. In general, writing $`q_{\max}=\max_v q_v`$ for the surviving domains,
>
> ```math
> B\le 2s^{1/10}\log q_{\max}\quad(s\ge2).
> ```

**Corollary** (Unbounded alphabets) · `cor:sparse`

> For a fixed degree bound $`\Delta`$ and fixed rank bound $`R`$, an $`n`$\-vertex instance satisfies the deterministic exact bit bound
>
> ```math
> L^{O(1)}2^{O_{\Delta,R}(\Phi(n))}.
> ```
>
> The $`q_v`$ can be arbitrarily large. Moreover, if $`R`$ is fixed, the same result holds without a degree bound whenever $`|E(G)|=O(n)`$ and $`\log q_{\max}=O(n^{4/5})`$ (where this maximum can be taken over the original vertices).

**Corollary** (Cycle-rank improvement) · `cor:cycle`

> Delete all original rank-one edges and call the resulting graph $`G_0`$. Let $`\beta=|E(G_0)|-|V(G_0)|+c(G_0)`$ be its cycle rank, counting all components, and suppose every original interaction has rank at most $`R\ge2`$. Put $`t=3\beta\lceil\log R\rceil`$. Then the time is at most
>
> ```math
> L^{O(1)}2^{O(\Phi(t)+t^{1/10}\log q_{\max})},
> ```
>
> with polynomial time if $`\beta=0`$. If the maximum degree of $`G_0`$ and $`R`$ are bounded constants, the second term is unnecessary, even for unbounded domains, and the bound becomes $`L^{O(1)}2^{O_{\Delta,R}(\Phi(\beta))}`$. If $`q_{\max}`$ is polynomial in $`2+\beta`$ and $`R`$ is fixed, the same bound holds without a degree restriction.

**Theorem** (Polynomial-space residues) · `thm:mod`

> Assume OpenAI's Boolean contraction theorem (Section [sec:upstream]). For integer weights, the residue $`Z(G)\bmod 2^P`$ can be computed with polynomial working space and bit time
>
> ```math
> (L+P)^{O(1)}2^{O(\Phi(\max\lbrace s,P,2\rbrace )+B)}.
> ```
>
> Here $`P\ge1`$ is the number of output bits, and $`s,B`$ have the meaning above. In particular, if $`P=O(1+s)`$, the exponential part is as in [eq:time]. For integer instances with a certified magnitude bound $`|Z|\lt 2^{P-1}`$ and $`P=O(1+s)`$, this is also an exact, polynomial-space algorithm. For rational instances the same applies to the integer numerator after clearing the input denominators. We do not assert polynomial space for the general exact bound in Theorem [thm:main].

**Proposition** (Exact sampling and marginals) · `prop:pin`

> For a nonnegative rational instance with positive partition function, an exact sample from the associated distribution and all core single-site marginal probabilities can be obtained with exponential factor $`2^{O(\Phi(s)+B)}`$ and polynomial dependence on $`L`$. Sampling has the stated expected bit-time guarantee, with independent fair random bits; core marginals are deterministic. All original single-site marginals can be computed deterministically within the structural bound [eq:cycle], or within [eq:sparse] under that corollary's hypotheses.

Stated in the paper but not proved there:

**Theorem** (Anthropic clique contraction, assumed) · `thm:clique`

> There is an increasing, effectively selectable sequence of integers $`K_j\ge2`$ with $`\log K_j=\Theta(2^j)`$, and one uniform algorithm for the following problem at every level $`K=K_j`$. Each unordered pair of distinct sites has a $`\lambda`$\-bit label $`z_{ij}=z_{ji}`$. Given query access to integer-valued functions $`W_i`$ of their incident labels with $`|W_i|\lt 2^h`$, the algorithm computes
>
> ```math
> \mathcal C_K(W)=\sum_{(z_{ij})}\prod_{i=1}^K W_i((z_{ij})_{j\ne i})
> ```
>
> with both counted operations and state size bounded by
>
> ```math
> T=2^{O(K^2\lambda/\sqrt{\log K})}\bigl(K(\lambda+h+1)\bigr)^{O(K^2)}.
> ```
>
> Each operation is a query or a fixed polynomial-time operation on its state. The largest level with $`K_j\le M`$ can be selected in time polynomial in $`M`$ (unary $`M`$ suffices).

*Imported input: the packet assumes it and does not prove it.*

**Theorem** (OpenAI Boolean contraction, assumed) · `thm:bool`

> Fix constants $`C,A,b\gt 0`$. A bipartite Boolean-edge tensor network with at most $`Cu`$ edges, maximum degree at most $`\lceil u^{9/10}\rceil`$, polynomially many vertices in $`u\ge2`$, and entries in $`\mathbb Z/2^P\mathbb Z`$, $`1\le P\le Cu`$, admits uniform deterministic contraction in
>
> ```math
> (u+\mathcal L)^{O(1)}2^{O(u/\sqrt{\log u})}
> ```
>
> bit time and $`(u+\mathcal L)^{O(1)}`$ bits of space. Here $`\mathcal L`$ is the description length, and the entries must be uniformly computable in time $`(u+\mathcal L)^b2^{Au^{9/10}}`$ and polynomial space.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `main.tex`, not listed: 3 lemmas.</sub>

## rational_lines_undecidability

**Locally ubiquitous lines, globally undecidable lines — Quartic graphs isomorphic to affine space and a rigid octic refinement** — [`paper.tex`](rational_lines_undecidability/paper.tex)

Packet notes: [`README.md`](rational_lines_undecidability/README.md).

**Theorem** (Quartic graphs) · `thm:graph`

> There is an effectively presented class of integer polynomials $`F(v)`$, homogeneous of degree four and sums of squares of homogeneous integral quadrics, with the following properties. The integer hypersurface
>
> ```math
> X_F=\lbrace (x,v):x=F(v)\rbrace \subset\mathbb A^{N+1}_{\mathbb Z}
> ```
>
> is explicitly isomorphic to $`\mathbb A^N_{\mathbb Z}`$. Its origin is given in advance, and through that origin there is a real line and a primitive integral $`p`$\-adic line for every prime $`p`$. Nevertheless each of the following decision problems on the promised class has Turing degree $`0'`$:
>
> **1\.** whether $`X_F`$ contains an affine line over $`\mathbb Q`$;
>
> **2\.** whether $`X_F`$ contains an affine line over $`\mathbb Q`$ through its origin;
>
> **3\.** whether the set of degrees of nonconstant polynomial maps $`\mathbb A^1_{\mathbb Q}\to X_F`$ is all of $`\mathbb Z_{\gt 0}`$ rather than $`4\mathbb Z_{\gt 0}`$.
>
> The degree of a polynomial map here is the maximum degree of its ambient coordinate polynomials. There are no intermediate possibilities in (3).

**Theorem** (Linear spaces of prescribed dimension) · `thm:planes`

> For each fixed $`r\ge1`$, there is an effective class of smooth degree-four graphs, isomorphic to affine space over $`\mathbb Z`$, containing a real affine $`r`$\-plane and an integral $`p`$\-adic $`r`$\-plane through the origin at every prime. It is undecidable whether a rational affine $`r`$\-plane exists, even with the promise that either there is no rational affine line anywhere or there is a rational $`r`$\-plane through the origin. The oracle degree is again $`0'`$.

**Theorem** (Rigid octics) · `thm:octic`

> There is an effective class of smooth geometrically integral affine hypersurfaces of degree eight over $`\mathbb Q`$, all of the form
>
> ```math
> Y_F=\lbrace (x,v):x^3+x=F(v)^2\rbrace ,
> ```
>
> where $`F`$ is from Theorem [thm:graph]. Each has the following properties:
>
> **1\.** the real locus is diffeomorphic to $`\mathbb R^N`$ by projection to $`v`$;
>
> **2\.** the origin is a supplied rational point and a smooth point over $`\mathbb Z`$; through it there is a real line and a primitive integral line over every $`\mathbb Z_p`$;
>
> **3\.** every odd-characteristic geometric fiber of the displayed integral model is smooth and geometrically integral, and every geometric fiber (including characteristic two) is integral;
>
> **4\.** either $`Y_F(\mathbb Q)=\lbrace 0\rbrace`$, or every rational point belongs to a nonconstant rational affine line through the origin (in the latter case $`Y_F(\mathbb Q)`$ is infinite and has no isolated point).
>
> Distinguishing these two cases has Turing degree $`0'`$. Equivalently, deciding existence of a second rational point, a rational line, a nonconstant polynomial map $`\mathbb A^1_{\mathbb Q}\to Y_F`$ through the origin, or non-isolation of the origin in $`Y_F(\mathbb Q)`$ for the real topology is undecidable. The same decision is equivalent to whether the Zariski closure of $`Y_F(\mathbb Q)`$ has positive dimension.

**Corollary** (No recursive uniform direction-height bound) · `cor:height`

> There is no computable function of the encoded size of $`F`$ bounding the height of a smallest primitive integer direction of a rational line through the origin of $`X_F`$, even restricted to inputs for which such a line exists. The same holds for the degree-eight class below. Here height means maximum absolute coordinate of a primitive integer direction vector.

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

## rational_point_universality

**Rational-point universality on smooth, everywhere locally soluble affine hypersurfaces — Degree eight, contractible real locus, and integral points everywhere locally** — [`paper.tex`](rational_point_universality/paper.tex)

Packet notes: [`README.md`](rational_point_universality/README.md).

**Theorem** (Effective point-set universality) · `main`

> There is a terminating algorithm, with no rational-point oracle, that takes the system above and produces an integral polynomial $`H\in\mathbb Z[U,Z_1,\ldots,Z_N]`$ of total degree at most $`8`$, and polynomial-coordinate maps over $`\mathbb Z`$ giving inverse bijections
>
> ```math
> X(\mathbb Q)\ \cong\ Y(\mathbb Q),\qquad X(\mathbb Z)\ \cong\ Y(\mathbb Z),
> \quad Y=V(H)\subset\mathbb A^{N+1}_{\mathbb Q}.
> ```
>
> The hypersurface $`Y`$ has all of the following properties.
>
> **(i)** It is smooth and geometrically integral, and has dimension $`N`$.
>
> **(ii)** Projection onto the $`Z`$\-coordinates is a finite flat map of degree $`3`$; on real points this projection is a real-analytic diffeomorphism $`Y(\mathbb R)\simeq\mathbb R^N`$.
>
> **(iii)** Every rational point has $`U=0`$.
>
> **(iv)** The given integral model has a $`\mathbb Z_p`$\-point at which $`\partial H/\partial U=1`$, for every prime $`p`$; in particular it has a nonsingular point modulo every prime and a point modulo every positive integer.
>
> **(v)** It has integral points over the rings of integers of the fixed fields $`K_2=\mathbb Q(\sqrt{-23})`$ and $`K_3=\mathbb Q(\theta)`$, where $`\theta^3-\theta-1=0`$. These yield closed points of degrees $`2`$ and $`3`$, and a zero-cycle of degree $`1`$.
>
> The inverse on rational and integral points is projection onto the original $`X`$\-coordinates. The algorithm outputs a presentation of the maps, not an enumeration of either set of points.

**Corollary** (Promised undecidability) · `undec`

> Accept the negative solution of $`\mathrm{H10}(\mathbb Q)`$ and its Turing-degree refinement in the OpenAI manuscript [openai]. Then no algorithm decides whether an input hypersurface satisfying all the promises of Theorem [main] has a rational point. On these promised inputs the rational-point question has the same oracle strength as $`\mathrm{H10}(\mathbb Q)`$, namely $`0'`$. There is no uniform computable bound on the least height of a rational point in the nonempty cases. The analogous integral-point decision problem is undecidable without the new arithmetic input.

*Proof uses an imported input. Deduction assuming negative solution of rational Hilbert's tenth problem (OpenAI manuscript); proof is in computability section.*

**Proposition** · `scale`

> There is an effectively computable positive integer $`\lambda`$ for which $`V(H)`$ is smooth over $`\overline{\mathbb Q}`$.

**Theorem** · `quadthm`

> The conclusion of Theorem [main], with “hypersurface” replaced by “smooth geometrically integral affine complete intersection”, holds with all defining equations of degree at most two. Moreover the equations can be chosen to have coefficients in $`\lbrace -1,0,1\rbrace`$ and each to involve at most three variables. The finite flat projection and real-analytic diffeomorphism in the theorem are inherited via an integral polynomial-coordinate isomorphism with the hypersurface.

**Proposition** (Elimination-free variant) · `explicit`

> There is also a direct algorithm that avoids the critical-value computation altogether and produces a smooth geometrically integral affine complete intersection of quadrics, with the same rational-point *existence* predicate as $`X`$, with integral points everywhere locally and over $`K_2,K_3`$. Its rational points are in polynomial-coordinate bijection with $`X(\mathbb Q)\times\mathbb Q^\times`$ (using an inverse variable to present $`\mathbb Q^\times`$).

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

## rational_point_universality_2

**Effective universality of rational and integral points on smooth affine schemes with everywhere good reduction** — [`paper.tex`](rational_point_universality_2/paper.tex)

Packet notes: [`README.md`](rational_point_universality_2/README.md).

**Theorem** (Bounded-degree realization) · `thm:hyp`

> There is a total effective procedure which, from a finite integer polynomial system in $`n`$ variables, constructs a polynomial $`F\in\mathbb Z[\mathbf z',\mathbf t,x]`$ of degree at most eight, with $`\mathbf t=(t_1,t_2,t_3,t_4)`$ and $`\mathbf z'`$ containing the original variables and finitely many auxiliary coordinates, such that $`X=V(F)`$ has the following properties.
>
> **(i)** $`X_\mathbb Q`$ is smooth and geometrically integral.
>
> **(ii)** For every subring $`R\subseteq\mathbb Q`$ containing $`\mathbb Z`$, projection induces a bijection $`X(R)\simeq V(R)`$, with a polynomial inverse on those point sets.
>
> **(iii)** For every prime $`p`$, the projection to the original coordinates is surjective on $`\mathbb Z_p`$\-points and on $`\mathbb Q_p`$\-points. In fact, projection to all $`\mathbf z'`$\-coordinates is surjective. At each integral base point there is an integral lift at which the partial derivative in $`x`$ is one. The corresponding statement holds modulo every positive integer.
>
> **(iv)** $`X(\mathbb R)`$ is the graph of a globally real-analytic function of $`(\mathbf z',\mathbf t)`$ and is analytically diffeomorphic to $`\mathbb R^{m+4}`$, where $`m`$ is the number of $`\mathbf z'`$\-coordinates.

**Theorem** (Everywhere smooth realization) · `thm:all`

> There is a total effective procedure constructing from $`V`$ a smooth affine scheme $`\mathcal X`$ of finite type over $`\mathbb Z`$, with geometrically integral fibers over *every* point of $`\mathop{\mathrm{Spec}}\mathbb Z`$, including the generic point. It has a presentation as a complete intersection of integer polynomials of degree at most two, all coefficients in $`\lbrace -1,0,1\rbrace`$. Projection gives a bijection $`\mathcal X(R)\simeq V(R)`$ for each subring $`R\subseteq\mathbb Q`$ containing $`\mathbb Z`$, with an explicitly specified inverse. Projection is surjective on $`\mathbb Z_p`$\-points, $`\mathbb Q_p`$\-points, $`\mathbb R`$\-points and points modulo every positive integer, for every prime $`p`$.
>
> The construction is relative: if the original equations also depend polynomially on parameters $`\mathbf e`$, the output is smooth over $`\mathbb A^d_\mathbb Z`$ with geometrically integral fibers over all its points, where $`d`$ is the number of parameters. All point-set and local-lifting statements apply to a fixed parameter value in the relevant ring. The defining equations and morphism are fixed for a fixed input family.

**Corollary** (Decision problems) · `cor:decision`

> Assuming H10($`\mathbb Q`$), deciding rational-point existence on either of the promised classes in Theorems [thm:hyp] and [thm:all] is undecidable, and has Turing complexity $`0'`$ in the promise-problem sense. In particular, one cannot decide whether a member is a Hasse-principle counterexample, even with guaranteed integral local points at all finite primes and a nonempty real locus. Integral-point existence on the second class is undecidable already by the classical DPRM theorem, independently of H10($`\mathbb Q`$).

**Theorem** (One fixed family with noncomputably bounded finite point counts) · `thm:fixed`

> Assuming the single-fold theorem, there exist a fixed affine scheme $`\mathcal U`$ over $`\mathbb Z`$ and a smooth morphism
>
> ```math
> \pi:\mathcal U\longrightarrow\mathbb A^1_\mathbb Z
> ```
>
> with geometrically integral fibers, presented by equations of degree at most two with coefficients in $`\lbrace -1,0,1\rbrace`$ (including the parameter as a coordinate), such that for every $`e\in\mathbb N`$:
>
> **(i)** $`\mathcal U_e(\mathbb Z)`$ is finite, and $`\mathcal U_e(\mathbb R)`$ and every $`\mathcal U_e(\mathbb Z_p)`$ are nonempty;
>
> **(ii)** $`\mathcal U_e(\mathbb Z)`$ is nonempty if and only if the $`e`$\-th machine in a fixed effective universal enumeration halts on blank input;
>
> **(iii)** if it halts in $`T(e)`$ steps, then $`\#\mathcal U_e(\mathbb Z)\ge T(e)+1`$.
>
> Consequently the function $`e\mapsto\#\mathcal U_e(\mathbb Z)`$ has Turing degree $`0'`$ and no total computable majorant. Even restricting inputs to nonempty fibers does not yield a computable upper bound in the parameter. The family is fixed and has fixed relative dimension; no effective numerical bound on that dimension is asserted without specifying a particular single-fold polynomial.

**Proposition** · `prop:smooth`

> All but finitely many positive integers $`k`$ give a smooth $`X_k=V(F_k)`$ over $`\mathbb Q`$. A suitable $`k`$ is effectively computable.

**Proposition** (Smoothness at every prime) · `prop:allsmooth`

> The morphism $`\mathcal X\to B`$ is smooth of relative dimension $`m+5`$.

**Proposition** (Geometric integrality of all fibers) · `prop:allint`

> Every geometric fiber of $`\mathcal X\to B`$ is integral.

**Proposition** (Exact global and local point statements) · `prop:point`

> For each fixed parameter value in a subring $`R\subseteq\mathbb Q`$ containing $`\mathbb Z`$, the points of $`\mathcal X(R)`$ project bijectively onto $`V(R)`$. For each parameter value in $`\mathbb Z_p,\mathbb Q_p,\mathbb R`$, or $`\mathbb Z/M\mathbb Z`$ ($`M\ge2`$), projection to all the $`\mathbf z`$\-coordinates is surjective.

**Corollary** (No effective least-point height bound) · `cor:height`

> Assuming H10($`\mathbb Q`$), no total computable function of the bit length of an input bounds the smallest rational-point height on all nonempty members of either promised class. This remains true when supplied with the guaranteed local witnesses of the construction. Likewise no total computable least-integral-point bound exists for the second class.

<sub>Also in `paper.tex`, not listed: 5 lemmas, 1 remark.</sub>

## reconstruction_and_bath_research_2026-12-01

**Gamma universality and infinite mean observation cost in disordered tree reconstruction — A weak-disorder theorem for four-state broadcasting** — [`disordered_tree_reconstruction.tex`](reconstruction_and_bath_research_2026-12-01/disordered_tree_reconstruction.tex)

**A sharp correlation threshold for communication through thermal qubit baths** — [`companion/correlated_baths.tex`](reconstruction_and_bath_research_2026-12-01/companion/correlated_baths.tex)

Packet notes: [`README.md`](reconstruction_and_bath_research_2026-12-01/README.md).

### `disordered_tree_reconstruction.tex`

**Theorem** (Universal random information law) · `thm:main`

> Accept the repository inputs stated in Section [sec:inputs]. For the model [eq:xi]–[eq:information]:
>
> **(i)** For every sufficiently small fixed $`\varepsilon\gt 0`$, reconstruction holds almost surely if and only if $`\alpha\gt 0`$.
>
> **(ii)** If $`\alpha\gt 0`$, there are deterministic constants $`C,\varepsilon_0\gt 0`$ such that for $`0\lt \varepsilon\lt \varepsilon_0`$, almost surely,
>
> ```math
> (2\kappa_d-C\varepsilon^{1/4})T_\varepsilon
>  \le m_\varepsilon^{-2}\le
>  (2\kappa_d+C\varepsilon^{1/4})T_\varepsilon.
> ```
>
> The lower coefficient is positive after decreasing $`\varepsilon_0`$.
>
> **(iii)** If $`\alpha\gt 0`$ and $`\theta=\alpha/\sigma^2`$, then
>
> ```math
> \frac{m_\varepsilon}{\varepsilon}\Longrightarrow
>  Y:=\frac{\sigma}{\sqrt{\kappa_d}}\sqrt{G_\theta}.
> ```
>
> For every real $`q\gt 0`$,
>
> ```math
> \lim_{\varepsilon\downarrow0}\mathbb E\left(\frac{m_\varepsilon}{\varepsilon}\right)^q
>  =\left(\frac{\sigma^2}{\kappa_d}\right)^{q/2}
>        \frac{\Gamma(\theta+q/2)}{\Gamma(\theta)}.
> ```
>
> The constants in the estimates may depend on $`d,\alpha,\sigma,K`$, but not on the realized environment.

*Proof uses an imported input. Proved from accepted posterior-saving inequality (OpenAI Prop 3.2); ends "This completes Theorem main".*

**Theorem** (The whole posterior and operational averages) · `thm:posterior`

> Under the positive-drift assumptions of Theorem [thm:main], let $`Z_1,\ldots,Z_4`$ be independent standard normals, $`\bar Z=\frac14\sum Z_a`$, independent of $`G_\theta`$. Under the joint law of the environment and the limiting observation,
>
> ```math
> \frac{p^{(\infty)}-\boldsymbol u}{\sqrt\varepsilon}
>  \Longrightarrow
>  \left(\frac{\sigma^2G_\theta}{\kappa_d}\right)^{1/4}
>            \frac{Z-\bar Z\boldsymbol 1}{\sqrt{12}},\qquad
>  \boldsymbol u=(1/4,1/4,1/4,1/4).
> ```
>
> Let $`J_\varepsilon(\omega)`$ be the Shannon mutual information in nats and $`B_\varepsilon(\omega)=\mathbb E_\omega\max_a p^{(\infty)}_a`$ the best guessing probability. With $`\mu_4=\mathbb E\max_{a\le4}Z_a`$,
>
> ```math
> \begin{aligned}
> \lim_{\varepsilon\downarrow0}\frac{\mathbb E J_\varepsilon}{\varepsilon}
>  &=\frac{\sigma}{2\sqrt\kappa_d}
>       \frac{\Gamma(\theta+1/2)}{\Gamma(\theta)},\\
>  \lim_{\varepsilon\downarrow0}\frac{\mathbb E B_\varepsilon-1/4}{\sqrt\varepsilon}
>  &=\frac{\mu_4}{\sqrt{12}}
>        \left(\frac{\sigma^2}{\kappa_d}\right)^{1/4}
>        \frac{\Gamma(\theta+1/4)}{\Gamma(\theta)}.
> \end{aligned}
> ```
>
> One may use $`\mu_4=\frac3{2\sqrt\pi}+\frac3{\pi\sqrt\pi}\arcsin(1/3)`$.

*Proof uses an imported input. Proved in Gaussian-shape section from thm:main, hence from the accepted posterior-saving premise.*

**Theorem** (Exact integrability transition for experimental effort) · `thm:cost`

> Fix $`\alpha\gt 0`$, $`s\in(1/4,1)`$, and sufficiently small $`\varepsilon\gt 0`$. Given an environment, let $`K_s(\omega)`$ be the least number of conditionally independent copies of the limiting far-boundary experiment, all with the same hidden root and the same known environment, that permit guessing the root correctly with probability at least $`s`$. For every $`r\gt 0`$,
>
> ```math
> \mathbb E K_s^r\lt \infty
>  \quad\Longleftrightarrow\quad
>  \mathbb E m_\varepsilon^{-r}\lt \infty
>  \quad\Longleftrightarrow\quad
>  \alpha\varepsilon^2\gt \frac1r\log\mathbb E e^{-r\sigma\varepsilon\xi_1}.
> ```
>
> Equality in the final comparison gives an infinite moment. For symmetric signs $`\xi_j=\pm1`$, the last condition is exactly
>
> ```math
> \alpha\gt \frac{\log\cosh(r\sigma\varepsilon)}{r\varepsilon^2}.
> ```
>
> Consequently, for every fixed $`0\lt \alpha\lt \sigma^2/2`$, all sufficiently small $`\varepsilon`$ have almost-sure reconstruction and $`\mathbb E K_s=\infty`$. In this parameter range, the expectation at each finite depth is finite, and these expectations increase without bound as depth tends to infinity.

*Proof uses an imported input. Proved in Exact moment thresholds section, using thm:main machinery and accepted posterior-saving premise.*

<sub>Also in `disordered_tree_reconstruction.tex`, not listed: 7 lemmas, 1 remark.</sub>

### `companion/correlated_baths.tex`

**Theorem** (Exact correlation-budget dichotomy) · `thm:dichotomy`

> Let $`0\lt \nu\lt 1`$, $`0\le\gamma\le1`$, and $`\Delta_n\ge0`$. The deterministic average-error and maximal-error capacities for [eq:admissible] coincide and equal
>
> ```math
> C(\gamma,\nu;\Delta)=
>  \begin{cases}
>   C_{\gamma,\nu},&\Delta_n=o(n),\\[2mm]
>   C_*(\gamma),&\displaystyle\limsup_{n\to\infty}\Delta_n/n\gt 0.
>  \end{cases}
> ```
>
> The second line includes an infinite limsup. These cases exhaust all nonnegative sequences. If $`0\lt \gamma\lt 1`$ and $`\nu\ne1/2`$, then $`C_{\gamma,\nu}\gt C_*(\gamma)`$.

**Theorem** (Sharp reliability cost of sublinear correlations) · `thm:reliability`

> Suppose $`0\lt \gamma\lt 1`$, $`0\lt \nu\lt 1`$, $`\nu\ne1/2`$, and
>
> ```math
> C_*(\gamma)\lt R\lt C_{\gamma,\nu}.
> ```
>
> If $`\Delta_n=o(n)`$ and $`\inf_{n\ge n_0}\Delta_n\gt 0`$ for some $`n_0`$, then
>
> ```math
> e^{\mathrm{opt}}_n(R,\Delta_n)=\Theta(\Delta_n/n),
>  \qquad
>  e^{\mathrm{opt}}_{n,\max}(R,\Delta_n)=\Theta(\Delta_n/n).
> ```
>
> Constants may depend on $`\gamma,\nu,R`$ and the positive lower bound for $`\Delta_n`$. In particular, every fixed positive total-correlation budget $`\Delta_n\equiv\Delta`$ gives optimal error $`\Theta(1/n)`$.

**Corollary** (Exact capacity with only local thermal data) · `cor:unrestricted`

> If $`0\lt \nu\lt 1`$ and the only bath restriction is $`\omega_j=\tau_\nu`$ for every $`j`$, the capacity is $`C_*(\gamma)`$ for both error criteria. If $`\nu=0`$ or $`1`$, the capacity is respectively $`C_{\gamma,0}=C_{\gamma,1}`$. Thus for $`0\lt \gamma\lt 1`$ the capacity has a strict discontinuity at either pure-state endpoint of the allowed local marginal.

**Proposition** (Explicit minimax lower bound) · `prop:finite`

> For $`0\lt \nu\lt 1`$, $`M\gt 1`$, and $`\Delta_n\ge0`$, every $`(n,M)`$ code obeys
>
> ```math
> \sup_{\omega\in\mathcal\Omega_n(\nu,\Delta_n)} e(\omega)
>  \ge
>  \min\!\left\lbrace m_\nu,\frac{\Delta_n}{nK_\nu}\right\rbrace
>  \left[1-\frac{nC_*(\gamma)+1}{\log_2M}\right]_+.
> ```
>
> The same right-hand side is a lower bound on worst-case maximal error.

<sub>Also in `companion/correlated_baths.tex`, not listed: 5 lemmas.</sub>

## research_theorems_2026-11-30

**Integer Structure Makes Gaussian Causality Identifiable — Exact polynomial-time discovery, lattice unmixing, and a sharp stability gap** — [`causal_lattice/causal_lattice.tex`](research_theorems_2026-11-30/causal_lattice/causal_lattice.tex)

**Computably Enumerable Degrees in Finite-Mode Thermal Equilibrium — A degree-seven polynomial realization with a fixed vacuum, fixed energy levels, and unit spectral gap** — [`thermal_degrees/thermal_degrees.tex`](research_theorems_2026-11-30/thermal_degrees/thermal_degrees.tex)

Packet notes: [`README.md`](research_theorems_2026-11-30/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported single-fold representation theorem, SF) `thm:sf`.

### `causal_lattice/causal_lattice.tex`

**Theorem** (Exact discovery and recognition) · `thm:main`

> For every positive definite real covariance matrix $`\Sigma`$, there is at most one pair $`(B,D)`$ satisfying [eq:model]–[eq:A]. For rational positive definite $`\Sigma`$, a deterministic classical algorithm recognizes whether such a pair exists and, if it does, returns it exactly. The algorithm uses $`O(n^3)`$ rational arithmetic operations and has polynomial bit complexity in the binary length of $`\Sigma`$.

**Theorem** (Covariance unmixing for unimodular mixtures) · `thm:ica`

> Let $`X=AZ`$, with $`A\in\mathrm{GL}_n(\mathbb Z)`$ and positive diagonal $`\mathop{\mathrm{Cov}}(Z)`$. The covariance of $`X`$ identifies $`A`$ up to signed permutation of its columns. If that covariance is rational, the imported orthogonal decomposition theorem recovers such a matrix $`A`$ within [eq:quantum] quantum time, with success probability at least $`1-\eta`$. Gaussian sources are allowed.

**Theorem** (Sharp integer separation) · `thm:gap`

> Suppose $`\Sigma=ADA^{\mathsf T}`$, where $`A\in\mathrm{GL}_n(\mathbb Z)`$, $`D=\mathop{\mathrm{diag}}(d_i)\gt 0`$, and $`\kappa=\max_i d_i/\min_i d_i`$. Then
>
> ```math
> H_\Sigma(W)=1 \quad\text{if }WA\text{ is a signed permutation},
> ```
>
> whereas every other $`W\in\mathrm{GL}_n(\mathbb Z)`$ satisfies
>
> ```math
> H_\Sigma(W)\ge1+\frac1\kappa.
> ```
>
> For every $`\kappa\ge1`$ this bound is attained in dimension two.

**Theorem** (Uniform stability over all integer bases) · `thm:stable`

> Under the assumptions of Theorem [thm:gap], suppose
>
> ```math
> (1-\alpha)\Sigma\preceq\widehat\Sigma\preceq(1+\alpha)\Sigma,
>  \qquad 0\lt \alpha\lt 1,
> ```
>
> and
>
> ```math
> \left(\frac{1+\alpha}{1-\alpha}\right)^n\lt 1+\frac1\kappa.
> ```
>
> Then the minimizers of $`\prod_i(W\widehat\Sigma W^{\mathsf T})_{ii}`$ over $`W\in\mathrm{GL}_n(\mathbb Z)`$ are exactly $`W=PA^{-1}`$ for signed permutation matrices $`P`$. The sufficient choice $`\alpha\le1/(8n\kappa)`$ satisfies [eq:condition].

**Corollary** (Statistical identification without a covariance grid) · `cor:sample-score`

> In the Gaussian mixture model of Theorem [thm:ica], the correct source basis is the unique product-variance minimizer up to signed permutation, with probability at least $`1-\delta`$, if
>
> ```math
> M\ge2048n^2\kappa^2\left(n\log9+\log\frac2\delta\right).
> ```
>
> In the integer causal subclass, the corresponding acyclic integer maximum-likelihood estimator is exactly the true coefficient matrix.

**Corollary** (Polynomial-time recovery with a known denominator) · `cor:rounding`

> Suppose the integer causal model is Gaussian, and a known positive integer $`q`$ satisfies $`q\Sigma\in\mathbb Z^{n\times n}`$. Let a known $`V`$ satisfy $`V\ge\max_i\Sigma_{ii}`$. If
>
> ```math
> M\ge512q^2V^2\left(n\log9+\log\frac2\delta\right),
> ```
>
> then rounding every entry of $`q\widehat\Sigma`$ to the nearest integer recovers $`q\Sigma`$ with probability at least $`1-\delta`$. The algorithm of Theorem [thm:main] then recovers $`(B,D)`$ exactly in polynomial time after the empirical covariance has been computed.

<sub>Also in `causal_lattice/causal_lattice.tex`, not listed: 4 lemmas, 1 remark.</sub>

### `thermal_degrees/thermal_degrees.tex`

**Theorem** (Thermal degree realization) · `thm:main`

> Assuming SF, there exist $`d\geq1`$ and a single integer polynomial $`h(e;s,a,\mathbf y)`$ of total degree at most seven, including the parameter $`e`$ in the degree count, with the following properties. For $`D=d+2`$, let $`H_e`$ be its diagonal realization on $`\ell^2(\mathbb N_0^D)`$ in the bosonic occupation basis.
>
> **(i)** $`H_e`$ is nonnegative and self-adjoint, and finite-support vectors form an operator core. Its unique ground state is the all-zero occupation vector, with ground energy zero.
>
> **(ii)** $`\mathop{\mathrm{spec}}(H_e)=\mathbb N_0`$ as a set. Every eigenvalue has finite multiplicity, and the exact spectral gap is one.
>
> **(iii)** Writing $`\mathcal N_e(E)`$ for the number of eigenstates of energy at most $`E`$, counted with multiplicity,
>
> ```math
> \mathcal N_e(E)\leq
>  \binom{\lfloor E\rfloor+D}{D}+\left\lfloor\frac E4\right\rfloor
>  \qquad(E\geq0).
> ```
>
> In particular $`H_e`$ has compact resolvent.
>
> **(iv)** $`Z_e(\beta)=\mathop{\mathrm{Tr}}(e^{-\beta H_e})`$ is finite for every real $`\beta\gt 0`$ and extends holomorphically to $`\Re\beta\gt 0`$. All moments of $`H_e`$ in its positive-temperature Gibbs state are finite.
>
> **(v)** For every positive computable $`\beta`$,
>
> ```math
> \mathop{\mathrm{deg}}_{\mathrm T} Z_e(\beta)=\mathop{\mathrm{deg}}_{\mathrm T} W_e.
> ```
>
> The reductions are uniform in $`e`$ and in a computable name of $`\beta\gt 0`$, with the fixed polynomial hard-coded.
>
> **(vi)** The free energy, the joint vacuum probability, and the Gibbs expectation of the one-mode projection $`J=\mathbf 1_{\lbrace N_s=0\rbrace }`$ have the same degree as $`W_e`$.

*Proof uses an imported input. Assumes imported single-fold theorem (thm:sf, accepted); proved in Hamiltonian, degree sections.*

**Proposition** (Where the information is stored) · `prop:mult`

> Let $`m_e(k)`$ be the multiplicity of the energy $`k\in\mathbb N_0`$. There is a uniformly computable integer-valued function $`b_e(k)`$ such that
>
> ```math
> m_e(k)=b_e(k)+
>  \begin{cases}
>  \mathbf 1_{\lbrace k/4-1\in W_e\rbrace },&k\geq4\text{ and }4\mid k,\\
>  0,&\text{otherwise}.
>  \end{cases}
> ```

**Proposition** (The degree classification is exhaustive) · `prop:classify`

> If $`(w_x)`$ is a uniformly computable sequence of nonnegative real weights on a computable countable set and $`\sum_x w_x\lt \infty`$, then the total sum has the Turing degree of a computably enumerable set. Consequently the family in Theorem [thm:main] realizes exactly all degrees possible for finite-valued partition functions of this kind.

**Theorem** (Robust degree realization) · `thm:robust`

> Let $`V`$ be diagonal in the occupation basis, with uniformly computable real entries $`v(x)`$ and a supplied computable bound $`M\geq0`$ such that $`|v(x)|\leq M`$. For every positive computable $`\beta`$,
>
> ```math
> \mathop{\mathrm{deg}}_{\mathrm T}\mathop{\mathrm{Tr}}(e^{-\beta(H_e+V)})=\mathop{\mathrm{deg}}_{\mathrm T} W_e.
> ```
>
> The heat trace is finite at every positive real inverse temperature, and $`H_e+V`$ has compact resolvent. If $`M\lt 1/2`$, its unique ground state is the same vacuum and its gap is at least $`1-2M`$. The expectation of $`J=\mathbf 1_{\lbrace N_s=0\rbrace }`$ still has degree $`\mathop{\mathrm{deg}}_{\mathrm T} W_e`$.

**Theorem** (No computable coercive occupation moment) · `thm:occupation`

> Suppose $`W_e`$ is not computable. For every real $`\beta\gt 0`$ and every computable nondecreasing unbounded function $`\phi:\mathbb N_0\to\mathbb N_0`$,
>
> ```math
> \mathop{\mathrm{Tr}}\bigl(\phi(N)e^{-\beta H_e}\bigr)=\infty.
> ```
>
> In particular the Gibbs mean total occupation is infinite, as are all its positive integer occupation moments. The same statement holds after a bounded computable diagonal perturbation.

**Proposition** (A finite coercive moment computes total mass) · `prop:moment`

> Let $`w(x)\geq0`$ be uniformly computable on $`\mathbb N_0^D`$. If, for some computable nondecreasing unbounded $`\phi:\mathbb N_0\to\mathbb N_0`$,
>
> ```math
> \sum_x \phi(N(x))w(x)\lt \infty,
> ```
>
> and the total mass is finite, then $`\sum_xw(x)`$ is a computable real. This is an existence statement; a moment bound need not be uniformly recoverable from the description of $`w`$.

**Theorem** (Regularization without gap closure) · `thm:regularize`

> For $`\mu\gt 0`$, define $`H_{e,\mu}=H_e+\mu N`$.
>
> **(i)** Its unique ground state remains the vacuum, and its exact gap is $`1+\mu`$.
>
> **(ii)** For positive computable $`\beta`$ and $`\mu`$, its partition function $`Z_{e,\mu}(\beta)`$ is computable uniformly in $`e,\beta,\mu`$. Every positive integer occupation moment is finite.
>
> **(iii)** For every real $`\beta\gt 0`$, $`Z_{e,\mu}(\beta)\uparrow Z_e(\beta)`$ as $`\mu\downarrow0`$. If $`W_e`$ is noncomputable and $`\beta`$ is positive computable, this convergence has no computable error modulus, even along $`\mu=2^{-j}`$.
>
> **(iv)** If $`W_e`$ is noncomputable, then for every real $`\beta\gt 0`$,
>
> ```math
> \left.\frac{d}{d\mu^+}Z_{e,\mu}(\beta)\right|_{\mu=0}=-\infty.
> ```

Stated in the paper but not proved there:

**Theorem** (Imported single-fold representation theorem, SF) · `thm:sf`

> For every computably enumerable set $`S\subseteq\mathbb N_0^n`$, $`n\geq1`$, there are $`m\geq1`$ and an integer polynomial $`P(\mathbf a,\mathbf w)`$ such that
>
> ```math
> \#\lbrace \mathbf w\in\mathbb N_0^m:P(\mathbf a,\mathbf w)=0\rbrace
>  =\begin{cases}1,&\mathbf a\in S,\\0,&\mathbf a\notin S.\end{cases}
> ```
>
> Uniqueness concerns the complete auxiliary tuple.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `thermal_degrees/thermal_degrees.tex`, not listed: 4 lemmas.</sub>

## schur_photon_complexity

**Symmetry, entanglement depth, and the cost of a photon coincidence** — [`main.tex`](schur_photon_complexity/main.tex)

Packet notes: [`README.md`](schur_photon_complexity/README.md).

**Theorem** (Sharp finite-dimensional floor) · `thm:dim`

> Let $`1\le k\le n`$, $`d\ge1`$, and write $`n=qd+r`$ with $`0\le r\lt d`$. With the convention $`\binom ak=0`$ for $`0\le a\lt k`$, set
>
> ```math
> L_{n,d,k}=
>  \frac{\binom{d+k-1}{k}}{d\binom nk}
>  \left((d-r)\binom qk+r\binom{q+1}k\right).
> ```
>
> Then $`\min_\rho A_k(\rho)=\min_\rho M_k(\rho)=L_{n,d,k}`$. A single mixed state attains both minima for every $`k`$. In particular, $`L_{n,d,k}\gt 0`$ exactly for $`k\le\lceil n/d\rceil`$.

**Proposition** (Rigidity of the averaged minimum) · `prop:dimrigidity`

> For $`2\le k\le\lceil n/d\rceil`$, a state satisfies $`A_k(\rho)=L_{n,d,k}`$ if and only if it is supported on the Schur–Weyl sector $`\lambda_*`$.

**Corollary** (A common label mode suffices) · `cor:commonmode`

> Let the common label Hilbert space have arbitrary dimension. Let $`\rho_i`$ be the one-slot marginals and $`R=\sum_{i=1}^n\rho_i`$. Then some subset $`S`$ of size $`\lceil\|R\|\rceil`$ has $`p_S\gt 0`$.

**Theorem** (Sharp bounds for a prescribed partition) · `thm:depth`

> Every state of partition type $`\mathbf m`$ obeys
>
> ```math
> M_k(\rho)\ \ge\ A_k(\rho)\ \ge\
>  \frac{e_k(\mathbf m)}{k!\binom nk}.
> ```
>
> For $`d\ge n`$ the right side is the exact minimum of both quantities. A single mixed state attains these minima for every $`1\le k\le n`$. For depth at most $`b`$, write $`n=ub+v`$, $`0\le v\lt b`$. The corresponding sharp expression for $`d\ge n`$ is
>
> ```math
> G_{n,b,k}=\frac{[z^k](1+bz)^u(1+vz)}{k!\binom nk}.
> ```
>
> Both lower bounds hold in every dimension.

**Corollary** (Optimal guaranteed order) · `cor:order`

> For $`1\le b\le n`$, $`d\ge1`$,
>
> ```math
> \min_{\rho\ b\text{-producible on }(\mathbb C^d)^{\otimes n}}\kappa(\rho)
>  =\left\lceil\frac{n}{\min(d,b)}\right\rceil.
> ```
>
> At this order $`k`$ some $`S`$ satisfies $`k!p_S\ge 1/\binom nk`$.

**Proposition** · `prop:pair`

> Let $`n\ge2`$, $`1\le b\le\min(d,n)`$, and $`n=ub+v`$, $`0\le v\lt b`$. Then every $`b`$\-producible state satisfies
>
> ```math
> A_2(\rho)\ge\frac12+
>  \frac{n^2/d-ub^2-v^2}{2n(n-1)}.
> ```
>
> Whenever $`d\mid n`$, equality is attained. Permutation averaging gives the same minimum for $`M_2`$ in this case.

**Theorem** (Column criterion) · `thm:column-class`

> For every $`d\ge\ell(\lambda)`$ the following are equivalent.
>
> **1\.** The state $`\omega_\lambda`$ is $`m`$\-separable.
>
> **2\.** The range of $`P_\lambda`$ contains a nonzero pure tensor $`v_1\otimes\cdots\otimes v_s`$ across blocks of sizes $`m_j`$.
>
> **3\.** The column heights $`\lambda'_1,\ldots,\lambda'_{\lambda_1}`$ can be grouped into $`s`$ disjoint sets of columns whose height sums are $`m_1,\ldots,m_s`$, respectively.

**Corollary** · `cor:vertex-depth`

> The entanglement depth of $`\omega_\lambda`$ is $`\ell(\lambda)`$. The largest number of blocks in a separability partition of $`\omega_\lambda`$ is $`\lambda_1`$.

**Corollary** (Which faces meet a separability class?) · `cor:sector-faces`

> Let $`A`$ be a nonempty set of permissible Schur labels. The face $`\mathop{\mathrm{conv}}\lbrace \omega_\lambda:\lambda\in A\rbrace`$ contains an $`m`$\-separable state if and only if some $`\lambda\in A`$ satisfies the column criterion for $`m`$. Equivalently, this condition decides whether *any* $`m`$\-separable state has its entire support in $`\bigoplus_{\lambda\in A}P_\lambda H^{\otimes n}`$.

**Corollary** (Complexity of deciding a specified partition) · `cor:vertex-npc`

> Given $`\lambda`$ by its list of column heights, $`d\ge\ell(\lambda)`$, and $`m`$ by its list of block sizes, deciding whether $`\omega_\lambda`$ is $`m`$\-separable is strongly NP-complete, even when all block sizes are equal.

**Theorem** (Exact permanent restriction) · `thm:restriction`

> Fix $`\rho`$ and any $`S`$ of size $`k`$ with $`p_S\gt 0`$. In both of the following input models, a division-free arithmetic circuit of size $`s`$ for this single probability on any nonempty open set of physical settings yields a circuit of size $`O(s+k^2+1)`$ for the generic $`k\times k`$ permanent over $`\mathbb C`$.
>
> **1\.** The inputs are the real and imaginary parts of all entries of $`U\in U(2n)`$.
>
> **2\.** The inputs are the real and imaginary entries of the local gates of a fixed circuit of $`2n^2`$ tunable two-mode unitaries, in two sweeps over the pairs of modes from different banks. Openness here is in the product space of those gates.
>
> The gate layout, occupied input ports, and specified output event depend only on $`n`$. The arithmetic circuit may use arbitrary constants depending on $`\rho`$ and $`n`$.

**Corollary** (Cost of a fixed coincidence) · `cor:lower`

> Let $`k=\kappa(\rho)`$, or take the guaranteed order in Corollary [cor:order]. For sufficiently large $`k`$, the permanent bound formalized in Anthropic's repository [anth] gives
>
> ```math
> s\ \ge\ \exp\!\left(\Omega\big((\log k)^{4/3}\big)\right).
> ```
>
> Using the quantitative theorem of OpenAI's November 24 manuscript [oai] gives
>
> ```math
> s\ \ge\ \exp\!\left(\Omega\!\left(\frac{(\log k)^2}{(\log\log k)^2}\right)\right).
> ```
>
> These estimates apply to the exact model and the formal approximation model just specified.

**Theorem** (Physical phase interpolation) · `thm:physical`

> Let $`w=k!p_S\gt 0`$ be the coefficient for a fixed $`k`$\-subset $`S`$. For any $`k\times k`$ zero–one matrix $`B`$, one may recover $`\mathop{\mathrm{per}}(B)`$ from $`2k+1`$ values of the fixed collision probability if $`w`$ is known. A further $`2k+1`$ calibration values suffice if it is unknown. With $`\alpha=1/(4k)`$, additive error at most
>
> ```math
> \varepsilon=\frac{\alpha^{2k}}{8(1+k!)\binom nk}
> ```
>
> per probability suffices when $`S`$ is chosen as in Corollary [cor:order]. Thus $`O(k\log(2n))`$ fractional bits of oracle precision suffice.

**Theorem** (Finding the subset from the same detector event) · `thm:selection`

> Suppose $`k\le\lceil n/\min(d,b)\rceil`$ and $`\rho`$ is any fixed $`b`$\-producible state on $`(\mathbb C^d)^{\otimes n}`$. There is a deterministic procedure to recover the permanent of any given $`k\times k`$ zero–one matrix using $`O(n^4)`$ evaluations of the same collision event at lossless interferometers. It requires $`O(n\log(2n))`$ fractional bits of accuracy per evaluation. The input to the procedure is $`n,k`$ and the matrix. The internal density matrix and a list of suitable slots are both unnecessary.

<sub>Also in `main.tex`, not listed: 1 lemma.</sub>

## sextic-prime-densities

**How often can two sextic fields look alike? — Sharp prime-density thresholds for fixed points and splitting types** — [`paper.tex`](sextic-prime-densities/paper.tex)

Packet notes: [`README.md`](sextic-prime-densities/README.md).

**Theorem** · `thm:main`

> For nonisomorphic degree-six fields over $`\mathbb Q`$ one has
>
> ```math
> \delta_1\ge\tfrac19,\qquad \delta_{\rm type}\ge\tfrac18.
> ```
>
> If $`\delta_1\lt 1/8`$, then $`\delta_1=1/9`$ and $`\delta_{\rm type}\in\lbrace 2/9,4/9\rbrace`$. Under coordinatewise comparison the set of all such pairs of densities has exactly two minimal elements,
>
> ```math
> (1/9,2/9)\qquad\text{and}\qquad(1/8,1/8).
> ```
>
> Both are attained by totally real fields. The least possible degree of the compositum of the two normal closures at the minimum of $`\delta_1`$ is $`36`$. At the minimum of $`\delta_{\rm type}`$ it is $`48`$.

**Corollary**

> Among nonisomorphic sextic fields with the same normal closure the two discrepancies are simultaneously at least $`2/9`$. A totally real pair attains $`(2/9,2/9)`$.

**Theorem**

> Fix $`r\ge2`$, a finite set of rational primes $`S`$, and either of the two minimal pairs of Theorem [thm:main]. There are $`r`$ pairwise nonisomorphic totally real sextic fields with that same pair of densities for every two of them. Every prime in $`S`$ splits completely in every field of the family.
