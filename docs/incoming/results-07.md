# Incoming results, part 7 of 7

Theorem, proposition and corollary statements from the packets `turing_complete_bosonic_thermodynamics_2026-11-30` to `weighted_range_quantile_research`. [`README.md`](README.md) explains how they were extracted and what the proof notes mean.

## turing_complete_bosonic_thermodynamics_2026-11-30

**Turing-complete thermodynamics in fixed-degree bosonic systems — A realization theorem from single-fold Diophantine representations** — [`paper.tex`](turing_complete_bosonic_thermodynamics_2026-11-30/paper.tex)

Packet notes: [`README.md`](turing_complete_bosonic_thermodynamics_2026-11-30/README.md).

**Theorem** (Uniform realization of c.e. degrees) · `thm:main`

> Assume Accepted Input [input:sf]. There exist a fixed integer $`R\ge1`$ and a computable sequence of integer polynomials
>
> ```math
> h_a\in\mathbb Z[X_1,\ldots,X_R],\qquad \deg h_a\le5,
> ```
>
> with the following properties. Let $`H_a=h_a(N_1,\ldots,N_R)`$, initially on finite-support vectors and then closed.
>
> **(i)** $`H_a`$ is nonnegative and self-adjoint. Its unique ground state is $`\lvert \mathbf0\rangle`$, its ground energy is zero, and its spectral gap is *exactly* one.
>
> **(ii)** Its spectrum consists of nonnegative integers with finite multiplicities, its resolvent is compact, and, counting multiplicities,
>
> ```math
> \#\{\lambda(H_a)\le L\}
>  \le 1+\lfloor L\rfloor+
>  \binom{\lfloor L/(2R)\rfloor+R}{R}\qquad(L\ge0).
> ```
>
> The bound is independent of $`a`$.
>
> **(iii)** The partition function $`Z_a(\beta)=\mathop{\mathrm{Tr}}(e^{-\beta H_a})`$ is finite for every real $`\beta>0`$ and extends holomorphically to $`\Re\beta>0`$. For every *computable* real $`\beta>0`$,
>
> ```math
> Z_a(\beta)\equiv_{\mathrm T} W_a.
> ```
>
> The same degree is realized by the free energy $`-\beta^{-1}\log Z_a(\beta)`$, the thermal probability of the vacuum, and the thermal probability that one designated oscillator mode is empty.
>
> **(iv)** For every computable real time $`t`$, the map $`\psi\mapsto e^{-itH_a}\psi`$ is computable on computable $`\ell^2`$ vectors, uniformly in $`a`$. The same holds for the unnormalized heat action $`\psi\mapsto e^{-\beta H_a}\psi`$ for computable $`\beta>0`$.
>
> The polynomials have degree at most ten when expressed as operator words in the usual creation and annihilation operators.

*Proof uses an imported input. Assumes accepted single-fold representation theorem (input:sf); proofs in core and consequences sections.*

**Theorem** · `thm:regularize`

> For every computable $`\varepsilon>0`$, the partition function of
>
> ```math
> H_{a,\varepsilon}=H_a+\varepsilon\mathcal N
> ```
>
> is computable, uniformly in $`a,\varepsilon`$ and computable $`\beta>0`$. For every real $`\varepsilon\ge0`$, the vacuum remains the unique ground state and the gap is at least one. At fixed $`\beta>0`$,
>
> ```math
> Z_{a,\varepsilon}(\beta)\uparrow Z_a(\beta)
>                               \quad(\varepsilon\downarrow0).
> ```
>
> If $`W_a`$ is undecidable, this convergence has no computable modulus along $`\varepsilon=2^{-j}`$ at any computable $`\beta>0`$.

**Corollary** · `cor:arithmetic`

> There is a fixed finite $`R`$ and a computable family $`h_a\in\mathbb Z[X_1,\ldots,X_R]`$ of degree at most five such that $`h_a\ge0`$ on $`\mathbb N^R`$, its only zero is the known origin, every sublevel set is finite, and the function
>
> ```math
> L\longmapsto\#\{\mathbf n\in\mathbb N^R:h_a(\mathbf n)\le L\},
>                                 \qquad L\in\mathbb N,
> ```
>
> has Turing degree exactly $`W_a`$. The uniform polynomial bound [eq:count-bound] applies to its values.

**Theorem** · `thm:robust`

> The number of modes is fixed and $`\deg d_m\le5`$. Every $`D_m`$ is nonnegative, essentially self-adjoint on finite-support vectors, has compact resolvent and a unique ground state, and has gap at least one. Its ground energy is $`0`$ if $`m\in K`$ and $`1`$ otherwise.
>
> For every bounded self-adjoint $`V_m`$ with $`\lVert V_m\rVert\le1/8`$, $`G_m=D_m+V_m`$ has compact resolvent, a unique ground state and gap at least $`3/4`$. Moreover,
>
> ```math
> \begin{array}{c|c|c}
>  & \lambda_0(G_m) & \mathop{\mathrm{Tr}}(e^{-2G_m})\\ \hline
> m\in K & [-1/8,1/8] & >3/4\\
> m\notin K & [7/8,9/8] & <1/4 .
> \end{array}
> ```
>
> For any computably specified such perturbation family, an algorithm approximating this heat trace with absolute error at most $`1/8`$ for all $`m`$ would decide $`K`$.

<sub>Also in `paper.tex`, not listed: 1 accepted input, 3 lemmas, 1 remark.</sub>

## twist-ranks-and-split-forests

**The forest below a growing split level — A sharp threshold and a joint size and height law for quadratic preimages at primes** — [`split-forests.tex`](twist-ranks-and-split-forests/split-forests.tex)

**Perfect matchings as densities of Mordell–Weil ranks — An inverse theorem for simultaneous quadratic twists** — [`twist-ranks.tex`](twist-ranks-and-split-forests/twist-ranks.tex)

Packet notes: [`README.md`](twist-ranks-and-split-forests/README.md).

### `split-forests.tex`

**Theorem** (Sharp conditioning threshold) · `thm:main`

> Assume the extended Riemann hypothesis for the Dedekind zeta functions of totally real fields as stated by Axiom Math [axiom]. Uniformly for $`1\le r=2^h\le\sqrt{\log X}`$ and sufficiently large $`X`$, the conditioning set has cardinality
>
> ```math
> 2^{1-r}\mathop{\mathrm{Li}}(X)(1+O_c(X^{-1/4})),\qquad
>           \mathop{\mathrm{Li}}(X)=\int_2^X\frac{du}{\log u},
> ```
>
> and $`\|\nu_{X,h}-\mu^{\otimes r}\|_{\rm TV}\asymp_c r/\sqrt{\log X}`$. For all $`r`$ for which the conditioning set is nonempty, this distance is $`\gg\min(1,r/\sqrt{\log X})`$ for large $`X`$. It tends to one if $`r/\sqrt{\log X}\to\infty`$ along such a sequence.

*Proof uses an imported input. Assumes ERH for totally real Dedekind zeta (Axiom Math) and Stoll's full-image result; proved in counting sections.*

**Corollary** (Joint size and height law) · `cor:joint`

> Suppose $`r\to\infty`$ with $`r=o(\sqrt{\log X})`$. Under the hypotheses of Theorem [thm:main], for $`y>0`$ and $`s>0`$,
>
> ```math
> \mathbb E_{\nu_{X,h}}\!\left[
>  e^{-sS/r^2}\mathbf1_{\{H/r<y\}}\right]
>        \longrightarrow
>   \exp\!\left[-\sqrt{2s}\,\coth\!\left(y\sqrt{s/2}\right)\right].
> ```
>
> In particular, $`S/r^2`$ converges to the one-sided Lévy law with Laplace transform $`\exp(-\sqrt{2s})`$, and $`H/r`$ has limiting distribution function $`\exp(-2/y)`$ for $`y>0`$. The probability of an infinite forest tends to zero.

*Proof uses an imported input. Derived in "joint transform" section under hypotheses of Theorem main (ERH input).*

### `twist-ranks.tex`

**Theorem** (Classification and realization) · `thm:main`

> Let $`E_1,\ldots,E_m/\mathbb Q`$ have conductors $`N_1,\ldots,N_m`$ and global root numbers $`w_i`$. Put $`M=\prod_i N_i`$. Index columns by primes $`p\mid M`$, and set
>
> ```math
> B_{ip}=v_p(N_i)\bmod 2,\qquad (-1)^{a_i}=w_i .
> ```
>
> On $`\mathcal D_M(X)`$ the vector $`(\mathop{\mathrm{rank}} E_i^{(d)}(\mathbb Q))_{1\le i\le m}`$ converges in law to the uniform distribution on $`a+\mathop{\mathrm{im}} B`$. Its entries agree with their analytic ranks on a common set of relative density one.
>
> Conversely, for every nonempty affine code $`A\subseteq\mathbb F_2^m`$ there are pairwise nonisogenous elliptic curves over $`\overline\mathbb Q`$, defined over $`\mathbb Q`$, with good reduction at $`2`$ and $`3`$, for which this law is uniform on $`A`$. In this construction $`M`$ is odd and the condition $`(D(d),M)=1`$ reduces to $`(d,M)=1`$.

*Proof uses an imported input. Forward direction takes Goldfeld density theorem (OpenAI) as input; reverse construction proved here.*

**Proposition** · `prop:all`

> Let $`S`$ consist of $`2`$ and the primes of $`M`$. For each squarefree product $`h`$ of a subset of $`S`$ and each $`s=\pm1`$, form $`E_{i,h,s}=E_i^{(hs)}`$. Let $`B^{h,s}_{ip}=v_p(N(E_{i,h,s}))\bmod2`$ for $`p\in S`$ and $`(-1)^{a^{h,s}_i}=s\,w(E_{i,h,s})`$. The full limiting distribution is the mixture of the uniform laws on $`a^{h,s}+\mathop{\mathrm{im}} B^{h,s}`$ with respective masses
>
> ```math
> \lambda_{h,s}=\frac12\prod_{p\mid h}\frac{1}{p+1}
>                       \prod_{p\in S,\ p\nmid h}\frac{p}{p+1}.
> ```

**Corollary** (Approximation on all positive twists) · `cor:tv`

> For every nonempty affine code $`A\subseteq\mathbb F_2^m`$ and every $`\eta>0`$, there are $`m`$ pairwise geometrically nonisogenous rational elliptic curves such that, when *all* positive squarefree $`d`$ are counted, the limiting law of their joint ranks has total variation distance less than $`\eta`$ from the uniform law on $`A`$.

**Corollary** (Ranks and BSD for products)

> Assume also the low-Selmer-corank leading-coefficient theorem in [bsd]. For $`A=a+\mathop{\mathrm{im}} B`$ as in Theorem [thm:main], and $`P=\prod_{i=1}^{m} E_i`$, the limiting probability that $`P^{(d)}(\mathbb Q)`$ has rank $`r`$ is
>
> ```math
> |A|^{-1}\#\{v\in A:\mathop{\mathrm{wt}}(v)=r\}.
> ```
>
> The full Birch–Swinnerton-Dyer leading-coefficient formula and finiteness of the Tate–Shafarevich group hold for the product and every subproduct on a common relative-density-one set.

**Theorem** (Perfect matchings among simultaneous twists) · `thm:matching`

> For these pairwise geometrically nonisogenous curves,
>
> ```math
> F_{\mu,n}(X)=2^{-h}\mathop{\mathrm{per}}(X).
> ```
>
> The relative density of twists of total Mordell–Weil rank $`n`$ equals $`n!\,2^{-h}`$. Conditional on that event, the rank-one factors converge in distribution to a uniformly random perfect matching of the complete bipartite graph $`K_{n,n}`$. For any bipartite graph $`G`$ on these two labeled vertex sets, the relative density of total-rank-$`n`$ twists whose positive-rank factors are edges of $`G`$ is $`2^{-h}`$ times the number of perfect matchings of $`G`$.

**Corollary** (Counting matchings by the rank of one product) · `cor:rankcount`

> One fixed tuple of $`n^2`$ curves suffices for every bipartite graph $`G`$ on the given vertex sets. Form
>
> ```math
> A_{n,G}=\prod_{i,j} E_{ij}^{\,m_{ij}},\qquad
>  m_{ij}=\begin{cases}1&(i,j)\in E(G),\\2&(i,j)\notin E(G).\end{cases}
> ```
>
> On admissible twists the relative density of the single event $`\mathop{\mathrm{rank}} A_{n,G}^{(d)}(\mathbb Q)=n`$ equals $`2^{-h}\,\#\mathrm{PM}(G)`$, where $`\#\mathrm{PM}(G)`$ denotes the number of perfect matchings. The tuple may also be chosen so that the density $`\delta_G`$ of this same event among *all* positive squarefree twists satisfies, simultaneously for every $`G`$,
>
> ```math
> |2^h\delta_G-\#\mathrm{PM}(G)|<\tfrac14 .
> ```
>
> In particular, rounding recovers the integer matching count from one scalar rank density.

**Corollary** (Circuit hardness without excluding conductor primes) · `cor:allhard`

> For every sufficiently large $`n`$ there are $`n^2`$ pairwise geometrically nonisogenous curves over $`\mathbb Q`$ for which the rank-$`n`$ polynomial on *all* positive squarefree twists requires $`\exp(\Omega((\log n)^{4/3}))`$ gates, even in the border model. The same curves give this order of lower bound for their full limiting rank polynomial.

## undecidable_polynomial_inversion

**Undecidable inversion of injective birational polynomial maps — Degree-five nonnegative self-maps, degree-three signed maps, and universal scalar polynomial injections** — [`polynomial_inversion.tex`](undecidable_polynomial_inversion/polynomial_inversion.tex)

Packet notes: [`README.md`](undecidable_polynomial_inversion/README.md).

**Theorem** (Quintic image theorem) · `thm:quintic`

> Assume (SF). For every c.e. set $`S\subseteq\mathbb N`$ there are $`d\geq 3`$ and an integer polynomial map $`F:\mathbb A^d\to\mathbb A^d`$ of degree at most five with these properties.
>
> **(i)** $`F(\mathbb N^d)\subseteq\mathbb N^d`$, and its restriction to $`\mathbb N^d`$ is injective.
>
> **(ii)** With $`\iota(a)=(a,0,\ldots,0)`$, one has $`F(\mathbb N^d)\cap\iota(\mathbb N)=\iota(S)`$.
>
> **(iii)** $`F`$ is birational over $`\mathbb Q`$. It is an isomorphism between explicitly specified principal open subsets. Its exceptional source hypersurface is smooth, and its image is the coordinate line containing $`\iota(\mathbb N)`$.
>
> **(iv)** On $`\mathbb N^d\setminus\iota(\mathbb N)`$, image membership and inversion when a preimage exists are computable in polynomial time.
>
> In particular, for a fixed c.e.-complete set $`S`$, a single fixed quintic self-map has c.e.-complete image under polynomial-time many-one reductions when $`S`$ is chosen polynomial-time c.e.-complete. The reduction from $`S`$ is simply $`a\mapsto\iota(a)`$.

**Theorem** (Cubic signed image theorem) · `thm:cubic`

> Assume (SF). For every c.e. $`S\subseteq\mathbb N`$ there is an integer polynomial birational self-map $`G`$ of $`\mathbb A^D`$ of degree at most three whose restriction $`G:\mathbb N^D\to\mathbb Z^D`$ is injective, with $`G(\mathbb N^D)\cap\iota(\mathbb N)=\iota(S)`$. On the complement of the coordinate ray in $`\mathbb Z^D`$ its image is polynomial-time decidable, and inversion there, when possible, is polynomial-time computable.

**Theorem** (Scalar square-slice theorem) · `thm:scalar`

> Assume (SF). For every c.e. $`S\subseteq\mathbb N`$ there is a single integer polynomial $`H:\mathbb N^{m+1}\to\mathbb N`$, injective on its entire domain, such that
>
> ```math
> H(\mathbb N^{m+1})\cap\{a^2:a\in\mathbb N\}=\{a^2:a\in S\}.
> ```
>
> On nonsquares, its image is polynomial-time decidable and inversion when possible is polynomial-time computable. For nontrivial $`S`$, the image and $`S`$ are polynomial-time many-one equivalent. The polynomial can also be chosen to take nonnegative values on the whole real space.

**Proposition** (Equivalent reformulations) · `prop:equiv`

> Over ordinary classical mathematics with computability theory, (SF) is equivalent to any one of the following existence statements, even without the additional bit-time or degree restrictions in the reverse direction:
>
> **(a)** An integer polynomial injection on a fixed natural lattice into itself has intersection with the coordinate ray exactly $`\iota(U)`$.
>
> **(b)** An integer polynomial injection on a fixed natural lattice into a signed integer lattice has intersection with the coordinate ray exactly $`\iota(U)`$.
>
> **(c)** An integer scalar polynomial injection on a fixed natural lattice has intersection with the squares exactly $`\{a^2:a\in U\}`$.

**Theorem** (Busy-Beaver-type inverse height) · `thm:growth`

> Under (SF), the fixed maps $`F,G,H`$ for the halting set $`U`$ can be chosen so that, for each map $`T`$, the function
>
> ```math
> B_T(N)=\max\bigl(\{\|x\|_\infty:x\in\mathbb N^{\dim(\mathrm{source})},
>                         \ \|T(x)\|_\infty\leq N\}\cup\{0\}\bigr)
> ```
>
> is finite for every $`N`$, has the Turing degree of the halting problem, and eventually strictly exceeds every total computable function $`f:\mathbb N\to\mathbb N`$. For scalar outputs the norm is absolute value.

**Corollary** (No computable total inverse extension)

> For any of the fixed universal maps above, there is no total computable function on the target lattice that agrees with the inverse on the image. There is a partial computable inverse, but no total recursive uniform bound on its running time as a function of the target bit length on promised image inputs, in the standard explicit-output Turing model.

<sub>Also in `polynomial_inversion.tex`, not listed: 2 lemmas, 1 remark.</sub>

## universal_arithmetic_tower

**A universal multiquadratic tower with exact rank growth and persistent BSD defects — Simultaneous low-rank character components, effective Northcott bounds, and real/CM subfields** — [`tower.tex`](universal_arithmetic_tower/tower.tex)

Packet notes: [`README.md`](universal_arithmetic_tower/README.md).

**Theorem** (Universal tower) · `thm:main`

> Let $`S`$ be a finite set of rational primes and $`\mathcal F`$ any finite list of elliptic curves over $`\mathbb Q`$. Under Inputs G and B in Section [sec:inputs], there is a computable sequence of pairwise coprime negative squarefree integers $`d_i<-1`$, all congruent to $`1\pmod 8`$, such that, for
>
> ```math
> K_0=\mathbb Q,\quad K_i=\mathbb Q(\sqrt{d_1},\ldots,\sqrt{d_i}),\quad K_\infty=\bigcup_{i\ge0}K_i,
> ```
>
> the following hold.
>
> **1\.** $`[K_i:\mathbb Q]=2^i`$. Every $`p\in S`$ splits completely in every $`K_i`$. For each rational prime $`p`$, every place above $`p`$ splits completely in $`K_i/K_{i-1}`$ whenever $`i\ge p`$. For each $`\alpha\in K_i\setminus K_{i-1}`$, $`h_2(\alpha)>i`$. Membership in $`K_\infty`$ for algebraic numbers is decidable, and bounded-height subsets have effective finite lists.
>
> **2\.** For every $`E/\mathbb Q`$ there is an effectively selectable $`j=j(E)\ge1`$ (with $`j=1`$ for $`E\in\mathcal F`$) such that every quadratic character component indexed by a squareclass $`b`$ of $`K_\infty`$ not already in $`K_{j-1}`$ is a rational twist $`E^{(b)}`$ of analytic and algebraic rank $`0`$ or $`1`$ satisfying full BSD. This includes finiteness of the entire Tate–Shafarevich group of that component.
>
> **3\.** There are integers $`c_E^{\rm alg},c_E^{\rm an}`$ such that for *every* finite $`K_j\subseteq L\subseteq K_\infty`$,
>
> ```math
> r(E/L)=\frac{[L:\mathbb Q]}{2}+c_E^{\rm alg},\qquad
>  a(E/L)=\frac{[L:\mathbb Q]}{2}+c_E^{\rm an}.
> ```
>
> They are explicitly $`r(E/K_j)-2^{j-1}`$ and $`a(E/K_j)-2^{j-1}`$; no claim that the unknown early ranks are algorithmically computable is needed.
>
> **4\.** On the same set of finite fields, rank equality and finiteness of $`\mathop{\mathrm{Sha}}\nolimits(E/L)`$ each hold if and only if they hold over $`K_j`$. If both hold, the analytic-to-arithmetic BSD ratio is independent of $`L`$. In particular full BSD holds over $`L`$ if and only if it holds over $`K_j`$.
>
> **5\.** $`E(K_\infty)`$ is isomorphic as an abelian group to its finite torsion subgroup direct sum $`\bigoplus_{n\ge1}\mathbb Z`$.

*Proof uses an imported input. Under Inputs G (Goldfeld) and B (exact low-corank BSD), both imported OpenAI preprints; proof sections follow.*

**Corollary** (Exact BSD over fields of unbounded degree) · `cor:initial`

> In the theorem, suppose every $`E\in\mathcal F`$ has $`a(E/\mathbb Q)\le1`$. Then full BSD holds for every such $`E`$ over *every* finite subfield $`L\subset K_\infty`$, even if $`L`$ does not contain $`K_1`$. Furthermore
>
> ```math
> r(E/L)=a(E/L)=
>  \begin{cases}
>  [L:\mathbb Q]r(E/\mathbb Q), & L\text{ totally real},\\
>  [L:\mathbb Q]/2, & L\text{ totally imaginary}.
>  \end{cases}
> ```
>
> In particular the maximal totally real subfield $`K_\infty^+`$ has finite $`E(K_\infty^+)`$ for every rank-zero member of $`\mathcal F`$, and infinite rank for every rank-one member. The same rank-zero curves have infinite rank over $`K_\infty`$.

*Proof uses an imported input. Deduced from thm:main (Inputs G and B) in section on exact rank laws.*

**Corollary** (Simultaneous ERH and BSD) · `cor:erh`

> Assume also the AxiomMath result for totally real and CM fields. Every finite $`L\subset K_\infty`$ has no zeros of its Dedekind zeta function in $`\Re s>1/2`$ (with the pole at $`1`$ understood). The same zero-free conclusion holds for the norm-composed Dirichlet twists specified in that repository. Thus the fields in Corollary [cor:initial] simultaneously satisfy the stated extended Riemann hypothesis and exact BSD for the prescribed curves, with arbitrarily large ranks on imaginary subfields.

*Proof uses an imported input. Needs Inputs G, B plus Input Z (AxiomMath ERH); short proof in final section.*

<sub>Also in `tower.tex`, not listed: 2 lemmas.</sub>

## universal_multiquadratic_tower

**A universal multiquadratic tower with exact half-degree elliptic rank growth, Northcott property, and eventual BSD control** — [`universal_tower.tex`](universal_multiquadratic_tower/universal_tower.tex)

Packet notes: [`README.md`](universal_multiquadratic_tower/README.md).

**Theorem** (Universal tower) · `thm:main`

> There are independent classes $`d_1,d_2,\ldots\in V`$, represented by signed squarefree integers, with $`d_1<0`$ and $`d_i>0`$ for $`i>1`$. Set $`V_n=\langle d_1,\ldots,d_n\rangle`$, $`K_n=F(V_n)`$, $`V_\infty=\bigcup_n V_n`$, and $`K=\bigcup_nK_n`$. Then:
>
> **(a)** $`K`$ has the Northcott property. For every prime $`p`$, its completion at any place over $`p`$ is the compositum of all quadratic extensions of $`\mathbb Q_p`$ (degree $`4`$ for odd $`p`$, $`8`$ for $`p=2`$). More strongly, for each finite set $`S`$ of primes, the map
>
> ```math
> V_\infty\longrightarrow \{\pm1\}\times\prod_{p\in S}\mathbb Q_p^\times/\mathbb Q_p^{\times2}
> ```
>
> is onto.
>
> **(b)** For every $`E/\mathbb Q`$, there is an $`N=N(E)\ge 1`$ such that $`E^u`$ is good for all $`u\in V_\infty\setminus V_N`$. For every finite-dimensional $`W`$ with $`V_N\subseteq W\subset V_\infty`$, precisely half its characters $`u`$ have $`w(E^u)=-1`$.
>
> **(c)** With $`F=F(W)`$ in (b), there are integers $`c_E,b_E`$ independent of $`F`$ such that
>
> ```math
> \begin{aligned}
> \mathop{\mathrm{rank}} E(F)&=\tfrac12[F:\mathbb Q]+c_E,\\
>  \mathop{\mathrm{ord}}_{s=1}L(E/F,s)&=\tfrac12[F:\mathbb Q]+b_E.
> \end{aligned}
> ```
>
> One may take $`c_E=\mathop{\mathrm{rank}} E(K_N)-2^{N-1}`$ and $`b_E=\mathop{\mathrm{ord}}_{s=1}L(E/K_N,s)-2^{N-1}`$.
>
> **(d)** In the same range of $`F`$, finiteness of $`\mathop{\mathrm{Sha}}(E/F)`$ is equivalent to that of $`\mathop{\mathrm{Sha}}(E/K_N)`$; rank agreement is equivalent at the two levels; and the full BSD assertion is equivalent at the two levels. For every odd prime $`\ell`$, the $`\ell`$\-primary Tate–Shafarevich group over $`F`$ decomposes as the direct sum of the corresponding groups of $`E^u/\mathbb Q`$, $`u\in W`$.
>
> **(e)** $`E(K)\simeq E(K)_{\rm tors}\oplus\mathbb Z^{(\aleph_0)}`$ for every $`E/\mathbb Q`$, with $`E(K)_{\rm tors}`$ finite.
>
> **(f)** Every finite subfield of $`K`$ is totally real or CM and satisfies the zero-free conclusions of (I3).
>
> One may prescribe any finite family of rational elliptic curves to have *all nontrivial* twists in $`V_\infty`$ good. If each such initial curve satisfies full BSD over $`\mathbb Q`$, then it satisfies full BSD over every finite subfield of $`K`$. The $`d_i`$ can be selected by an effective terminating search, under (I1)–(I2).

*Proof uses an imported input. Assumes imported Goldfeld, exact BSD and AxiomMath ERH inputs; construction and lemmas prove it.*

<sub>Also in `universal_tower.tex`, not listed: 5 lemmas.</sub>

## weak_repulsion_torus_2026-11-30

**Weak repulsion contracts the tube phase — A global transition theorem on the cubic three-torus** — [`weak_repulsion_torus.tex`](weak_repulsion_torus_2026-11-30/weak_repulsion_torus.tex)

Packet notes: [`README.md`](weak_repulsion_torus_2026-11-30/README.md).

Imported inputs, stated below but not proved in the packet: Imported theorem (Complete cubic-torus isoperimetry, source family 354) `thm:import`; Imported theorem (Uniform quantitative local minimality) `thm:uniform`.

**Theorem** (Weak repulsion contracts the tube phase) · `thm:global`

> Assume Theorem [thm:import]. Fix $`a`$ with $`0<a<v_1`$. There is $`\varepsilon_a>0`$ such that the following hold for $`0\le\varepsilon<\varepsilon_a`$ and $`a\le v\le1/2`$.
>
> There are smooth coexistence functions $`v_{BC}(\varepsilon)`$, $`v_{CS}(\varepsilon)`$, and smooth branches of centered regions $`\mathcal B_{\varepsilon,v}`$, $`\mathcal C_{\varepsilon,v}`$, $`\mathcal S_{\varepsilon,v}`$ on neighborhoods of their indicated volume ranges. Their boundaries are normal graphs over the respective zero-coupling models and agree with those models at $`\varepsilon=0`$. The complete set of global minimizers of [eq:functional] is as follows, up to congruence:
>
> | Volume | All minimizing morphology branches |
> | --- | --- |
> | $`a\le v<v_{BC}(\varepsilon)`$ | $`\mathcal B_{\varepsilon,v}`$ |
> | $`v=v_{BC}(\varepsilon)`$ | $`\mathcal B_{\varepsilon,v}`$ and $`\mathcal C_{\varepsilon,v}`$ |
> | $`v_{BC}(\varepsilon)<v<v_{CS}(\varepsilon)`$ | $`\mathcal C_{\varepsilon,v}`$ |
> | $`v=v_{CS}(\varepsilon)`$ | $`\mathcal C_{\varepsilon,v}`$ and $`\mathcal S_{\varepsilon,v}`$ |
> | $`v_{CS}(\varepsilon)<v\le1/2`$ | $`\mathcal S_{\varepsilon,v}`$ |
>
> The droplet inherits the symmetries of the cube. The tube is exactly an extrusion along a coordinate circle, with square-symmetric transverse cross-section. The slab remains exactly $`S_v`$.
>
> With $`Q_B(v)=Q(B_v)`$, $`Q_C(v)=Q(C_v)`$, $`Q_S(v)=Q(S_v)`$,
>
> ```math
> \begin{aligned}
> v_{BC}(\varepsilon)&=\frac{4\pi}{81}+\alpha_1\varepsilon+O(\varepsilon^2),
>  &\alpha_1&=\frac23\bigl(Q_C(v_1)-Q_B(v_1)\bigr),\\
>  v_{CS}(\varepsilon)&=\frac1\pi+\alpha_2\varepsilon+O(\varepsilon^2),
>  &\alpha_2&=\frac{Q_S(v_2)-Q_C(v_2)}\pi.
> \end{aligned}
> ```
>
> The following strict rational bounds are certified:
>
> ```math
> \begin{aligned}
> 3.500156492\,10^{-7}&<\alpha_1<3.500156494\,10^{-7},\\
>  -1.786951668\,10^{-7}&<\alpha_2<-1.786951666\,10^{-7}.
> \end{aligned}
> ```
>
> After reducing $`\varepsilon_a`$ if necessary, $`v_{BC}`$ is strictly increasing and $`v_{CS}`$ strictly decreasing. In particular, the tube interval strictly contracts as repulsion is introduced. Its first-order contraction rate is
>
> ```math
> (v_{CS}-v_{BC})'(0)
>  =-5.287108160039694790\ldots\,10^{-7}.
> ```
>
> Complementation gives the corresponding result on $`[1/2,1-a]`$.

*Proof uses an imported input. Assume Theorem import (OpenAI family 354) plus assumed uniform local minimality (Cristoferi); exhaustion proposition proves it.*

**Theorem** (Actual deformation and energy relaxation) · `thm:relax`

> An embedded exact ball of radius $`R<1/2`$, or an exact circular coordinate tube of radius $`r<1/2`$, is not volume-constrained critical for $`F_\varepsilon`$ for any $`\varepsilon>0`$. On the droplet and tube branches in Theorem [thm:global], the deformation is nonzero already at first order.
>
> More precisely, let $`\Sigma=\partial E_0`$ be a zero-coupling model and let $`\mathcal X`$ be the $`L^2(\Sigma)`$\-orthogonal complement of the volume and independent normal translation modes. Put
>
> ```math
> L=-\Delta_\Sigma-|A_\Sigma|^2,\qquad
>  p=\Pi_\mathcal X(u_{E_0}|_\Sigma),
>  \qquad \mathcal R(E_0)=-2\langle p,L_\mathcal X^{-1}p\rangle.
> ```
>
> At fixed volume, in the centered normal-graph gauge,
>
> ```math
> \begin{aligned}
> f_\varepsilon&=-2\varepsilon L_\mathcal X^{-1}p+O(\varepsilon^2),\\
>  F_\varepsilon(E_\varepsilon)&=P(E_0)+\varepsilon Q(E_0)
>                   +\varepsilon^2\mathcal R(E_0)+O(\varepsilon^3).
> \end{aligned}
> ```
>
> For droplets and the stable tubes, $`\mathcal R(E_0)<0`$. For slabs, $`p=0`$, the branch is exact, and
>
> ```math
> F_\varepsilon(S_v)=2+\varepsilon\frac{v^2(1-v)^2}{12}.
> ```

*Proof uses an imported input. Concerns branches of thm:global, so relative to same imported isoperimetric theorem and local minimality assumption.*

**Proposition** (Global exhaustion) · `prop:exhaustion`

> For every $`a\in(0,v_1)`$, all global minimizers with $`a\le v\le1/2`$ and sufficiently small $`\varepsilon\ge0`$ belong, up to congruence, to the branches constructed in Lemma [lem:IFT].

**Theorem** (Selection at a perimeter tie) · `thm:selection`

> Let a compact flat torus of volume one have, at volume $`0<v_0<1`$, precisely finitely many compact isometry orbits $`\mathcal O_j`$ of smooth perimeter minimizers. Let their constant sum curvatures be $`H_j`$. Suppose $`Q`$ is finite, bounded below, continuous in $`L^1`$, and invariant under those isometries; write $`q_j=Q(E_j)`$ on each orbit. Then, uniformly for $`\tau`$ in a fixed compact set,
>
> ```math
> e_\varepsilon(v_0+\varepsilon\tau)
>  =I(v_0)+\varepsilon\min_j\{H_j\tau+q_j\}+o(\varepsilon).
> ```
>
> For $`\varepsilon_n\to0^+`$ and $`\tau_n\to\tau`$, every limit of exact minimizers, or of competitors with excess energy $`o(\varepsilon_n)`$, belongs to an orbit minimizing the affine score $`H_j\tau+q_j`$. If that orbit is unique, the distance of the entire sequence to that orbit tends to zero.

**Proposition** (Exact model energies) · `prop:energies`

> For the embedded balls and tubes under consideration,
>
> ```math
> \begin{aligned}
> Q_B(v)&=\frac{8\pi R^5}{15}
>            +v^2\left(g_3+\frac{R^2}{5}\right),
>  &R&=\left(\frac{3v}{4\pi}\right)^{1/3},\\
>  Q_C(v)&=v^2\left(g_2-\frac{\log r}{2\pi}
>                          +\frac1{8\pi}+\frac{r^2}{4}\right),
>  &r&=\sqrt{v/\pi},\\
>  Q_S(v)&=\frac{v^2(1-v)^2}{12}.&&
> \end{aligned}
> ```

Stated in the paper but not proved there:

**Imported theorem** (Complete cubic-torus isoperimetry, source family 354) · `thm:import`

> For $`0<v\le1/2`$,
>
> ```math
> I(v):=\min_{|E|=v}P(E)
>  =\min\{P_B(v),P_C(v),P_S(v)\},
>  \quad
>  \begin{cases}
>  P_B(v)=(36\pi)^{1/3}v^{2/3},\\
>  P_C(v)=2\sqrt{\pi v},\\
>  P_S(v)=2.
>  \end{cases}
> ```
>
> Every minimizer is congruent to $`B_v`$, $`C_v`$, or $`S_v`$, respectively in the ranges
>
> ```math
> (0,v_1],\qquad [v_1,v_2],\qquad [v_2,1/2],
>  \qquad v_1=\frac{4\pi}{81},\quad v_2=\frac1\pi.
> ```
>
> At either shared endpoint precisely the two adjacent types minimize. Complementation gives the classification above volume $`1/2`$.

*Imported input: the packet assumes it and does not prove it.*

**Imported theorem** (Uniform quantitative local minimality) · `thm:uniform`

> Let $`E_0`$ be a strictly stable smooth critical region at coupling zero. There are positive $`c,\delta,\eta,\varepsilon_0`$ such that any critical region $`E'`$ for $`F_\varepsilon`$, with $`0\le\varepsilon<\varepsilon_0`$ and boundary $`C^1`$\-distance less than $`\eta`$ from $`\partial E_0`$, satisfies
>
> ```math
> F_\varepsilon(F)\ge F_\varepsilon(E')+c\,\alpha(E',F)^2
> ```
>
> for every finite-perimeter $`F`$ with $`|F|=|E'|`$ and $`\alpha(E',F)<\delta`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `weak_repulsion_torus.tex`, not listed: 4 lemmas.</sub>

## weighted_range_quantile_research

**Exact All-Pairs Orthogonal Path Queries and Bottleneck Quantiles from Rectangular Matrix Multiplication** — [`manuscript.tex`](weighted_range_quantile_research/manuscript.tex)

Packet notes: [`README.md`](weighted_range_quantile_research/README.md).

**Theorem** (Independent range-intersection oracle) · `thm:range`

> Assume the rectangular exponent theorem stated in Section [sec:source]. For every fixed rational $`r\in(0,1]`$ and every $`\varepsilon>0`$, there is a uniform deterministic algorithm that preprocesses the input of [eq:query] in
>
> ```math
> O_\varepsilon(n^{4-2r+r^2/4+\varepsilon})
> ```
>
> word operations, retains $`\widetilde O(n^{4-2r})`$ words and answers each subsequent query exactly in $`\widetilde O(n^r)`$ worst-case word operations. Peak space during construction is $`O_\varepsilon(n^{4-2r+\varepsilon})`$ words. The preprocessing is independent of the queries.

*Proof uses an imported input. Assume the rectangular exponent theorem (OpenAI family 379); construction and query algorithm proved from it.*

**Corollary** (All-pairs queries) · `cor:batch`

> For one independently specified box pair per $`(i,j)`$, the total running time is
>
> ```math
> O_\varepsilon(n^{8-2\sqrt7+\varepsilon})=O_\varepsilon(n^{2.7084973778\ldots+\varepsilon}),
> ```
>
> with peak space $`O_\varepsilon(n^{4\sqrt7-8+\varepsilon})`$. The same time bound holds for $`n^2\mathop{\mathrm{polylog}}(n)`$ queries, including adaptive ones.

*Proof uses an imported input. Exponent balancing of thm:range (r chosen to give 8-2sqrt7); conditional on same imported theorem.*

**Theorem** (Shared scalar threshold oracle) · `thm:threshold`

> Under the same assumption, for fixed rational $`0<r\le1`$ one can preprocess either shared-threshold query family in $`O_\varepsilon(n^{13/4-r+\varepsilon})`$ time, retaining $`O(n^{3-r})`$ words, with peak space $`O_\varepsilon(n^{3-r+\varepsilon})`$. Each query is exact and takes $`O(n^r+\log(n+2))`$ worst-case time. The signed-weight setting is allowed.

*Proof uses an imported input. Same imported rectangular exponent theorem; "This proves Theorem threshold" in bucket section.*

**Corollary** (Bottleneck quantiles) · `cor:quantile`

> If the weights $`u_{ik}v_{kj}`$ are nonnegative integers (in particular if $`u,v`$ are nonnegative), an arbitrary valid descending rank of the bottleneck multiset can be selected for each pair $`(i,j)`$ in total time $`O_\varepsilon(n^{21/8+\varepsilon})`$ and peak space $`O_\varepsilon(n^{19/8+\varepsilon})`$. Multiplicities are the weights. The algorithm reports invalid ranks; it also handles ascending ranks for the corresponding max statistic. With additional fixed-dimensional orthogonal filters on both edges, all-pairs quantile selection is possible in $`O_\varepsilon(n^{8-2\sqrt7+\varepsilon})`$ time instead.

*Proof uses an imported input. Binary search over thm:threshold with r chosen to balance; conditional on imported rectangular exponent theorem.*

<sub>Also in `manuscript.tex`, not listed: 1 lemma.</sub>
