# Incoming results, part 6 of 7

Theorem, proposition and corollary statements from the packets `sharp_common_core_research_2026-11-28` to `three_layers_and_unit_circle`. [`README.md`](README.md) explains how they were extracted and what the proof notes mean.

## sharp_common_core_research_2026-11-28

**Sharp common-core stability — Optimal repair of near-extremal subspace arrangements** — [`sharp_common_core.tex`](sharp_common_core_research_2026-11-28/sharp_common_core.tex)

Packet notes: [`README.md`](sharp_common_core_research_2026-11-28/README.md).

**Theorem** (Exact repair and sharp incidence bound) · `thm:main`

> For every family above,
>
> ```math
> \boxed{D=R-(m-1)c.}
> ```
>
> An optimal repair can preserve both $`C`$ and $`U`$: one can choose
>
> ```math
> C\subseteq H'_e\subseteq H_e,\qquad
>  H'_e=C\oplus P_e,\qquad U=C\oplus\bigoplus_eP_e.
> ```
>
> Without any balance assumption,
>
> ```math
> \boxed{D\le\mu_*\bigl(\Delta-(v-a)c\bigr),}
> ```
>
> or equivalently,
>
> ```math
> \boxed{R\le\mu_*\Delta+\bigl(m-1-\mu_*(v-a)\bigr)c.}
> ```
>
> The coefficient $`\mu_*`$ in [eq:unbalanced] is the smallest possible uniform coefficient, over every field.
>
> If the hypergraph is strictly $`a`$\-balanced, define the extremal slack $`S=\mu\Delta-R`$. Then $`S\ge0`$ and
>
> ```math
> \boxed{D\le \frac{\mu_*}{\mu-\mu_*}\,S.}
> ```
>
> The coefficient in [eq:stability] is optimal. It remains optimal when all $`H_e`$ are required to have the same positive dimension, with a common intersection of any prescribed finite dimension.

**Corollary** (A complete flag with only genuine full-support steps) · `cor:flag`

> For $`H_1,\ldots,H_m`$ spanning $`U`$, there is a sequence of one-dimensional quotients reducing $`U`$ to zero such that every quotient line lies in at least one current $`H_i`$, and exactly $`c=\dim\bigcap_i H_i`$ of the lines lie in every current $`H_i`$. These are the first $`c`$ steps.

**Corollary** (Equality and an integer threshold)

> Under strict balance, $`S=0`$ if and only if the original family already has the common-core-plus-private form. More generally,
>
> ```math
> S\lt \frac{\mu-\mu_*}{\mu_*}\quad\Longrightarrow\quad D=0.
> ```

**Theorem** (Sharp weighted repair) · `thm:fractional`

> The exact deletion distance remains $`D=R-(m-1)c`$, and
>
> ```math
> \boxed{D\le A_*\bigl(G-b(E)c\bigr).}
> ```
>
> The coefficient is optimal. If $`A\gt A_*`$, then $`S_\gamma=AG-R\ge0`$ and
>
> ```math
> \boxed{D\le\frac{A_*}{A-A_*}S_\gamma.}
> ```
>
> This coefficient is also optimal, including for equal-dimensional nonzero spaces with an arbitrarily prescribed common core.

**Corollary** (Optimal compression to shared and private information) · `cor:information`

> There are linear summaries $`X'_e`$ of the records $`X_e`$ with the following properties:
>
> **1\.** Each summary retains all the common information $`Y`$.
>
> **2\.** The summaries are mutually independent conditioned on $`Y`$.
>
> **3\.** Taken together, the summaries determine all the original records.
>
> **4\.** The total local conditional entropy removed is exactly
>
> ```math
> \sum_e\mathop{\mathrm{H}}(X_e\mid X'_e)=D\log q.
> ```
>
> For a strictly balanced hypergraph this is at most $`\dfrac{\mu_*}{\mu-\mu_*}S\log q`$, with the best possible coefficient. The exact loss $`D\log q`$ is minimal among linear summaries retaining $`Y`$ and conditionally independent given $`Y`$, even if collective information preservation is not demanded of competitors.

<sub>Also in `sharp_common_core.tex`, not listed: 1 definition, 1 example, 2 lemmas.</sub>

## sharp_reverse_entropy_research_2026-12-01

**Sharp Finite-Sum Reverse Entropy Power — Exact asymptotics and the structure of extremizing arrays** — [`sharp_reverse_entropy.tex`](sharp_reverse_entropy_research_2026-12-01/sharp_reverse_entropy.tex)

Packet notes: [`README.txt`](sharp_reverse_entropy_research_2026-12-01/README.txt).

**Theorem** (Exact finite-sum correction) · `thm:main`

> Under Accepted input [input:entropy], for every fixed $`n\ge1`$,
>
> ```math
> \boxed{\displaystyle
>  \lim_{m\to\infty}m^2\Delta_{n,m}=\frac9{2(n+2)}.}
> ```
>
> Equivalently,
>
> ```math
> C_{n,m}=\frac{2\pi}{e}
>  \exp\!\left[-\frac9{2(n+2)m^2}+o_n(m^{-2})\right].
> ```
>
> For every finite $`m`$, the supremum in [eq:constant] is attained and $`1\le C_{n,m}\lt 2\pi/e`$. Moreover, there exists $`b_n\gt 0`$ such that every admissible family satisfies
>
> ```math
> \log\frac{C_*}{R(\lambda,X)}
>  \ge b_n\left(\sum_i\lambda_i^2\right)^2
>  \ge\frac{b_n}{m^2}.
> ```

*Proof uses an imported input. Stated "Under Accepted input" (repository sharp log-concave entropy bound, family 101); proof given from it.*

**Corollary** (Explicit affine placements) · `cor:affine`

> Let $`Z_i`$ be independent full-dimensional log-concave vectors with covariance $`\Sigma_i`$, and let $`u_i`$ be real coefficients, not all zero. Define
>
> ```math
> s_i=(\det\Sigma_i)^{1/n},\quad
>  A_i=\sqrt{s_i}\,\Sigma_i^{-1/2},\quad
>  V=\sum_i u_i^2s_i.
> ```
>
> Then $`\det A_i=1`$. If there are at most $`m`$ nonzero coefficients, then
>
> ```math
> \mathsf N\!\left(\sum_i u_iA_iZ_i\right)
>  \le C_{n,m}\sum_i u_i^2\mathsf N(Z_i)
>  \le\frac{2\pi}{e}\sum_i u_i^2\mathsf N(Z_i).
> ```

**Proposition** (A uniform fourth-moment obstruction) · `prop:coarse`

> There is $`b_n\gt 0`$ for which [eq:coarse-main] holds.

**Proposition** (Existence of an optimizer) · `prop:attainment`

> For fixed $`n,m`$, $`C_{n,m}`$ is attained.

**Proposition** (Lower coefficient) · `prop:liminf`

> For fixed $`n`$,
>
> ```math
> \liminf_{m\to\infty}m^2\Delta_{n,m}\ge\frac9{2(n+2)}.
> ```

**Corollary** (Necessary structure at the sharp rate) · `cor:sharp-shape`

> If $`m^2L_m\to9/[2(n+2)]`$, then
>
> ```math
> m\rho_m\to1,\qquad m^2a_m\to0.
> ```
>
> In particular, the number $`r_m`$ of active summands satisfies $`r_m/m\to1`$. After padding with zero weights to length $`m`$, $`m\sum_{i=1}^m(\lambda_{m,i}-1/m)^2\to0`$.

**Theorem** (Complete saturation criterion) · `thm:arrays`

> Fix $`n`$. Let row $`k`$ consist of finitely many independent $`X_{k,i}\in\mathcal L_n`$ and positive weights summing to one. Let $`R_k`$ be its entropy-power ratio. Then
>
> ```math
> R_k\longrightarrow\frac{2\pi}{e}
>  \quad\Longleftrightarrow\quad
>  \max_i\lambda_{k,i}\longrightarrow0
>  \quad\hbox{and}\quad
>  \sum_i\lambda_{k,i}g(X_{k,i})\longrightarrow0.
> ```

**Proposition** (Exact capacity deficit) · `prop:capacity-deficit`

> For $`S=\Sigma+K`$,
>
> ```math
> C_Z(K)=C_G(K)+d_Z-
>  \inf_{\substack{X\perp Z\\\mathop{\mathrm{Cov}}X=K}}
>  D(X+Z\Vert G_S).
> ```
>
> In particular,
>
> ```math
> C_G(K)\le I(G_K;G_K+Z)\le C_Z(K)
>  \le C_G(K)+d_Z\le C_G(K)+nc.
> ```

**Proposition** (Uniform high-signal asymptotics) · `prop:capacity-asymptotic`

> If $`K\succ0`$, then, for every $`t\gt 0`$,
>
> ```math
> \begin{aligned}
> 0\le C_Z(tK)-I(G_{tK};G_{tK}+Z)
>  &\le \frac12\log\det\!\left(I+
>        \frac{K^{-1/2}\Sigma K^{-1/2}}{t}\right)
>  \\
>  &\le \frac{\mathop{\mathrm{tr}}(K^{-1}\Sigma)}{2t},\\
>  \lim_{t\to\infty}\bigl(C_Z(tK)-C_G(tK)\bigr)&=d_Z.
> \end{aligned}
> ```
>
> Consequently the constant $`nc`$ in [eq:capacity-chain] is asymptotically sharp along every fixed positive-definite budget direction $`tK`$.

<sub>Also in `sharp_reverse_entropy.tex`, not listed: 1 accepted input, 1 definition, 7 lemmas.</sub>

## signed_multicover_research

**Subexponential Exact Counting of Minimal Dominating Sets and Minimal Multicovers — A signed, variable-linear transfer from bounded-width model counting** — [`paper.tex`](signed_multicover_research/paper.tex)

Packet notes: [`README.md`](signed_multicover_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported counting theorem, Anthropic [anthropic]).

**Theorem** (Main transfer to domination) · `thm:dom`

> For an arbitrary explicitly given simple undirected graph $`G`$ on $`n`$ labeled vertices, its number of inclusion-minimal dominating sets can be computed exactly in deterministic time $`2^{O(h(n))}`$. The same holds for the entire vector of counts by cardinality, for counting sets consistent with any partial specification of vertex membership, and for computing a largest inclusion-minimal dominating set. An exact uniform sampler has expected running time $`2^{O(h(n))}`$. No bound on the number of edges is imposed beyond simplicity.

*Proof uses an imported input. Section "Applications to graphs and hypergraphs": closed neighborhoods with r\_j=1 reduce it to Theorem thm:multi, which uses the imported Anthropic counting theorem.*

**Theorem** (Binary multicover) · `thm:multi`

> Let $`U=[n]`$, let $`A_1,\dots,A_m\subseteq U`$ be explicitly given rows (repeated rows allowed), and let $`r_j`$ be positive integer demands. Set $`N=n+m`$ and $`R=\max(1,r_1,\dots,r_m)`$. A set $`S\subseteq U`$ is feasible if $`|S\cap A_j|\ge r_j`$ for all $`j`$. There is a uniform deterministic algorithm to count its inclusion-minimal feasible sets, including with fixed membership bits, in
>
> ```math
> 2^{O((R+2)^2 h(N))}.
> ```
>
> For the count without size restrictions, two ordinary CNFs suffice, each of width at most $`R+2`$ and at most $`3n+5m`$ variables, apart from constant-size padding in the imported encoding. For any fixed $`R`$ this is $`2^{o(N)}`$, even with $`\Theta(nm)`$ incidences. It remains $`2^{o(N)}`$ when
>
> ```math
> R=o\!\left(\frac{(\log N)^{1/4}}{\sqrt{\log\log N}}\right).
> ```
>
> The same time bound holds for the size distribution, rank/unrank and optimization by size; exact uniform sampling has the same expected bound. With a fixed $`R`$, the documented fixed-width OpenAI formalization gives a polynomial-space alternative of time $`2^{O_R(N(\log\log N)^2/\sqrt{\log N})}`$.

*Proof uses an imported input. Sections 2-5, ending "This completes Theorem thm:multi"; the running time uses the imported Anthropic counting theorem.*

**Proposition** (General compiler) · `prop:compiler`

> Consider a finite system on $`q`$ Boolean variables with:
>
> **•** $`g`$ equations of the form $`y=P(x)`$, where $`y`$ is a literal and $`P`$ a width-$`w`$ CNF;
>
> **•** $`a`$ negative assertions $`P(x)=0`$ of width-$`w`$ CNFs;
>
> **•** arbitrary hard clauses of width at most $`w+1`$.
>
> The number of satisfying visible assignments is the difference of the ordinary model counts of two CNFs of width at most $`\max(3,w+1)`$, with at most $`q+2(g+a)`$ variables each and construction size linear in the total description length plus $`g+a`$ (counting literals, before encoding their indices). This holds even for cyclic systems of equations, where the target is the number of fixed-point assignments, and for acyclic circuits where it counts accepting inputs provided all gate outputs are uniquely determined.

**Corollary** (Additional problems)

> The following tasks admit exact deterministic $`2^{O(h(n))}`$ time for arbitrary $`n`$\-vertex graphs:
>
> **1\.** count maximal independent sets, including by cardinality;
>
> **2\.** count maximal cliques, including by cardinality;
>
> **3\.** count inclusion-minimal vertex covers, including by cardinality.
>
> For a hypergraph with $`n`$ vertices and $`m`$ hyperedges, minimal transversals (or, dually, inclusion-minimal set covers) admit exact counting in $`2^{O(h(n+m))}`$. The multicover theorem also covers inclusion-minimal $`r`$\-tuple dominating sets, requiring each closed neighborhood to contain at least $`r`$ selected vertices. This is not a claim about the different convention of $`r`$\-domination that only constrains unselected vertices.

Stated in the paper but not proved there:

**Theorem** (Imported counting theorem, Anthropic [anthropic])

> There is one deterministic finite-alphabet counting machine and an absolute constant $`C`$ such that, for every $`k\ge1`$ and every $`k`$\-CNF with $`v\ge4`$ occurring variables and $`c\ge2`$ distinct clauses, its exact number of satisfying assignments is computable within
>
> ```math
> 2^{C\min\lbrace kc/\sqrt{\log c},\ k^2h(v)\rbrace }
> ```
>
> steps, in the encoding of the source statement. In particular we can use the second term alone.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

## simple_group_dichotomy_research

**A single simple group with a sharp characteristic dichotomy — Universal embeddings, local shift absorption, and a quantitative support bound** — [`paper.tex`](simple_group_dichotomy_research/paper.tex)

Packet notes: [`README.md`](simple_group_dichotomy_research/README.md).

Imported inputs, stated below but not proved in the packet: Input theorem (OpenAI simple-overgroup theorem) `input:embedding`; Input theorem (All-prime hyperbolic counterexamples) `input:allprime`.

**Theorem** (One group, all characteristics and all finite alphabets) · `thm:main`

> There exists an infinite simple group $`S`$ of type $`F_{\!\infty}`$ such that:
>
> **(i)** Every word-hyperbolic group embeds in $`S`$.
>
> **(ii)** For every field $`k`$, the following three conditions are equivalent:
>
> ```math
> k[S]\text{ is directly finite};\qquad
>  k[S]\text{ is stably finite};\qquad
>  \mathop{\mathrm{char}} k=0.
> ```
>
> **(iii)** For every finite set $`A`$ with $`|A|\ge2`$, there are cellular automata
>
> ```math
> L_A,R_A:A^S\longrightarrow A^S
>  \quad\text{with}\quad
>  L_A R_A=\mathop{\mathrm{id}},\qquad R_A L_A\ne\mathop{\mathrm{id}}.
> ```
>
> Consequently $`R_A`$ is injective and nonsurjective. Its image is a proper subshift of finite type, it is conjugate to the full shift $`A^S`$, and the cellular automaton $`R_A L_A`$ is a retraction onto it.
>
> All the quantifiers refer to the *same* group $`S`$.

**Theorem** (Effective sparse embedding) · `thm:effective-sparse-embedding`

> Let $`H`$ be a countable group with computable operations and decidable equality on an effective enumeration of element codes. There is a two-generated group $`L`$ with decidable word problem and a computable injective homomorphism $`H\hookrightarrow L`$. Torsion in $`H`$ is allowed.

**Corollary** (One simple overgroup for a uniform family) · `cor:one-simple-overgroup`

> Assume the source theorem that every finitely generated group with decidable word problem embeds in a nontrivial simple group of type $`F_\infty`$ [OpenAISimpleFInfinity, Theorem 1.1]. Every uniformly computable family as in Lemma [lem:computable-free-product] embeds in one simple group $`S`$ of type $`F_\infty`$.

**Corollary** (A simple group containing every hyperbolic group) · `cor:universal-hyperbolic-simple`

> Under the same source theorem, there is one infinite simple group $`S`$ of type $`F_\infty`$ containing an isomorphic copy of every finitely generated word-hyperbolic group.

**Proposition** (All positive characteristics on one group) · `prop:positive`

> Let $`S`$ be the simple $`F_{\!\infty}`$ group of Corollary [cor:universal-hyperbolic-simple]. For every prime $`p`$ choose an embedding $`G_p\hookrightarrow S`$ using part (i). Then there are $`\alpha_p,\beta_p\in\mathbb F_p[S]`$ with
>
> ```math
> \alpha_p\beta_p=1,\qquad \beta_p\alpha_p\ne1.
> ```
>
> Thus $`k[S]`$ is not directly finite for every field $`k`$ of positive characteristic.

**Proposition** (The characteristic-zero side) · `prop:zero`

> For every group $`G`$ and every field $`k`$ of characteristic zero, $`k[G]`$ is stably finite.

**Corollary** · `cor:noquotients`

> The group $`S`$ has a decidable word problem and no nontrivial finite quotient. Every finite-orbit configuration in $`A^S`$, for any finite alphabet $`A`$, is constant.

**Theorem** · `thm:full-shift-absorption`

> Suppose $`S`$ is infinite and simple, and that $`a,b\in k[S]`$ satisfy
>
> ```math
> ab=1,\qquad ba\ne1.
> ```
>
> Set $`e=1-ba`$ and
>
> ```math
> Z=\mathop{\mathrm{im}}T_e=\ker T_{ba}\subseteq X.
> ```
>
> Then the following assertions hold.
>
> **1\.** $`Z`$ is a nonzero linear shift of finite type. It is strongly irreducible, its finitely supported points are dense, and its only periodic point is the zero configuration.
>
> **2\.** There is a finite-local-rule, equivariant, linear topological isomorphism
>
> ```math
> \Phi:X\longrightarrow X\times Z,
>  \qquad \Phi(x)=(T_ax,T_ex),
> ```
>
> whose inverse is
>
> ```math
> \Psi(u,z)=T_bu+z.
> ```
>
> **3\.** The endomorphism $`T_b:X\to X`$ is injective and nonsurjective, and its image is a proper shift of finite type. More generally,
>
> ```math
> X_n=\mathop{\mathrm{im}}T_{b^n}
>      =\lbrace x\in X:T_{b^na^n}x=x\rbrace ,\qquad n\geq0,
> ```
>
> is a strictly descending sequence of shifts of finite type, each equivariantly conjugate to the full shift by finite local maps.
>
> In particular, when $`k=\mathbb F_2`$, all these assertions concern the binary alphabet, the smallest possible alphabet for an injective nonsurjective map of a full shift.

**Corollary** (Orthogonal defects and identical periodic data) · `cor:orthogonal-defects`

> Under the hypotheses of Theorem [thm:full-shift-absorption], put
>
> ```math
> e_j=b^j e a^j\quad(j\ge0),\qquad E_{ij}=b^i e a^j\quad(i,j\ge0).
> ```
>
> The $`e_j`$ are nonzero pairwise orthogonal idempotents, and
>
> ```math
> E_{ij}E_{k\ell}=\begin{cases}E_{i\ell},&j=k,\\0,&j\ne k,\end{cases}
>  \qquad
>  \sum_{j=0}^{r-1}e_j=1-b^r a^r\quad(r\ge1).
> ```
>
> Every subshift $`X_r`$ in the strictly descending sequence has exactly the same periodic configurations as the full shift: all constant configurations.

**Proposition** · `prop:finite-characteristic`

> Suppose that a group $`S`$ has the following property: for every prime $`p`$, there are $`a_p,b_p\in\mathbb F_p[S]`$ with $`a_pb_p=1\ne b_pa_p`$. Then $`R[S]`$ is not directly finite for every nonzero unital ring $`R`$ of finite characteristic. In particular, $`(\mathbb Z/n\mathbb Z)[S]`$ is not directly finite for every $`n\geq2`$.

**Corollary** · `cor:every-finite-alphabet`

> Suppose in addition that $`S`$ is infinite and simple. For each integer $`n\geq2`$, let $`X_n=(\mathbb Z/n\mathbb Z)^S`$. There is a nonzero $`(\mathbb Z/n\mathbb Z)`$\-linear shift of finite type $`Z_n\subseteq X_n`$ and an equivariant linear conjugacy
>
> ```math
> X_n\cong X_n\times Z_n
> ```
>
> given, in both directions, by finite local rules. The shift $`Z_n`$ is strongly irreducible, has dense finitely supported points, and has zero as its only periodic point. Also $`X_n`$ admits an injective nonsurjective linear cellular automaton. Consequently, for every finite alphabet $`A`$ with $`|A|\geq2`$, the full shift $`A^S`$ admits an injective nonsurjective cellular automaton.

**Theorem** (Uniform quantitative support obstruction) · `thm:quantitative-support`

> Let $`G`$ be any group and let $`K`$ be a field of prime characteristic $`p`$. Suppose $`a,b\in K[G]`$ satisfy $`ab=1\ne ba`$, and put
>
> ```math
> m=|\mathop{\mathrm{supp}}(a)|,\qquad
>  n=|\mathop{\mathrm{supp}}(b)|,\qquad N=m+n+2.
> ```
>
> Then
>
> ```math
> \log p\le
>  4N(N+1)2^N
>  \bigl[\log(mn+3)+2(N+7)\log(N+1)\bigr].
> ```
>
> In particular, if $`s=m+n`$, then
>
> ```math
> \log p\le
>  32(s+2)(s+3)(s+10)2^s\log(s+3).
> ```
>
> Consequently, uniformly over all groups and all coefficient fields,
>
> ```math
> |\mathop{\mathrm{supp}}(a)|+|\mathop{\mathrm{supp}}(b)|
>  \ge \frac{\log\log p}{\log 2}
>        -O(\log\log\log p)
>  \qquad (p\longrightarrow\infty).
> ```
>
> The constant implicit in $`O(\cdot)`$ is absolute.

**Theorem** (Effective universal finite-characteristic obstruction) · `thm:universal-support-obstruction`

> There is an algorithm which, on input positive integers $`m,n`$, returns a positive integer $`D_{m,n}`$ with the following property. For every group $`G`$, every field $`K`$, and every $`a,b\in K[G]`$ satisfying
>
> ```math
> ab=1\ne ba,\qquad
>  |\mathop{\mathrm{supp}}(a)|\le m,\qquad
>  |\mathop{\mathrm{supp}}(b)|\le n,
> ```
>
> the characteristic of $`K`$ is a prime divisor of $`D_{m,n}`$. Thus, for any fixed support-size bounds, only finitely many positive characteristics admit a counterexample, even when the group and field are allowed to vary.

**Corollary** (Support must escape to infinity) · `cor:support-divergence`

> For every integer $`M\ge2`$, there is a computable finite set of primes $`\mathcal P_M`$ such that, for every prime $`p\notin\mathcal P_M`$, every group $`G`$, every field $`K`$ of characteristic $`p`$, and every pair $`a,b\in K[G]`$ with $`ab=1\ne ba`$, one has
>
> ```math
> |\mathop{\mathrm{supp}}(a)|+|\mathop{\mathrm{supp}}(b)|\gt M.
> ```

**Proposition** (Fixed supports) · `prop:fixed-support-primes`

> Let $`G`$ be a group with decidable word problem relative to specified generators, and let $`A,B\subset G`$ be two finite sets given by words. For a field $`K`$, write $`K[A]`$ and $`K[B]`$ for the linear spans of these sets inside $`K[G]`$. The following sets of primes are finite and computable:
>
> ```math
> \begin{aligned}
> \mathcal E_{\mathrm{prime}}(A,B)
>    &=\lbrace p:\ \exists a\in\mathbb F_p[A],\ b\in\mathbb F_p[B],
>        \ ab=1\ne ba\rbrace ,\\
>  \mathcal E_{\mathrm{extension}}(A,B)
>    &=\lbrace p:\ \exists K\text{ of characteristic }p,\
>        \exists a\in K[A],\ b\in K[B],
>        \ ab=1\ne ba\rbrace .
> \end{aligned}
> ```
>
> In the second definition, “a field” may equivalently be replaced by “a finite extension of $`\mathbb F_p`$”.

**Corollary** (An effective locality function) · `cor:effective-locality`

> Let $`S`$ be the simple group of type $`F_\infty`$ constructed above, whose group algebra over $`\mathbb F_p`$ fails direct finiteness for every prime $`p`$. Fix a finite generating set $`X`$ of $`S`$, and let $`B_X(R)`$ be its word-metric ball of radius $`R`$. Define
>
> ```math
> r_X(p)=\min\lbrace R\ge0:\ \exists a,b\in\mathbb F_p[S],\quad
>  ab=1\ne ba,\quad
>  \mathop{\mathrm{supp}}(a)\cup\mathop{\mathrm{supp}}(b)\subseteq B_X(R)\rbrace .
> ```
>
> Then $`r_X`$ is a total computable function on the primes, and
>
> ```math
> r_X(p)\longrightarrow\infty
>  \qquad\text{as }p\longrightarrow\infty\text{ through primes}.
> ```
>
> For every specified radius $`R`$, one can compute the exact finite set of primes satisfying $`r_X(p)\le R`$.

Stated in the paper but not proved there:

**Input theorem** (OpenAI simple-overgroup theorem) · `input:embedding`

> Every finitely generated group with decidable word problem embeds in a nontrivial simple group of type $`F_{\!\infty}`$.

*Imported input: the packet assumes it and does not prove it.*

**Input theorem** (All-prime hyperbolic counterexamples) · `input:allprime`

> For every prime $`p`$, there is a word-hyperbolic group $`G_p`$ and elements $`a_p,b_p\in\mathbb F_p[G_p]`$ such that
>
> ```math
> a_pb_p=1,\qquad b_pa_p\ne1.
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 2 lemmas, 1 remark.</sub>

## simultaneous_crossing_law_2026-11-30

**Simultaneous Crossing Decompositions over Every Field — A restricted Fock construction and a sharp weighted rank law** — [`paper.tex`](simultaneous_crossing_law_2026-11-30/paper.tex)

Packet notes: [`README.txt`](simultaneous_crossing_law_2026-11-30/README.txt).

**Theorem** (Sharp weighted crossing law) · `thm:main-result`

> Fix a field $`F`$ and $`a,b\gt 0`$, and suppose $`\log_2 N_n=an+o(n)`$ and $`\log_2 M_n=bn+o(n)`$.
>
> **(i)** There is one explicit family of decompositions of $`C_{N_n,M_n}`$ into $`K_n=O(n^2)`$ pieces such that, for every $`\theta\in[0,1]`$,
>
> ```math
> \sum_{t=1}^{K_n}r(Q_t)^\theta c(Q_t)^{1-\theta}
>  \le 2^{L_\theta(a,b)n+o(n)}.
> ```
>
> The error can be chosen uniformly in $`\theta`$. This statement requires no Euclidean-price assumption.
>
> **(ii)** Assume the Euclidean-price package EP stated in Section [sec:lower]. Every finite decomposition satisfies
>
> ```math
> \sum_t r(Q_t)^\theta c(Q_t)^{1-\theta}
>  \ge 2^{L_\theta(\log_2N,\log_2M)}.
> ```
>
> The same finite inequality holds for every feasible border rank budget. Consequently
>
> ```math
> \mathcal C_\theta^F(C_{N_n,M_n})
>  =\underline{\mathcal C}_\theta^F(C_{N_n,M_n})
>  =2^{L_\theta(a,b)n+o(n)},
> ```
>
> where equality denotes equality of asymptotic exponents, not equality of the two costs at each finite size.

**Theorem** (Finite weighted rank inequality, assuming EP) · `thm:finite-weighted-rank`

> Suppose
>
> ```math
> C_{N,M}=\sum_{j=1}^KQ_j
> ```
>
> over $`F`$, and omit zero summands. Write $`r_j=r(Q_j)`$ and $`c_j=c(Q_j)`$, which are positive integers. Then, simultaneously for every $`0\le\theta\le1`$,
>
> ```math
> \sum_{j=1}^K r_j^\theta c_j^{1-\theta}
>  \ge 2^{L_\theta(a,b)}.
> ```
>
> In particular,
>
> ```math
> \sum_{j=1}^K\sqrt{r_jc_j}
>  \ge 2^{\sqrt{a^2+b^2}},\qquad
>  \max_j r_jc_j\ge K^{-2}2^{2\sqrt{a^2+b^2}}.
> ```
>
> The same conclusion holds for membership in the Zariski closure, over an algebraic closure of $`F`$, of sums whose two ranks have prescribed positive upper bounds $`(r_j,c_j)`$.

**Theorem** (Finite simultaneous uncrossing) · `thm:finite-fock`

> Let $`H,E\ge1`$ be integers and set $`S=H+E`$ and $`L_H=H(H+2)`$. If
>
> ```math
> |X|\le D_p(H)-1,\qquad |Y|\le D_p(E),
> ```
>
> then there are tensors $`A_s`$, $`-S\le s\le S`$, such that
>
> ```math
> C_{X,Y}=\sum_{s=-S}^{S}A_s
> ```
>
> and, for every $`s`$,
>
> ```math
> \begin{aligned}
> r(A_s)&\le L_H D_p(S+s),\\
>  c(A_s)&\le L_H D_p(S-s).
> \end{aligned}
> ```
>
> In particular, the number of pieces is $`2(H+E)+1`$, and both bounds hold for the same piece $`A_s`$. The coefficients can be taken in the prime subfield of $`\mathbb K`$.

**Corollary** (A simultaneous rank disk) · `cor:simultaneous-rank-disk`

> Fix $`a,b\gt 0`$. For crossings of dimensions $`d_n=2^{an+o(n)}`$ and $`e_n=2^{bn+o(n)}`$, there are $`O(n^2)`$ pieces $`A_s`$ such that, uniformly over the nonzero pieces,
>
> ```math
> (\log_2r(A_s))^2+(\log_2c(A_s))^2
>  \le2(a^2+b^2)n^2+o(n^2).
> ```
>
> Both logarithms are also bounded by $`(a+b)n+o(n)`$. In particular,
>
> ```math
> \max_s r(A_s)c(A_s)
>  \le2^{2\sqrt{a^2+b^2}\,n+o(n)}.
> ```

**Corollary** (Optimal simultaneous rank-product exponent) · `cor:product-optimal`

> Assume EP and use the dimensions in Theorem [thm:main-result]. Every decomposition into $`K_n=2^{o(n)}`$ nonzero pieces satisfies
>
> ```math
> \liminf_{n\to\infty}\frac1n
>        \log_2\max_s r(Q_s)c(Q_s)\ge2\sqrt{a^2+b^2}.
> ```
>
> The construction in this paper attains the reverse asymptotic inequality with $`K_n=O(n^2)`$. The conclusion remains true for border decompositions with specified per-piece rank budgets.

<sub>Also in `paper.tex`, not listed: 1 definition, 4 lemmas.</sub>

## simultaneous_geometric_holes

**Simultaneous holes in geometric progressions** — [`simultaneous_holes.tex`](simultaneous_geometric_holes/simultaneous_holes.tex)

Packet notes: [`README.md`](simultaneous_geometric_holes/README.md).

**Theorem** (Simultaneous finite configurations) · `thm:finite-alpha`

> For every $`0\lt \eta\lt 1`$ there exists an open $`H\subset\mathbb T`$ with $`m(H)\lt \eta`$ such that for every $`x\in\mathbb R`$, $`0\lt q\lt 1`$, finite nonempty $`F\subset\mathbb R\setminus\lbrace 0\rbrace`$, and $`h\in\mathbb N`$, there are arbitrarily large $`n`$ for which
>
> ```math
> x+q^{n+i}F\subset H\qquad (0\le i\lt h).
> ```
>
> Thus $`E=[0,1]\setminus H`$ is compact of measure greater than $`1-\eta`$.

**Theorem** (Exact criterion for prescribed rates) · `thm:drift`

> For $`\Gamma\subset\mathcal G`$, the following are equivalent.
>
> **1\.** The family $`\Gamma`$ is not cofinal.
>
> **2\.** For each $`0\lt \eta\lt 1`$ there is a one-periodic open $`H\subset\mathbb R`$ of measure less than $`\eta`$ per period with the following property.
>
> Choose $`x\in\mathbb R`$, $`\gamma\in\Gamma`$, $`C\gt 0`$, a sequence $`t_n\gt 0`$, and nonempty finite sets $`F_n\subset\mathbb R`$. Suppose that, eventually, for some $`0\lt a\le b\lt 1`$, $`0\lt d\le D\lt \infty`$, and $`k\in\mathbb N`$, we have
>
> ```math
> \begin{aligned}
> &r_n=t_{n+1}/t_n\in[a,b],\qquad |r_{n+1}-r_n|\le C\gamma(n),\\
> &|F_n|\le k,\qquad d\le |f|\le D\quad(f\in F_n),\qquad
> d_{\mathrm H}(F_{n+1},F_n)\le C\gamma(n).
> \end{aligned}
> ```
>
> For every $`h\ge1`$ there are arbitrarily large $`n`$ such that
>
> ```math
> x+t_{n+i}\bigl(F_{n+i}+[-C\gamma(n+i),C\gamma(n+i)]\bigr)
>                 \subset H \qquad(0\le i\lt h).
> ```
>
> If $`\Gamma`$ is cofinal, every measurable set of positive measure contains an entire tail of a perturbed dyadic sequence $`x+2^{-n}(1+e_n)`$ with $`|e_n|\le\gamma(n)`$ for some $`\gamma\in\Gamma`$.

**Corollary** · `cor:dominating`

> The minimum size of a family $`\Gamma`$ for which simultaneous avoidance in Theorem [thm:drift] fails is exactly $`\mathfrak d`$.

**Theorem** (Frequency of complete returns) · `thm:frequency`

> Let $`E\subset\mathbb R`$ be measurable and $`a_n\gt 0`$ satisfy $`a_{n+1}\le\rho a_n`$ for some $`0\lt \rho\lt 1`$. Fix a sequence of nonempty sets $`D_n\subset[-B,-b]\cup[b,B]`$ of size at most $`k`$, where $`0\lt b\le B\lt \infty`$ and $`k\lt \infty`$. For almost every $`(x,t)\in E\times[1,2]`$,
>
> ```math
> \lim_{N\to\infty}\frac1N
>        \#\lbrace 1\le n\le N:x+t a_nD_n\subset E\rbrace =1.
> ```

<sub>Also in `simultaneous_holes.tex`, not listed: 2 lemmas.</sub>

## simultaneous_primitive_rotations

**Simultaneous primitive roots on compact rational tori — Exact densities from the extended Riemann hypothesis for totally real and CM fields** — [`rotation_primes.tex`](simultaneous_primitive_rotations/rotation_primes.tex)

Packet notes: [`README.md`](simultaneous_primitive_rotations/README.md).

**Theorem** (Simultaneous Artin law) · `thm:general`

> Under (A), the number of good rational primes $`p\le x`$ such that all $`I_j(p)=1`$ and all $`\chi_j(p)=\epsilon_j`$ is
>
> ```math
> \begin{aligned}
> N_{\boldsymbol\epsilon}(x)&=\delta_{\boldsymbol\epsilon}\mathop{\mathrm{Li}}(x)
>        +O_{K_j,u_j}\left(\frac{x\log\log x}{\log^2x}\right),\\
>  \delta_{\boldsymbol\epsilon}&=\sum_{\boldsymbol n\text{ squarefree}}
>  \frac{b_{\boldsymbol\epsilon}(\boldsymbol n)\prod_j\mu(n_j)}{[H_{\boldsymbol n}:\mathbb Q]}.
> \end{aligned}
> ```
>
> Without a sign restriction the same asymptotic holds with density
>
> ```math
> \delta=\sum_{\boldsymbol n\text{ squarefree}}\frac{\prod_j\mu(n_j)}{[B_{\boldsymbol n}:\mathbb Q]}.
> ```
>
> Both series converge absolutely. Truncating either to tuples with all prime factors at most $`y`$ incurs $`O_{K_j,u_j}(1/y)`$ error. The constants are for a fixed collection; no uniformity as $`r`$ or the heights grow is claimed. The densities can vanish.

**Theorem** (Explicit simultaneous Gaussian rotations) · `thm:gaussian`

> Let $`q_1,\ldots,q_r`$ be distinct rational primes congruent to $`1\pmod4`$, and choose Gaussian primes $`\pi_j=a_j+ib_j`$ with $`\mathop{\mathrm{N}}(\pi_j)=q_j`$. Set $`u_j=\pi_j/\overline{\pi_j}`$ and $`Q=\prod_j q_j`$. The density of rational primes at which every rotation $`u_j`$ generates the entire norm-one group is
>
> ```math
> \boxed{\displaystyle \delta_r(Q)=2^{-r}
>  \prod_{\substack{\ell\text{ prime}\\\ell\nmid 2Q}}
>  \left(1-\frac{1-(1-1/\ell)^r}{\ell-1}\right)\gt 0.}
> ```
>
> For either residue class $`\epsilon=\pm1`$ modulo $`4`$, the number of these primes $`p\le x`$, $`p\equiv\epsilon\pmod4`$, is
>
> ```math
> \frac{\delta_r(Q)}2\mathop{\mathrm{Li}}(x)+O_{q_1,\ldots,q_r}\left(\frac{x\log\log x}{\log^2x}\right).
> ```
>
> The asymptotic counts all good primes up to $`x`$, rather than a selected subsequence.

**Corollary** (Maximal-order rational rotation matrices)

> For each such list of Gaussian primes, the rational matrices
>
> ```math
> R_j=\frac1{q_j}\begin{pmatrix}a_j^2-b_j^2&-2a_jb_j\\2a_jb_j&a_j^2-b_j^2\end{pmatrix}
> ```
>
> simultaneously generate $`\mathrm{SO}_2(\mathbb F_p)`$ for a positive proportion $`\delta_r(Q)`$ of rational primes. Each individual matrix generates the group; the result is stronger than merely saying their joint subgroup is the whole group. In every sufficiently large dyadic interval there are $`\sim\delta_r(Q)x/\log x`$ such primes. The same statement with density halved holds with either specified splitting sign.

<sub>Also in `rotation_primes.tex`, not listed: 8 lemmas.</sub>

## smooth_diophantine_undecidability

**Undecidability with finite integral loci on smooth rational schemes — Universal arithmetic behind everywhere soluble local projections** — [`paper.tex`](smooth_diophantine_undecidability/paper.tex)

Packet notes: [`README.md`](smooth_diophantine_undecidability/README.md).

**Theorem** (Finite-locus undecidability) · `thm:main`

> Assume (I1). There is a fixed integer $`D`$ and a computable family $`(X_e,o_e)_{e\in\mathbb N}`$ such that:
>
> **(i)** $`X_e`$ is a smooth affine $`\mathbb Z`$\-scheme of relative dimension $`D`$; each geometric fiber is integral and rational. It is isomorphic over $`\mathbb Z`$ to a principal open of $`\mathbb A^D_\mathbb Z`$.
>
> **(ii)** Its real locus is diffeomorphic to $`\mathbb R^D`$, and a projection $`X_e\to\mathbb A^{D-1}_\mathbb Z`$ is surjective on $`\mathbb Z_p`$\-points for every prime $`p`$ and on $`(\mathbb Z/N\mathbb Z)`$\-points for each $`N\ge2`$. The $`p`$\-adic local admissible volume in the principal-open coordinates is at least $`1/3`$, and at least $`1-2/p`$ for $`p\ge3`$.
>
> **(iii)** $`o_e\in X_e(\mathbb Z)`$ is explicitly supplied, and $`X_e(\mathbb Z)`$ is finite. Deciding whether $`X_e(\mathbb Z)=\lbrace o_e\rbrace`$ is impossible; in fact, the complementary decision problem is many-one complete for recursively enumerable sets.
>
> **(iv)** No total computable function of $`e`$, or of the bit length of a defining presentation, bounds $`\#X_e(\mathbb Z)`$ from above. The same impossibility holds for an upper bound on the minimum height of a point different from $`o_e`$ when one exists. Exact counting has Turing degree $`0'`$.
>
> **(v)** The family admits a presentation as a relative complete intersection by a fixed number of equations of degree at most two in a fixed ambient affine space, all independent of $`e`$ except for a single equation $`T=e`$.

**Corollary** (No effective counting approximation)

> There is no total computable procedure which returns any certified finite upper bound on $`\#X_e(\mathbb Z)`$, including one derived from a multiplicative approximation with any prescribed computable finite approximation factor $`a(e)\ge1`$. No computable a priori bound in terms of the input length on the height of a second point exists either.

**Corollary** (Existence under a finite-locus promise) · `cor:exist`

> There is another fixed-dimensional family of smooth principal opens of affine space, everywhere locally soluble with the same local projection properties, for which every integral locus is finite and integral-point existence is undecidable.

**Theorem** (Adelic rational-point reduction) · `thm:rational`

> For every nonzero $`f\in\mathbb Z[x_1,\ldots,x_n]`$ with $`n\ge1`$, one can effectively construct a smooth geometrically integral affine $`\mathbb Q`$\-variety $`V_f`$, birational to $`E\times\mathbb A^n_\mathbb Q`$, such that projection to $`x`$ gives
>
> ```math
> \begin{aligned}
> \mathop{\mathrm{im}}(V_f(\mathbb Q)\to\mathbb Q^n)&=\lbrace x:f(x)=0\rbrace ,\\
>  \mathop{\mathrm{im}}(V_f(\mathbb Q_v)\to\mathbb Q_v^n)&=\mathbb Q_v^n\quad\text{for every place }v.
> \end{aligned}
> ```
>
> In fact $`V_f`$ has an adelic point, and its projection on adelic points surjects onto $`\mathbb A^n(\mathbb A_\mathbb Q)`$. Assuming (I2), rational-point existence remains undecidable for the promised class of these smooth affine varieties. The dimension $`n+1`$ here is allowed to vary; for a given $`n`$ all examples share the indicated birational type.

<sub>Also in `paper.tex`, not listed: 3 lemmas, 1 remark.</sub>

## smooth_integral_undecidability

**Undecidable finite integral-point sets on smooth rational quintic hypersurfaces** — [`paper.tex`](smooth_integral_undecidability/paper.tex)

Packet notes: [`README.md`](smooth_integral_undecidability/README.md).

**Theorem** (Fixed smooth family with undecidable finite fibers) · `thm:main`

> Assume the single-fold Diophantine representation theorem. There exist a fixed integer $`D`$, a distinguished coordinate $`s`$ among $`D`$ variables $`x`$, and a single polynomial $`G\in\mathbb Z[E,B,x_1,\ldots,x_D,y]`$ of total degree at most $`5`$, with the following properties. Write
>
> ```math
> X_{e,b}=\lbrace (x,y):G(e,b,x,y)=0\rbrace ,\qquad e\in\mathbb N,\quad b\in\lbrace 0,1\rbrace .
> ```
>
> **1\.** The whole family is smooth over $`\mathbb A^2_{\mathbb Z}`$. Each fiber is a nonempty geometrically integral rational variety of dimension $`D`$ over its residue field, in fact isomorphic to a principal open subset of affine $`D`$\-space. Over $`\mathbb R`$, projection onto $`x`$ is a real-analytic diffeomorphism onto $`\mathbb R^D`$. Over $`\mathbb Q`$, the fiber satisfies weak approximation.
>
> **2\.** For every $`e,b`$, each $`X_{e,b}(\mathbb Z_p)`$ contains a point with $`s=y=1`$. The same is true over $`\mathbb Z/m\mathbb Z`$ for every $`m\ge 2`$, and local congruence solutions are effectively findable. There are real points with $`s=1`$.
>
> **3\.** Each $`X_{e,b}(\mathbb Z)`$ is finite. For $`b=0`$, it is nonempty exactly when $`e\in K`$. For $`b=1`$, it contains a computably supplied point $`a_e`$ with $`s=0`$; all other integral points have $`s=1`$. In fact
>
> ```math
> X_{e,1}(\mathbb Z)=\lbrace a_e\rbrace \ \sqcup\ X_{e,0}(\mathbb Z)
> ```
>
> as subsets of the common ambient integer lattice.
>
> **4\.** If $`e\in K`$, then $`\left|X_{e,0}(\mathbb Z)\right|\ge T(e)+1`$. Consequently, for either fixed $`b`$, the total finite-valued function $`e\mapsto\left|X_{e,b}(\mathbb Z)\right|`$ is Turing equivalent to $`K`$ and admits no total computable majorant. For $`b=1`$, detecting any point other than the supplied $`a_e`$ is undecidable.
>
> **5\.** There is no total computable function of $`e`$ (or of the bit size of an equation) bounding the minimum height of a point with $`s=1`$ on the fibers where such a point exists. Nor is there a total computable bound on the maximum height of the nonempty finite integral-point sets for $`b=1`$.
>
> **6\.** Each $`X_{e,b}`$ has a uniform alternative presentation as a smooth complete intersection of equations of degree at most two, with a bijection on integral points preserving the distinguished coordinates.

*Proof uses an imported input. Begins "Assume the single-fold Diophantine representation theorem"; sole external input; transfer proved.*

**Theorem** (Finite-section transfer and exact fiber size) · `thm:transfer`

> For every recursively enumerable relation $`S\subseteq\mathbb N^2`$ with finite sections, the family [eq:G] has properties 1, 2, 3 (with $`K`$ replaced by $`\lbrace e:S_e\ne\varnothing\rbrace`$), and 6 of Theorem [thm:main]. In addition, if $`r_4(n)=\#\lbrace z\in\mathbb Z^4:L(z)=n\rbrace`$, then
>
> ```math
> N_b(e):=\left|X_{e,b}(\mathbb Z)\right|
>  =b+\sum_{k\in S_e} r_4(k)\prod_{j=1}^{r}r_4(u_j(e,k)).
> ```
>
> The projection $`x\mapsto L(z^{(0)})`$ maps the $`s=1`$ integral points onto exactly $`S_e`$.

**Corollary** (Undecidable integral local-to-global principle)

> Under the stated input, there is no algorithm to decide whether a member of a fixed smooth rational quintic family, promised to have finitely many integral points and points over every $`\mathbb Z_p`$ and $`\mathbb R`$, has an integral point. Moreover the failure of this principle is co-recursively-enumerable complete in the parameter $`e`$.

**Corollary** (Arbitrary finite lower semicomputable growth)

> Let $`f:\mathbb N\to\mathbb N`$ be any total finite-valued lower semicomputable function. There is a family of the same form (with dimension and polynomial allowed to depend on $`f`$) with $`b=1`$, a known integral point, and at least $`1+f(e)`$ integral points. The projection of its $`s=1`$ integral points onto $`L(z^{(0)})`$ is exactly $`\lbrace 1,\ldots,f(e)\rbrace`$.

<sub>Also in `paper.tex`, not listed: 2 lemmas.</sub>

## smooth_quartic_universality

**Computational universality in locally soluble, smooth geometrically rational quartics — Single-fold witnesses, finite integral fibers, and noncomputable counting** — [`paper.tex`](smooth_quartic_universality/paper.tex)

Packet notes: [`README.md`](smooth_quartic_universality/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Single-fold representation, OpenAI, family 242 [singlefold,scope,lean]) `thm:sf`.

**Theorem** (Uniform single-fold smooth quartic universality) · `thm:main`

> For each recursively enumerable $`S\subseteq\mathbb N`$ there exist $`d`$ and a fixed polynomial
>
> ```math
> G\in\mathbb Z[A,X_1,\ldots,X_d],\qquad \deg G=4,
> ```
>
> with $`\deg_{\mathbf X}G(n,\mathbf X)=4`$ for all $`n\in\mathbb N`$, satisfying:
>
> **1\.** The affine total space $`V(G)_{\mathbb Q}`$ and every $`V_n`$ for $`n\in\mathbb N`$ are smooth and geometrically integral. They are rational over $`\mathbb Q(i)`$.
>
> **2\.** There are two constant sections $`P_2\in\mathbb Z[1/2]^d`$ and $`P_3\in\mathbb Z[1/3]^d`$ with $`G(A,P_j)=0`$ identically in $`A`$. One fixed partial derivative with respect to a witness coordinate equals $`1`$ along both sections. In particular, every fiber has a nonsingular integral point over $`\mathbb Z_p`$ for every prime $`p`$, and a real point. Each displayed equation has a solution modulo every positive integer.
>
> **3\.** $`\# V_n(\mathbb N)=\boldsymbol{1}_{S}(n)`$. All witnesses, including circuit variables and smoothing variables, are counted.
>
> **4\.** The transformation $`n\mapsto G(n,\mathbf X)`$ is polynomial-time in binary input length and has coefficient bit length $`O(\log(n+2))`$ in fixed dimension.

*Proof uses an imported input. Assumes single-fold theorem (OpenAI family 242); "Proof of the uniform theorem" section.*

**Theorem** (Finite ordinary integral fibers) · `thm:finite`

> There is a second such fixed quartic family $`H`$ with properties (1), (2), and (4) of Theorem [thm:main]. It has a designated projection to $`m`$ witness coordinates such that
>
> **1\.** $`H(n,\mathbf X)=0`$ has finitely many solutions in $`\mathbb Z^d`$ for every $`n`$; the set is nonempty if and only if $`n\in S`$.
>
> **2\.** When $`n\in S`$, the projection is a singleton $`y(n)\in\mathbb N^m`$. All ordinary integral points lie above that witness, and
>
> ```math
> \# V(H(n,-))(\mathbb Z)=\prod_{j=1}^{m} r_4(2y_j(n)+1),
> \qquad
> r_4(k)=\#\lbrace u\in\mathbb Z^4: \textstyle\sum_{\ell=1}^4 u_\ell^2=k\rbrace .
> ```
>
> **3\.** If $`S`$ is not recursive, neither existence nor exact cardinality is computable, and there is no total computable $`B:\mathbb N\to\mathbb N`$ with
>
> ```math
> \# V(H(n,-))(\mathbb Z)\leq B(n)\quad(n\in\mathbb N).
> ```
>
> In particular no computable bound in terms of coefficient encoding length is possible even under the stated geometric and local-solubility promises and the promise of finiteness.

**Corollary** (Undecidability within a strongly promised class) · `cor:class`

> Assuming Theorem [thm:sf], there is a dimension $`d`$ in which no algorithm decides whether an integer quartic has an ordinary integer point, even if it is promised that its affine hypersurface is smooth, geometrically integral and geometrically rational, that two specified rational points over $`\mathbb Z[1/2]`$ and $`\mathbb Z[1/3]`$ are nonsingular local sections, and that the set of ordinary integral points is finite. The corresponding nonnegative-integer problem is undecidable even under the promise of at most one complete nonnegative point.

**Corollary** (No computable integral height bound) · `cor:height`

> For either of the two promised existence problems, there is no computable function of the equation length bounding the sup norm of one suitable integer point whenever one exists. For the nonnegative version the point is the unique complete nonnegative witness; for the ordinary version the claim concerns a smallest ordinary integer point.

**Corollary** (Every partial computable function as a projected integral fiber) · `cor:partial`

> For every partial computable $`f:\mathbb N\rightharpoonup\mathbb N`$, there is a fixed family with the properties of Theorem [thm:finite] such that the projection of its ordinary integral fiber to one specified coordinate is $`\lbrace f(n)\rbrace`$ when $`f(n)`$ is defined and empty otherwise. Its finite cardinality when nonempty is at least $`8(2f(n)+1)`$.

Stated in the paper but not proved there:

**Theorem** (Single-fold representation, OpenAI, family 242 [singlefold,scope,lean]) · `thm:sf`

> For each recursively enumerable $`T\subseteq\mathbb N^r`$ with $`r\geq1`$, there exist $`m\geq1`$ and $`F\in\mathbb Z[A_1,\ldots,A_r,Y_1,\ldots,Y_m]`$ such that, for every $`a\in\mathbb N^r`$,
>
> ```math
> \#\lbrace y\in\mathbb N^m:F(a,y)=0\rbrace =\boldsymbol{1}_{T}(a).
> ```
>
> The whole auxiliary tuple, rather than just a distinguished output coordinate, is unique when it exists.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

## sparse_lowrank_exact_research

**Subexponential exact permanents and hafnians of sparse-plus-low-rank matrices** — [`main.tex`](sparse_lowrank_exact_research/main.tex)

Packet notes: [`README.md`](sparse_lowrank_exact_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Clique input theorem, assumed) `thm:input`.

**Theorem** (Hafnian with a sparse correction) · `thm:haf`

> Let $`N`$ be even, $`S\in\mathbb Q^{N\times N}`$ symmetric, $`U\in\mathbb Q^{N\times r}`$, and $`C\in\mathbb Q^{r\times r}`$ symmetric. Put $`A=S+UCU^{\mathsf T}`$, and let $`\beta=b(G_S)`$ for the simple graph $`G_S`$ with edge $`ij`$, $`i\lt j`$, precisely when $`S_{ij}\ne0`$. Under the clique-contraction input theorem in Section [sec:input], one uniform deterministic algorithm computes $`\mathop{\mathrm{haf}}(A)`$ exactly in
>
> ```math
> L^{O(1)}2^{O(\mathcal F(\beta)+\log D(N,r))},\qquad
>  \mathcal F(t)=\frac{t}{\sqrt{\log(2+t)}},\qquad D(N,r)=\binom{N+r}{r}.
> ```
>
> In particular $`\log D(N,r)=O(r\log(2+N/r))`$ for $`r\gt 0`$, and $`D(N,0)=1`$. Constants are absolute once the upstream algorithm is fixed.

**Theorem** (Permanent with a sparse correction) · `thm:per`

> Let $`A=S+UV^{\mathsf T}\in\mathbb Q^{n\times n}`$, with $`U,V\in\mathbb Q^{n\times r}`$. Let $`\beta`$ be the cycle rank of the graph on two copies of $`[n]`$ with an edge $`i_Lj_R`$ if and only if $`S_{ij}\ne0`$. There is a uniform deterministic exact algorithm, under the same premise, with bit time
>
> ```math
> L^{O(1)}2^{O(\mathcal F(\beta)+\log D(2n,2r))}
>  =L^{O(1)}2^{O(\mathcal F(\beta)+r\log(2+n/r))}.
> ```
>
> The rank term is zero at $`r=0`$.

**Corollary** (New asymptotic regime) · `cor:regime`

> For $`\beta=O(n)`$ and $`r=o(n)`$, Theorem [thm:per] gives time $`L^{O(1)}2^{o(n)}`$. The analogous assertion holds with $`N`$ for hafnians. More generally $`\beta=o(n\sqrt{\log n})`$ and $`r=o(n)`$ suffice. For $`\beta=O(n)`$ and $`r=O(n/(\sqrt{\log n}\log\log n))`$, the permanent bound is $`L^{O(1)}2^{O(n/\sqrt{\log n})}`$.

**Proposition** (Mixed hafnian identity) · `prop:identity`

> ```math
> \mathop{\mathrm{haf}}(S+UCU^{\mathsf T})=\mathcal W_C(P).
> ```

Stated in the paper but not proved there:

**Theorem** (Clique input theorem, assumed) · `thm:input`

> There is an increasing computable sequence $`K_0,K_1,\ldots`$ of integers, with $`K_0\ge2`$, $`\log K_\ell=\Theta(2^\ell)`$, and one uniform procedure for the following problem. For $`K=K_\ell`$, put one $`\lambda`$\-bit label $`z_{ij}=z_{ji}`$ on every unordered pair $`i,j`$ of $`[K]`$. Given query access to integer functions $`W_i`$ of the $`(K-1)\lambda`$ incident bits, with $`|W_i|\lt 2^B`$, compute the integer
>
> ```math
> \sum_{(z_{ij})}\prod_{i=1}^{K} W_i((z_{ij})_{j\ne i}).
> ```
>
> The bound on operations and state size is at most
>
> ```math
> T=2^{O(K^2\lambda/\sqrt{\log K})}\bigl(K(\lambda+B+1)\bigr)^{O(K^2)}.
> ```
>
> The operations are queries or steps computable in polynomial time in the state size; the largest admissible level below an input bound can be found in polynomial time in that bound (with unary level sizes).

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `main.tex`, not listed: 3 lemmas, 1 remark.</sub>

## sparse_rational_points

**Parsimonious smoothification of rational Diophantine problems — Undecidability for sparse quadratic complete intersections with surjective local projections** — [`paper.tex`](sparse_rational_points/paper.tex)

Packet notes: [`README.md`](sparse_rational_points/README.md).

**Theorem** (Parsimonious local-universal smoothification) · `thm:main`

> There is an effective transformation $`f\mapsto (Y_f,\pi_f)`$, where $`Y_f`$ is a smooth geometrically integral affine complete intersection of dimension $`n+2`$ and $`\pi_f:Y_f\to\mathbb A^n`$ is a smooth surjective morphism, such that:
>
> **1\.** $`\pi_f:Y_f(\mathbb Q)\to V_f(\mathbb Q)`$ is a bijection. Its inverse on $`V_f(\mathbb Q)`$ is explicitly computable, including all auxiliary coordinates.
>
> **2\.** For every completion $`k`$ of $`\mathbb Q`$, the map $`Y_f(k)\to k^n`$ is surjective. In fact, there are infinitely many points above every tuple in $`k^n`$.
>
> **3\.** The equations of $`Y_f`$ can be chosen with total degree at most two, every monomial squarefree, coefficients in $`\lbrace -1,0,1\rbrace`$, at most three monomials per equation, at most three distinct variables per equation, and each variable occurring in at most three equations.
>
> **4\.** Given a division-free straight-line circuit for $`f`$ with integer constants, the size of the sparse presentation is linear in the circuit size plus the bit lengths of its constants and the number of inputs.
>
> The source $`V_f`$ need not be reduced, smooth or irreducible, and $`f`$ may be constant or zero. The conclusion concerns a bijection of rational points, not an isomorphism between $`Y_f`$ and $`V_f`$ as schemes.

**Corollary** (Restricted rational Hilbert tenth problem) · `cor:und`

> Assuming Input H, no algorithm decides rational-point existence on the promised class of smooth geometrically integral affine complete intersections with the sparse presentation of Theorem [thm:main] and points at every completion. Indeed, restricted rational solvability has Turing degree $`0'`$ in the oracle-promise sense, and there are computable many-one reductions in both directions between unrestricted rational solvability and this restricted problem (the forward reduction always satisfies the promise).

**Corollary** (Diophantine images with completely unrestrictive local images) · `cor:images`

> Suppose $`S\subseteq\mathbb Q^r`$ is specified by $`\exists \mathbf y\in\mathbb Q^s\ f(\mathbf x,\mathbf y)=0`$. There is a smooth geometrically integral sparse affine complete intersection $`Y`$ and a smooth surjective morphism $`Y\to\mathbb A^r`$ whose rational image is $`S`$, whose image on points over each completion is the entire $`k^r`$, and whose rational fiber over each $`\mathbf x`$ is in bijection with the original set of witnesses $`\mathbf y`$.

**Corollary** (No computable height bound) · `cor:height`

> Assuming Input H, there is no total computable function of the binary description length of the sparse equation list bounding the smallest rational-point height of every soluble instance in the promised class. The same is true for a proposed bound computable directly from the full equation list.

<sub>Also in `paper.tex`, not listed: 6 lemmas.</sub>

## sparse_reconstruction_2026-11-30

**Sparse observations on noisy trees — Sharp budgets, exact capacity selection, and an iterated-logarithm phase boundary** — [`paper.tex`](sparse_reconstruction_2026-11-30/paper.tex)

Packet notes: [`README.md`](sparse_reconstruction_2026-11-30/README.md).

**Theorem** (Sharp support-budget comparison) · `thm:capacity-sparse`

> Suppose every root-to-terminal path has total cost $`D^2`$:
>
> ```math
> \sum_{e\in[\rho,b]}a_e=D^2\qquad(b\in B).
> ```
>
> Write $`C=C_B`$ and $`C_k=\max_{|S|\le k}C_S`$. For $`D\gt 0`$ and every integer $`k\ge1`$,
>
> ```math
> \left(C^{-1}+D/k\right)^{-1}
>  \le C_k\le\min\lbrace C,k/D\rbrace .
> ```
>
> The lower bound has a deterministic construction. In particular, $`C_k`$ lies within a factor of two of $`\min\lbrace C,k/D\rbrace`$. If $`D=0`$, every nonempty support has infinite capacity.

**Theorem** (All budgets, uniformly in the tree) · `thm:sensor-law`

> Under Assumption [ass:repository], suppose $`R_b=A\in(0,1]`$ for every $`b\in B`$. For each integer $`k\ge1`$,
>
> ```math
> \boxed{\quad
>  10^{-6}\min\lbrace \mathcal I_{\rm full},kA\rbrace
>  \le\mathcal I_k^*\le\min\lbrace \mathcal I_{\rm full},kA\rbrace .
>  \quad}
> ```
>
> The constants are universal. Quantile rounding of a capacity-minimizing flow attains the lower bound.

**Corollary** (Sharp depth-dependent sampling cost) · `cor:sensor-cost`

> On an arbitrary locally finite infinite tree with a common parameter $`0\lt \lambda\lt 1`$, suppose observing each complete level reconstructs the root. There are deterministic subsets $`S_n\subseteq L_n`$ of size at most $`\lceil\lambda^{-2n}\rceil`$ whose root information has a positive uniform lower bound. Conversely, $`|S_n|\lambda^{2n}\to0`$ forces $`\mathcal I(S_n)\to0`$.

**Theorem** (Every greedy prefix is capacity-optimal) · `thm:greedy-exact`

> Suppose all edge weights are strictly positive. Starting with $`S_0=\varnothing`$, choose at step $`j`$ any previously unselected terminal $`b`$ maximizing
>
> ```math
> C_\rho(S_j\cup\lbrace b\rbrace )-C_\rho(S_j),
> ```
>
> and set $`S_{j+1}=S_j\cup\lbrace b\rbrace`$. Then, for every $`0\le k\le |B|`$,
>
> ```math
> C_\rho(S_k)=\max_{|S|\leq k}C_\rho(S).
> ```
>
> For $`k\gt |B|`$, set $`S_k=B`$. Consequently, under the accepted four-state posterior input, the same sets satisfy
>
> ```math
> \mathcal I(S_k)\geq10^{-6}\max_{|S|\leq k}\mathcal I(S),
>        \qquad \mathcal I(S)=m(S)/3,
> ```
>
> for arbitrary unequal terminal attenuations.

**Theorem** (Sharp environmental phase boundary) · `thm:environment-phase`

> Under Assumption [ass:repository], fix any $`c,b\in\mathbb R`$. For the model [eq:environment-channel], reconstruction holds for almost every environment if and only if
>
> ```math
> c\gt \frac32
>  \quad\hbox{or}\quad
>  \left(c=\frac32\ \hbox{and}\ b\gt 1\right).
> ```
>
> For every other pair $`(c,b)`$ it fails for almost every environment. In particular, both equality cases are resolved: $`c=3/2,b=1`$ belongs to the nonreconstruction phase.

**Corollary** (Critical observation cost) · `cor:environment-sensors`

> In the reconstruction region of Theorem [thm:environment-phase], the optimal nonadaptive observation count for preserving some fixed positive posterior information is, for almost every fixed environment,
>
> ```math
> \Theta_{\rm env}\!\left(A_n^{-1}\right)
>  =\Theta_{\rm env}\!\left(
>  d^n e^{-h(n)-\sigma S_n}\right).
> ```
>
> More precisely, the finite-budget theorem of this paper gives $`\mathcal I_n^*(k)\asymp\min\lbrace \mathcal I_n^{\rm full},kA_n\rbrace`$, with the universal constants of Theorem [thm:sensor-law]. Hence a sequence of budgets has a positive limiting lower bound on achievable information exactly when $`\liminf_n k_nA_n\gt 0`$. Any budget $`o(A_n^{-1})`$ gives information tending to zero.

<sub>Also in `paper.tex`, not listed: 1 assumption.</sub>

## split_prime_cubes

**Prime-polynomial Hilbert cubes of completely split primes at quadratic logarithmic discriminant height** — [`paper.tex`](split_prime_cubes/paper.tex)

Packet notes: [`README.md`](split_prime_cubes/README.md).

**Theorem** (Uniform finite-scale cube theorem) · `thm:main`

> Fix $`m\ge1`$ and polynomials $`h_1,\ldots,h_m`$ as above. There are constants $`A,E\ge1`$ depending only on this list such that for every Galois field $`K/\mathbb Q`$ that is totally real or CM, and every integer $`X`$ satisfying
>
> ```math
> X\ge10^6 L^2,\qquad X\ge A(n\log(3X))^E,
> ```
>
> there are pairwise vertex-disjoint cubes contained in $`S_K(X)`$, with the following properties:
>
> **1\.** each has side lengths $`d_i=h_i(r_i)\gt 0`$ for distinct rational primes $`r_i`$;
>
> **2\.** each has $`d_i\gt \sum_{j\lt i}d_j`$ and diameter at most $`A(n\log(3X))^E`$;
>
> **3\.** the cubes cover more than half of $`S_K(X)`$. Their number is at least $`X/(2^{m+2}n\log(3X))`$.
>
> Any fixed finite list of primes may also be forbidden as parameters $`r_i`$, on changing $`A,E`$ only. For each fixed bound $`n_0`$ on $`n`$, the second condition in [eq:conditions] holds at $`X=\lceil10^6L^2\rceil`$ for sufficiently large $`\Delta`$, uniformly in the field. In particular the diameter at this height is $`O_{n_0,h_1,\ldots,h_m}((\log\log\Delta)^E)`$.

**Theorem** (Quantitative cube packing) · `thm:comb`

> Let $`D_1,\ldots,D_m\subseteq\mathbb Z_{\gt 0}`$ satisfy the hypothesis of Lemma [lem:popular], with common $`C\ge1`$ and $`0\lt c\le1`$ (take the maximum and minimum, respectively). Let $`R_0\ge0`$ be an integer. There are constants $`K_m,E_m\ge1`$ depending only on $`C,c,m,R_0`$ such that, if $`N\ge K_m\delta^{-E_m}`$, then any $`A\subseteq[1,N]`$ of size $`\ge\delta N`$ contains a cube with $`d_i\in D_i`$, $`d_i\gt R_0+\sum_{j\lt i}d_j`$, and $`\sum_i d_i\le K_m\delta^{-E_m}`$. Its existence persists in every subset of size at least $`\delta N`$.

**Corollary** (Simultaneous quadratic residues) · `cor:quad`

> Fix $`s,m\ge1`$. For any nonzero squarefree integers $`u_1,\ldots,u_s`$, let $`K=\mathbb Q(\sqrt{u_1},\ldots,\sqrt{u_s})`$. At sufficiently large $`\Delta_K`$, there are $`2^m`$ distinct primes at height $`O_s((\log\Delta_K)^2)`$ with diameter $`O_{s,m}((\log\log\Delta_K)^{E})`$, each satisfying
>
> ```math
> \left(\frac{u_j}{p}\right)=1\quad(1\le j\le s),
> ```
>
> and forming a cube with side lengths $`(r_i-1)^2`$ for distinct primes $`r_i`$. Here $`E`$ depends only on $`m`$ and the chosen polynomial.

**Corollary** (Exact local criterion for universal split-prime cubes) · `cor:local`

> Let $`h_1,\ldots,h_m\in\mathbb Z[t]`$ have degree at least two and positive leading coefficients, without imposing prime-intersectivity in advance. The following are equivalent:
>
> **1\.** Every $`h_i`$ is prime-intersective.
>
> **2\.** For every totally real or CM Galois field $`K/\mathbb Q`$ and every real bound $`M`$, there exists a cube of completely split rational primes, all its vertices greater than $`M`$, with positive side lengths $`h_i(r_i)`$ for distinct primes $`r_i\gt M`$ and with all vertices distinct.
>
> **3\.** The property in (2) holds for all cyclotomic fields.

**Theorem** (Mixed grids) · `thm:grid`

> Fix $`k\ge3`$, $`m\ge1`$, the list $`h_i`$ and a degree bound $`n_0`$. For any Galois totally real or CM field $`K`$ with $`n\le n_0`$ and sufficiently large discriminant, at $`X=\lceil10^6L^2\rceil`$ there are $`k2^m`$ distinct split primes in $`(X,3X]`$ of the form
>
> ```math
> a+j d_0+\sum_{i=1}^m\epsilon_i h_i(r_i),\qquad 0\le j\lt k,\quad\epsilon_i\in\lbrace 0,1\rbrace ,
> ```
>
> where $`d_0\gt 0`$ is an integer and $`r_i`$ are distinct primes. Their diameter is at most
>
> ```math
> \exp\lbrace O((1+\log\log\log\Delta)^\gamma)\rbrace ,
> ```
>
> where $`\gamma=\max(1,1/\eta_k)`$ and constants depend on the fixed data. In particular this diameter is $`(\log\Delta)^{o(1)}`$.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 2 remarks.</sub>

## stark-cm-class-numbers

**Stark's class number conjecture for CM fields from a zero-free half-plane, with explicit bounds** — [`main.tex`](stark-cm-class-numbers/main.tex)

Packet notes: [`README.md`](stark-cm-class-numbers/README.md).

**Theorem** (any zero-free half-plane) · `thm:any`

> Let $`\tfrac{255}{256}\le\theta_0\lt 1`$ and let $`K`$ be a CM field of degree $`2n`$ for which $`Z_K(\theta_0)`$ holds. Then
>
> ```math
> \log h^-_K\ \ge\ \log(Q_Kw_K)+0.008\,\log d_K+0.1067\,n-51.52-\frac{0.0359}{1-\theta_0}.
> ```

**Corollary** (Stark's conjecture) · `cor:stark`

> Suppose that for some $`\theta_0\lt 1`$ the hypothesis $`Z_K(\theta_0)`$ holds for every CM field $`K`$; by (QRH) this is the case with $`\theta_0=31/32`$. Then for every $`H`$ there are only finitely many CM fields with relative class number at most $`H`$, hence only finitely many with class number at most $`H`$, and they are effectively bounded: $`n`$ and $`\log d_K`$ are at most explicit linear functions of $`\log H`$.

*Proof uses an imported input. Follows from thm:any only given zero-free half-plane; unconditional Stark case relies on imported (QRH) Lean theorem.*

**Theorem** ($`\theta_0=31/32`$) · `thm:qrh`

> Let $`K`$ be a CM field of degree $`2n`$ for which $`Z_K(31/32)`$ holds. Then:
>
> **(a)** $`\log h^-_K\ge\log(Q_Kw_K)+0.14704\,n-14.1867`$. In particular $`h^-_K\gt 1`$ if $`n\ge92`$, and in general $`n\le 91.77+6.81\log h^-_K`$.
>
> **(b)** $`\log h^-_K\ge\log(Q_Kw_K)+0.0124\,\log d_K+0.1052\,n-36.59`$.
>
> **(c)** $`\log h^-_K\ge\log(Q_Kw_K)+0.2210\,n-105.10`$; thus $`(h^-_K)^{1/n}\ge1.247-o(1)`$ as $`n\to\infty`$.
>
> **(d)** If $`h^-_K=1`$, then $`n\le91`$ and $`\log d_K`$ is at most the value listed for $`n`$ in Table [tab:Q].

**Corollary** · `cor:qrh`

> Granting (QRH): every CM field with relative class number one has degree at most $`182`$ and root discriminant at most the bound of Table [tab:Q]. This holds for all CM fields, normal or not.

*Proof uses an imported input. Granting (QRH) (imported Cureton-Thorner Lean result); derived from thm:qrh table.*

**Theorem** (Riemann hypothesis) · `thm:rh`

> Let $`K`$ be a CM field of degree $`2n`$ for which $`Z_K(\tfrac12)`$ holds. Then:
>
> **(a)** $`\log h^-_K\ge\log(Q_Kw_K)+0.26422\,n-11.9278`$. In particular $`h^-_K\gt 1`$ if $`n\ge43`$, and in general $`n\le 42.53+3.79\log h^-_K`$.
>
> **(b)** $`\log h^-_K\ge\log(Q_Kw_K)+0.0249\,\log d_K+0.3042\,n-90.07`$.
>
> **(c)** $`\log h^-_K\ge\log(Q_Kw_K)+0.5434\,n-100.16`$.
>
> **(d)** If $`h^-_K=1`$, then $`n\le42`$ and $`\log d_K`$ is at most the value listed for $`n`$ in Table [tab:R].

**Corollary** · `cor:rh`

> Granting (RH), i.e. the three cited theorems as formalized in [Ax]: every CM field with relative class number one has degree at most $`84`$.

*Proof uses an imported input. Granting (RH): imported erh-totally-real Lean development resting on three literature axioms.*

**Theorem** (asymptotics under RH) · `thm:asymp`

> For every $`\varepsilon\gt 0`$ there is a constant $`C_\varepsilon`$ such that for every CM field $`K`$ with $`Z_K(\tfrac12)`$,
>
> ```math
> \log h^-_K\ \ge\ \bigl(\tfrac12-\varepsilon\bigr)\log\frac{d_K}{d_k^2}+\Bigl(\frac{1-\vartheta}{2}-\varepsilon\Bigr)\log d_k
>  -\bigl(\log 2\pi-\vartheta\,c_{\mathbb{R}}+\varepsilon\bigr)\,n-C_\varepsilon .
> ```
>
> Consequently
>
> ```math
> \liminf_{n\to\infty}\ \min_{[K:\mathbb{Q}]=2n}\ (h^-_K)^{1/n}\ \ge\ e^{c_{\mathbb{R}}-\log 2\pi}=\sqrt{\tfrac{2}{\pi}}\;e^{\pi/4+\gamma/2}=2.3355\ldots,
> ```
>
> the minimum being over all CM fields of degree $`2n`$ satisfying $`Z_K(\tfrac12)`$.

**Proposition** (field side) · `prop:field`

> Let $`k`$ be totally real of degree $`n`$, let $`\tfrac12\le\theta_0\lt 1`$, and suppose $`\zeta_k(s)\ne0`$ for $`\mathop{\mathrm{Re}} s\gt \theta_0`$. Let $`F`$ be as in [eq:F] with $`\theta_0-\frac12\le b_F\le\frac12`$. Then
>
> ```math
> \log d_k\ \ge\ n\,\kappa(F)-E(F)+2\sum_{\mathfrak{p}}W_F(\mathrm{N}\mathfrak{p}).
> ```

**Proposition** (zero side) · `prop:zero`

> Let $`K`$ be a CM field such that $`\zeta_K(s)\ne0`$ for $`\mathop{\mathrm{Re}} s\gt \theta_0`$, and let $`(s_i,u_i),(s_j,c_j)`$ be a kernel datum for $`\theta_0`$. Then
>
> ```math
> \log\Lambda(1,\chi)\ \ge\ \sum_iu_i\log\Lambda(s_i,\chi)-\sum_jc_j\frac{\Lambda'}{\Lambda}(s_j,\chi).
> ```

**Theorem** (master inequality) · `thm:master`

> Let $`\mathcal D`$ be a data set for $`\theta_0`$ and let $`K`$ be a CM field of degree $`2n`$ for which $`Z_K(\theta_0)`$ holds. Then
>
> ```math
> \log h^-_K\ \ge\ \log(Q_Kw_K)+\frac\sigma2\log\mathrm{N}\mathfrak{d}_{K/k}+\frac\tau2\log d_k+C\,n-B
>  \ \ \ge\ \ \log(Q_Kw_K)+\frac\tau4\log d_K+C\,n-B .
> ```

**Corollary** · `cor:bounds`

> In the situation of Theorem [thm:master] let $`H\ge h^-_K`$. If $`C\gt 0`$, then $`n\le\bigl(B+\log(H/2)\bigr)/C`$. If $`\tau\gt 0`$, then $`\log d_K\le\frac4\tau\bigl(B-Cn+\log(H/2)\bigr)`$.

<sub>Also in `main.tex`, not listed: 2 definitions, 4 lemmas, 2 remarks.</sub>

## submodular_flow_research

**Approximate counting and sampling of optimal integral submodular flows — Binary capacities, convex costs, and a two-constraint hardness boundary** — [`paper.tex`](submodular_flow_research/paper.tex)

Packet notes: [`README.md`](submodular_flow_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported input, OpenAI family 114) `thm:input`.

**Theorem** (Flow counting and optimization) · `thm:main`

> Under Input Theorem [thm:input], there are uniform algorithms with the following properties for [eq:flows]:
>
> **(i)** For every $`0\lt \epsilon,\delta\lt 1`$, approximate $`|\mathcal F|`$ within relative error $`\epsilon`$ with failure probability at most $`\delta`$, returning zero on every execution if $`\mathcal F=\varnothing`$.
>
> **(ii)** For a separable discrete-convex cost $`C`$, compute the exact minimum when feasible, and approximate $`|\mathop{\mathrm{arg\,min}}\limits_{f\in\mathcal F} C(f)|`$ with the same guarantees, taking the count to be zero when infeasible.
>
> **(iii)** When the respective family is nonempty, sample a member of it with total variation distance at most $`\eta`$ from the uniform law, for any rational $`0\lt \eta\lt 1`$.
>
> The counting algorithms have polynomial worst-case bit cost and oracle-call count in the binary input length, $`\epsilon^{-1}`$ and $`\log(\delta^{-1})`$. Sampling has polynomial worst-case cost in the input length and $`\eta^{-1}`$. Every returned sample is feasible (and optimal in the optimal case). Oracle evaluation time is excluded, but reading and writing the oracle arguments is included.

*Proof uses an imported input. Under imported Input Theorem (FPRAS for polymatroid intersection, OpenAI family 114); algorithms proved from it.*

**Theorem** (Distinct realizable imbalances) · `thm:patterns`

> With the same assumptions, let $`\mathcal Y=\lbrace Df:f\in\mathcal F\rbrace`$. The number $`|\mathcal Y|`$ admits an FPRAS and almost-uniform sampling with the guarantees of Theorem [thm:main]. This counts distinct vectors, regardless of how many different integral flows realize them. The same holds for minimum-cost imbalance vectors under a separable discrete-convex cost on the vertex coordinates, and for the set of integer imbalance vectors realizable in each of two networks on the same vertex set (with separate binary bounds, and without any additional submodular constraint). Each sampled vector can be lifted to an actual integral flow in polynomial time in each relevant network.

*Proof uses an imported input. We now prove Theorem patterns using Theorem input (imported FPRAS).*

**Theorem** (A hardness boundary) · `thm:hard`

> Replace the single imbalance condition by $`Df\in B(g_1)\cap B(g_2)`$, where each $`g_i`$ is an integral fully submodular function, and $`B`$ is the base polyhedron defined below. Feasibility is NP-complete for explicit simple instances with $`l=0,u=1`$, even when each constraint individually has an integral feasible flow. In this subclass the two functions are direct sums of modular functions and partition-matroid ranks. Counting the flows is parsimoniously at least as hard as counting perfect three-dimensional matchings. An FPRAS for this two-constraint class would imply $`\mathsf{RP}=\mathsf{NP}`$.

**Proposition** (Exact bijection) · `prop:bijection`

> Equations [eq:ports] give an affine bijection, with integral inverse, between the real flow polytope in [eq:flows] and $`B(r_1)\cap B(r_2)`$, and hence a bijection of their integral points.

**Theorem** (Counting minimizers of separable convex polymatroid intersection) · `thm:convex`

> Let $`r_1,r_2`$ be equal-total-rank integer polymatroid functions on $`E`$ with polynomial-bit rank oracles. Let $`U_i\in\mathbb Z_{\geq 0}`$ be binary bounds on all coordinates of their common bases (e.g. $`U_i=\min(r_1(\lbrace i\rbrace ),r_2(\lbrace i\rbrace ))`$). For each $`i`$, let $`\psi_i:[0,U_i]\cap\mathbb Z\to\mathbb Q`$ be discrete convex with exact polynomial-bit value oracles. Under Input Theorem [thm:input], there is an FPRAS for the number of minimizers of $`\sum_i\psi_i(x_i)`$ over integral common bases. An exact optimal value and a minimizing integral point, if nonempty, can be computed deterministically in polynomial oracle-bit time. The counting reduction produces an integer translate of another common-base instance.

Stated in the paper but not proved there:

**Theorem** (Imported input, OpenAI family 114) · `thm:input`

> Let $`r_1,r_2`$ be rank functions on an explicitly enumerated set $`E`$, with equal total rank $`R`$ given in binary. Given exact value oracles, there is a uniform FPRAS for
>
> ```math
> Z=|B(r_1)\cap B(r_2)\cap\mathbb Z^E|.
> ```
>
> It returns zero on every execution if $`Z=0`$ and its oracle calls and additional bit operations are bounded on every execution by a polynomial in $`|E|`$, the binary input length, $`\epsilon^{-1}`$ and $`\log(\delta^{-1})`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

## subquadratic_determinant_ilp_2026-12-01

**Subquadratic determinant dependence in integer programming — An exact convolution transfer through short lattice quotients** — [`subquadratic_determinant_ilp.tex`](subquadratic_determinant_ilp_2026-12-01/subquadratic_determinant_ilp.tex)

Packet notes: [`README.txt`](subquadratic_determinant_ilp_2026-12-01/README.txt).

Imported inputs, stated below but not proved in the packet: Corollary (An explicit exponent from the supplied repository) `cor:1999`.

**Theorem** (Uniform convolution transfer) · `thm:transfer`

> Fix $`1\le\rho\le2`$. Suppose that ordinary min-plus convolution of two length-$`s`$ arrays of signed $`B`$\-bit integers is computable exactly in
>
> ```math
> s^\rho\mathop{\mathrm{poly}}(B+\log(s+2))
> ```
>
> bit operations. Then standard-form integer programming admits an exact algorithm with complexity
>
> ```math
> 2^{O(r)}\Delta_{\!\Lambda}(A)^\rho\mathop{\mathrm{poly}}(L).
> ```
>
> The algorithm either reports infeasibility, returns an optimal integer solution and its value, or returns an integer feasible point and a nonnegative integer vector $`d`$ with $`Ad=0`$ and $`c^Td\lt 0`$.
>
> If the convolution algorithm is deterministic with a worst-case bound, so is the resulting algorithm. If it is Las Vegas with an expected-time bound, the resulting algorithm is Las Vegas with the corresponding expected-time bound. Preprocessing, the additive encoding, and witness decoding are deterministic.

**Theorem** (Uniform local additive encoding) · `thm:hash`

> One can deterministically construct a prime $`p\le256^r\Delta`$ and $`v\in\mathbb F_p^r`$ in $`2^{O(r)}\Delta\mathop{\mathrm{poly}}(L)`$ bit operations such that
>
> ```math
> h(z)=v\cdot z\pmod p
> ```
>
> is nonzero on $`D`$. For every real center $`c`$, let $`S_c=\lbrace z\in\mathbb Z^r:\left\lVert z-c\right\rVert_{Q}\le R\rbrace`$. Then:
>
> **1\.** $`h`$ is injective on $`S_c`$ and on $`S_c+S_c`$;
>
> **2\.** if $`x,y\in S_c`$, $`z\in S_{2c}`$, and $`h(x)+h(y)=h(z)`$, then $`x+y=z`$.
>
> The same map works for all centers simultaneously.

**Corollary** (Exact cyclic transition) · `cor:cyclic`

> For $`f:S_c\to\mathbb Z\cup\lbrace +\infty\rbrace`$, form a length-$`p`$ array $`F[h(x)]=f(x)`$ and set all unused entries to $`+\infty`$. Then, for every $`z\in S_{2c}`$,
>
> ```math
> (F\star_pF)[h(z)]
>  =\min_{\substack{x,y\in S_c\\x+y=z}}(f(x)+f(y)),
> ```
>
> where $`\star_p`$ denotes cyclic min-plus convolution.

Stated in the paper but not proved there:

**Corollary** (An explicit exponent from the supplied repository) · `cor:1999`

> Accept the real-input min-plus product assertion of [AVW26, Theorem 35], as requested in the research brief. Then there is an exact Las Vegas algorithm for standard-form integer programming with expected bit complexity
>
> ```math
> \boxed{2^{O(r)}\Delta_{\!\Lambda}(A)^{1999/1000}\mathop{\mathrm{poly}}(L).}
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `subquadratic_determinant_ilp.tex`, not listed: 1 definition, 9 lemmas.</sub>

## three_layers_and_unit_circle

**The support of depth-three linear optics** — [`three_layers/three_layers.tex`](three_layers_and_unit_circle/three_layers/three_layers.tex)

**Simultaneous generators on the rational unit circle** — [`unit_circle/unit_circle.tex`](three_layers_and_unit_circle/unit_circle/unit_circle.tex)

Packet notes: [`README.md`](three_layers_and_unit_circle/README.md).

### `three_layers/three_layers.tex`

**Theorem** · `th:main`

> For depth-three real linear-optical circuits with collision-free input, deciding whether a specified collision-free output is suppressed is $`\mathsf{C}_{=}\mathsf P`$\-complete under polynomial-time many-one reductions when the gate alphabet consists of
>
> ```math
> \mathsf H=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}
> ```
>
> and bypass wires. Hardness already holds with at most four modes per input photon. A polynomial-time classical generator of the correct support for this family implies $`\mathsf{PH}=\Sigma_2^{\mathsf P}`$.

**Theorem** · `th:algebra`

> Assume the real-field permanent circuit bound in *VP*$`\ne`$ VNP over every field [anthropic]. There is an explicit sequence of fixed depth-three architectures, with $`N=12m^2-9m`$ photons and $`O(N)`$ modes, for which any real division-free arithmetic circuit computing the designated probability exactly for every permitted tuning has size $`N^{\Omega((\log N)^{1/3})}`$. The circuit may use arbitrary real constants and receives the entries of all the optical gates. Only $`m^2`$ middle-layer gates vary. They may each be restricted to any open interval of tunings about its designated zero-amplitude setting.

*Proof uses an imported input. Assumes real-field permanent circuit bound (Anthropic VP vs VNP); proof in arithmetic lower bound section.*

**Theorem** · `th:complexprojection`

> For this family, assume the respective permanent lower bounds in [anthropic,oai-border]. A division-free arithmetic circuit over $`\mathbb C`$ computing $`\mathcal P_m`$ on the physical gate settings requires $`N^{\Omega((\log N)^{1/3})}`$ gates. A determinant with complex affine-linear entries in the supplied coordinates computing $`\mathcal P_m`$ requires order $`\Omega(N^{3/2})`$. The circuit bound also holds for the Laurent-series approximation model described below. The determinant bound holds even for a sequence of determinants of fixed order converging pointwise at every physical setting.

<sub>Also in `three_layers/three_layers.tex`, not listed: 1 lemma.</sub>

### `unit_circle/unit_circle.tex`

**Theorem** · `thm:main`

> The following conditions are equivalent.
>
> **(i)** Infinitely many good primes are primitive for $`\mathcal P`$.
>
> **(ii)** Every $`P_i`$ has infinite order, and $`\prod_{i\in I}P_i\notin T(\mathbb Q)^2`$ for every odd-cardinality subset $`I\subseteq\lbrace 1,\ldots,m\rbrace`$.
>
> **(iii)** The primitive primes of each of the two signs $`\varepsilon_p=\pm1`$ have a positive natural density.
>
> The two densities in (iii) are equal. For every modulus $`d`$ and every unit $`a\bmod d`$, the primitive primes in the classes $`a\bmod d`$ and $`-a\bmod d`$ also have equal natural densities.

*Proof uses an imported input. Density assertions made under assumed TR (totally real Dedekind GRH from AxiomMath); algebraic part unconditional.*

**Theorem** · `thm:density`

> For either specified value of $`\varepsilon_p`$ the density is
>
> ```math
> 2^{-r-2}\sum_{\substack{v\in\mathbb F_2^{r+1}\\Bv=\mathbf 1}}
>  \prod_{\ell\ {\rm odd\ prime}}\!
>  \bigl(1-\kappa_\ell(v)(1-h_\ell)\bigr),
> ```
>
> where $`v=(v_0,v_1,\ldots,v_r)`$ and
>
> ```math
> \kappa_\ell(v)=
>  \begin{cases}
>   1/(\ell-1), & \ell\notin\lbrace q_1,\ldots,q_r\rbrace ,\\
>   2/(\ell-1), & \ell=q_j,\ v_j=0,\\
>   0,          & \ell=q_j,\ v_j=1.
>  \end{cases}
> ```
>
> Each displayed product is strictly positive. If $`Bv=\mathbf1`$ has no solution, the sum is zero.

*Proof uses an imported input. Density formula proved under assumed TR (AxiomMath ERH for totally real fields).*

**Theorem** (Prescribed progression) · `thm:ap`

> The density of primitive primes $`p\equiv b\bmod d`$ is
>
> ```math
> \frac{1}{\varphi(d)2^{|J|}}
>  \sum_{\substack{v\text{ as fixed above}\\Bv=\mathbf1}}
>  \prod_{\ell\ {\rm odd\ prime}}
>       \left(1-\kappa_{\ell,b,d}(v)(1-h_\ell)\right),
> ```
>
> where $`\kappa_{\ell,b,d}(v)=\boldsymbol1_{b\equiv\varepsilon\bmod\ell}`$ when $`\ell\mid d`$, and $`\kappa_{\ell,b,d}(v)=\kappa_\ell(v)`$ otherwise. This is positive precisely when the displayed binary system has a solution consistent with the fixed bits and $`h_\ell\gt 0`$ for every odd $`\ell\mid d`$ with $`b\equiv\varepsilon\bmod\ell`$. These are finite tests. If one fails, there are at most finitely many primitive primes in the progression.

*Proof uses an imported input. Progression density proved under assumed TR input.*

**Theorem** · `thm:joint`

> Suppose each $`P_i`$ has infinite order. For every subset $`S\subseteq\mathbb Z_{\gt 0}^m`$, every modulus $`d`$, and every unit $`b\bmod d`$, the primes with $`\boldsymbol I(p)\in S`$ and $`p\equiv b\bmod d`$ have a natural density equal to the density for $`-b\bmod d`$. In particular the entire joint index distribution conditional on splitting in $`\mathbb Q(i)`$ agrees with that conditional on inertia.

<sub>Also in `unit_circle/unit_circle.tex`, not listed: 4 lemmas.</sub>
