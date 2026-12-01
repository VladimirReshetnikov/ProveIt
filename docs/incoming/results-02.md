# Incoming results, part 2 of 7

Theorem, proposition and corollary statements from the packets `cubic_class_number_clusters` to `four_cycle_research`. [`README.md`](README.md) explains how they were extracted and what the proof notes mean.

## cubic_class_number_clusters

**Arbitrary class-number contrasts in clusters of almost identical totally real cubic fields — Explicit fundamental units, disjoint ramification, and a smooth full-support joint law** — [`paper.tex`](cubic_class_number_clusters/paper.tex)

Packet notes: [`README.md`](cubic_class_number_clusters/README.md).

**Theorem** (Class-number clusters) · `thm:main`

> For every fixed integer $`r\geq1`$ there are explicit distinct nonnegative integer shifts $`b_1=0\lt b_2\lt \cdots\lt b_r`$ and a positive-density set $`\mathcal T\subseteq\mathbb Z_{\gt 0}`$ with the following properties, assuming Inputs S and Z below.
>
> **1\.** For every $`t\in\mathcal T`$, the fields $`K_{t+b_i}`$ are totally real cubic fields, with
>
> ```math
> \mathcal O_{K_{t+b_i}}=\mathbb Z[\alpha_{t+b_i}],\qquad
>  \mathcal O_{K_{t+b_i}}^\times=\lbrace \pm\alpha_{t+b_i}^{m}(\alpha_{t+b_i}+1)^n:m,n\in\mathbb Z\rbrace .
> ```
>
> Their discriminants are the distinct positive squarefree integers $`\Delta_{t+b_i}=D(t+b_i)`$, which are pairwise coprime. The compositum of their Galois closures has group $`S_3^r`$ over $`\mathbb Q`$.
>
> **2\.** Uniformly in the finitely many indices, as $`t\to\infty`$ in $`\mathcal T`$,
>
> ```math
> \begin{aligned}
> \Delta_{t+b_i}&=t^4+O_r(t^3), &
>  \max_{i,j}\lvert \Delta_{t+b_i}-\Delta_{t+b_j}\rvert&=O_r(t^3),\\
>  R_{t+b_i}&=(\log t)^2+O_r((\log t)/t), &
>  \max_{i,j}\lvert R_{t+b_i}-R_{t+b_j}\rvert&=O_r((\log t)/t).
> \end{aligned}
> ```
>
> **3\.** If $`t`$ is chosen uniformly from $`\mathcal T\cap[1,X]`$ and $`X\to\infty`$, then the random vector
>
> ```math
> \left(\frac{4(\log t)^2}{t^2}h_{t+b_i}\right)_{i=1}^r
> ```
>
> converges in distribution to a law having a $`C^\infty`$, strictly positive density at every point of $`(0,\infty)^r`$. The law is described explicitly as a convergent random Euler product in Theorem [thm:law].
>
> In particular for any $`\lambda_1,\ldots,\lambda_r\gt 0`$ and $`\epsilon\gt 0`$, the set of $`t\in\mathcal T`$ such that every coordinate in [eq:normalized] differs from $`\lambda_i`$ by less than $`\epsilon`$ has positive natural density. One can prescribe any relative class-number ordering, or approximate any vector of positive ratios $`h_{t+b_i}/h_{t+b_1}`$ ($`i\geq2`$), with positive lower density, while the discriminant ratios tend to one and regulator differences tend to zero.

*Proof uses an imported input. Proved in paper from imported squarefree-quartic theorem (Input S) and ERH for totally real fields (Input Z).*

**Proposition** (Density and finite local law) · `prop:sieve`

> Relative to $`t\equiv t_0\pmod Q`$, the set $`\mathcal T`$ has density
>
> ```math
> d=\prod_{p\nmid Q}\left(1-\frac{m_p}{p^2}\right)\gt 0.
> ```
>
> Consequently its natural density in the positive integers is $`d/Q`$. For any fixed finite set of primes outside $`Q`$, the residue classes of $`t\in\mathcal T`$ modulo their squares are asymptotically independent, uniform on the corresponding $`S_p`$. At primes dividing $`Q`$ the residue class modulo $`p`$ is fixed.

**Theorem** (Joint limiting law) · `thm:law`

> Under Inputs S and Z, the vectors $`(\log\kappa_{K_{t+b_i}})_i`$ for uniform $`t\in\mathcal T\cap[1,X]`$ converge weakly to $`Z=\sum_p Z_p`$. The normalized class-number vector [eq:normalized] converges weakly to $`\mathcal L=(e^{Z_i})_i`$.

**Theorem** (Full-support smooth law) · `thm:smooth`

> The distribution of $`Z`$ has a bounded $`C^\infty`$ density on $`\mathbb R^r`$ that is strictly positive everywhere. Consequently the law of $`\mathcal L`$ has a strictly positive $`C^\infty`$ density on $`(0,\infty)^r`$.

<sub>Also in `paper.tex`, not listed: 6 lemmas.</sub>

## cubic_matching_research

**Hard perfect matching on logarithmic-girth cubic graphs — Quadratic-size odd-cut-preserving projections, a sharp SDP relaxation threshold, and fast numerical evaluation** — [`paper.tex`](cubic_matching_research/paper.tex)

Packet notes: [`README.md`](cubic_matching_research/README.md).

**Theorem** (Structural transfer, independent of the recent claims) · `th:structure`

> For every even $`n\ge32`$ there is a deterministic, polynomial-in-$`n`$ algorithm producing a simple connected bridgeless cubic graph $`G_n`$ on $`N=n(2n-3)`$ vertices with
>
> ```math
> \mathop{\mathrm{girth}}(G_n)\ge g_n:=\lfloor\log_2 n\rfloor-2.
> ```
>
> There is a spanning subgraph $`H_n\subset G_n`$, a partition of the vertices into $`n`$ odd paths $`V_i`$ of size $`2n-3`$, and one distinguished edge $`e_{ij}`$ between each pair $`V_i,V_j`$, with the following properties.
>
> **(i)** Each $`M\in\mathcal M(K_n)`$ has exactly one lift $`\widehat M\in\mathcal M(H_n)`$, and these are all the perfect matchings of $`H_n`$. The restriction of the edge-incidence vector to the coordinates $`e_{ij}`$ gives a linear isomorphism of the face $`\lbrace x\in P(G_n):x_e=0\ (e\notin H_n)\rbrace`$ onto $`P(K_n)`$.
>
> **(ii)** With $`\widehat U=\bigcup_{i\in U}V_i`$, for every $`U\subseteq[n]`$ and every $`M\in\mathcal M(K_n)`$,
>
> ```math
> |\widehat M\cap\delta_{G_n}(\widehat U)|=|M\cap\delta_{K_n}(U)|,\qquad
>  |\widehat U|\equiv |U|\pmod2.
> ```
>
> Consequently $`T_{K_n}(\rho)`$ is a submatrix of $`T_{G_n}(\rho)`$ for every $`\rho\ge0`$.
>
> **(iii)** Set the path weights to $`1`$, the added-edge weights to $`0`$, and the $`e_{ij}`$ weights to independent $`y_{ij}`$. Then $`Z_{G_n}`$ becomes $`Z_{K_n}(y)`$ as an identity over $`\mathbb Z`$. Setting the $`y_{ij}`$ within either half of $`[n]`$ to zero gives $`\mathop{\mathrm{per}}_{n/2}`$. All substitutions are $`0`$, $`1`$ or variables.

**Theorem** (Complexity separation) · `th:main`

> Use the graphs in Theorem [th:structure]. Assume the inputs listed below. As even $`n\to\infty`$:
>
> **(a)** For each fixed $`0\le\rho\lt 1`$, every common SDP relaxation satisfying $`x(\delta_{G_n}(U))\ge1-\rho`$ for all odd $`U`$ has order $`2^{\Omega_\rho(\sqrt N)}`$. It suffices to require these inequalities only for odd unions of the paths $`V_i`$. At $`\rho=1`$, the fractional perfect-matching polytope gives a common relaxation of order $`3N/2`$.
>
> **(b)** Over every field of characteristic other than two, the Laurent-series border arithmetic circuit size of $`Z_{G_n}`$ is at least
>
> ```math
> \exp\!\left(\Omega\left(\frac{(\log N)^2}{(\log\log N)^2}\right)\right).
> ```
>
> The stronger quantitative input is manuscript-level; using just Anthropic's stated formal theorem gives $`\exp(\Omega((\log N)^{4/3}))`$. The same bounds apply to approximation of only the homogeneous component of degree $`N/2`$ (with possibly smaller constants).
>
> **(c)** For binary-encoded nonnegative rational weights, $`Z_{G_n}(w)`$ admits a uniform fully polynomial randomized approximation scheme (FPRAS), including exact detection of zero. There is also a polynomial-time randomized algorithm sampling a perfect matching within any prescribed total-variation error of its weighted Gibbs distribution, when the partition function is positive.
>
> **(d)** On zero-one edge weights, exact deterministic evaluation takes $`2^{O(N/\sqrt{\log N})}`$ bit time using the sparse counting-SAT input. There is no asserted polynomial exact algorithm.

*Proof uses an imported input. Assumes imported inputs I1-I4 (OpenAI PSD rank, permanent circuit bound, FPRAS, Anthropic ETH counting SAT).*

**Corollary** (All constant approximation factors)

> Fix $`\alpha\ge1`$. A common SDP relaxation containing $`P(G_n)`$ and giving, for every nonnegative rational edge-cost vector $`c`$,
>
> ```math
> \inf_{x\in Q}c\cdot x\ge\frac{1}{\alpha}\min_{M\in\mathcal M(G_n)}c\cdot\mathbf1_M
> ```
>
> requires order $`2^{\Omega_\alpha(\sqrt N)}`$. This holds even if the guarantee is required only for strictly positive rational costs.

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

## degree_constrained_forests

**Rank-compressed signed tensor networks for exact degree-constrained forest counting** — [`forest.tex`](degree_constrained_forests/forest.tex)

Packet notes: [`README.md`](degree_constrained_forests/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported Boolean contraction theorem) `thm:import`.

**Theorem** (Degree-constrained forest counting) · `thm:main`

> Assume the Boolean tensor-contraction theorem stated in Section [sec:input]. There is one deterministic algorithm that outputs every coefficient of $`P_G`$ exactly, in
>
> ```math
> (n+m+2)^{O(1)}2^{O\left(\frac{n\log(2+m/n)}{\sqrt{\log(n+2)}}\right)}
> ```
>
> bit operations for $`n\ge1`$, using $`(n+m+2)^{O(1)}`$ bits of working space. The constants are independent of the graph, degree lists, and statistic tables.

*Proof uses an imported input. Section "Proof of the time and space bounds" ends "This completes the proof"; uses the imported Boolean contraction theorem (OpenAI family 378).*

**Proposition** (Contraction identity) · `prop:network`

> The sum of the record contractions multiplied by their external scalars equals $`P_G(X)`$ in $`R_{p,\ell}`$.

**Corollary** (Arbitrary degree lists for spanning trees) · `cor:tree`

> For a simple undirected graph $`G`$ with $`n`$ vertices and $`m`$ edges, and arbitrary allowed degree sets $`D_v\subseteq\lbrace 0,\ldots,n-1\rbrace`$, the number of spanning trees satisfying $`\deg_T(v)\in D_v`$ for every vertex is computable with the time and space bounds of Theorem [thm:main]. The entire distribution of the number of leaves can be output in the same bounds.

**Corollary** (Roots, leaves, and root-constrained forests)

> For the directed problem, all counts by the number of roots are obtained by $`g_v(o,d)=1-o`$; all counts by the number of vertices with no incoming arcs are obtained by $`g_v(o,d)=\mathbf{1}[d=0]`$. Required or forbidden roots and exact in-degree lists are imposed directly through $`L_v`$. Every component has one root, so the first profile also counts by the number of components. These are separate univariate profiles; a joint bivariate profile is not claimed.

*Proof uses an imported input. Direct specialization of the weights g\_v in Theorem thm:main, which uses the imported Boolean contraction theorem.*

**Corollary** (Search, ranking, unranking and sampling)

> The same asymptotic bound, up to polynomial factors, holds for finding a feasible forest, deterministic ranking and unranking in a fixed lexicographic order, and exact uniform sampling using expected polynomially many random bits and expected time of the displayed order. This includes a specified value of the statistic.

Stated in the paper but not proved there:

**Theorem** (Imported Boolean contraction theorem) · `thm:import`

> Fix positive constants $`C,A,b`$. Let $`s\ge2`$ and let $`\mathcal L`$ denote the total encoding length of a bipartite multigraph and its tensor descriptions. Suppose it has at most $`Cs`$ Boolean edges, at most $`\mathop{\mathrm{poly}}(s)`$ vertices, and maximum degree at most $`\lceil s^{9/10}\rceil`$. A vertex tensor takes one bit per incident edge and returns an element of
>
> ```math
> R_{p,\ell}=(\mathbb Z/2^p\mathbb Z)[X]/(X^\ell),\qquad 1\le p,\ell\le Cs.
> ```
>
> Assume a uniform entry evaluator uses at most $`(s+\mathcal L)^b2^{A s^{9/10}}`$ time and $`(s+\mathcal L)^b`$ space. Then the contraction (sum over all edge-bit assignments of the product of vertex entries) can be evaluated deterministically in $`(s+\mathcal L)^{O(1)}2^{O(s/\sqrt{\log s})}`$ bit operations and polynomial working space. Parallel edges have distinct ports; isolated vertices give scalar factors.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `forest.tex`, not listed: 2 lemmas.</sub>

## deterministic_global_rigidity

**Deterministic recognition of generic global rigidity — in time $`\exp\exp(O(\sqrt{\log n}\,\log\log n))=2^{n^{o(1)}}`$** — [`deterministic_global_rigidity.tex`](deterministic_global_rigidity/deterministic_global_rigidity.tex)

Packet notes: [`README.txt`](deterministic_global_rigidity/README.txt).

**Theorem** (Main result) · `thm:main`

> Assume the characteristic-zero hitting-set result stated in [sec:input], in its stronger form. There is one deterministic algorithm which, given a simple graph $`G=([n],E)`$ and a dimension $`1\le d\le n-2`$, decides generic global rigidity in $`\mathbb R^d`$ in
>
> ```math
> \exp\!\exp\!\bigl(O(\sqrt{\log n}\,\log\log n)\bigr)=2^{n^{o(1)}}
> ```
>
> bit operations and $`n^{O(1)}`$ working space. The hidden constants are independent of $`d`$.
>
> On a YES instance put
>
> ```math
> r=nd-\binom{d+1}{2},\quad k=n-d-1,\quad
>  D=r+k(r+1)+d=r(n-d)+n-1.
> ```
>
> The algorithm also outputs
>
> ```math
> p\in\lbrace 0,\ldots,D\rbrace ^{n\times d},\qquad w\in\mathbb Z^{E},
> ```
>
> such that
>
> ```math
> \mathop{\mathrm{affdim}} p=d,\quad \mathop{\mathrm{rank}} R(p)=r,\quad
>  R(p)^Tw=0,\quad \mathop{\mathrm{rank}}\Omega(w)=k.
> ```
>
> Here $`R`$ is the rigidity matrix and $`\Omega`$ the stress matrix, defined in [sec:geometry]. We have $`D\le n^3`$ for $`n\ge3`$, and
>
> ```math
> |w_e|\le \max(1,|E|)\,r!\,D^{r+1}\qquad(e\in E).
> ```
>
> The complete certificate has $`O(n^4\log n)`$ bits, and all four conditions in [eq:checks] are checkable in deterministic polynomial bit time. Every certificate passing those conditions certifies the generic graph property, whether or not it was produced by our construction.

*Proof uses an imported input. Sections 4-9, ending "completing the proofs of thm:main, cor:weak"; uses the imported hitting-set results listed in Section "Exactly what is imported".*

**Corollary** (Weaker source input) · `cor:weak`

> If only the weaker hitting-set theorem in [sec:input] is used, every conclusion of [thm:main] holds with running time
>
> ```math
> \exp\!\exp\!\bigl(O((\log n)^{3/4})\bigr)=2^{n^{o(1)}}.
> ```

*Proof uses an imported input. Proved with thm:main in Section "Full bit-complexity accounting" from the weaker imported source theorem.*

**Theorem** (Affine kernel and matrix-image rank) · `thm:transfer`

> Let $`A(x)\in\mathbb Z[x_1,\ldots,x_\ell]^{a\times b}`$ have affine-linear entries, and let $`\mathcal L:\mathbb Q^b\to\mathbb Q^{u\times v}`$ be an explicitly given linear map with integer coefficients. Write $`K=\mathbb Q(x)`$ and
>
> ```math
> r=\mathop{\mathrm{rank}}_K A,\qquad
>  s=\max_{z\in\ker_K A}\mathop{\mathrm{rank}}_K\mathcal L(z).
> ```
>
> Let $`L\ge3`$ bound the complete binary input length, including matrix dimensions and coefficient lists. The hitting-set input gives a deterministic algorithm computing $`r,s`$ in
>
> ```math
> \exp\exp\bigl(O(\sqrt{\log L}\log\log L)\bigr).
> ```
>
> It also constructs an integer point $`p`$ and an integer vector $`z\in\ker A(p)`$ such that $`\mathop{\mathrm{rank}} A(p)=r`$ and $`\mathop{\mathrm{rank}}\mathcal L(z)=s`$. If a specified nonzero polynomial $`H(x)`$ has circuit size and degree polynomial in $`L`$, and exact integer evaluation polynomial in $`L`$ and evaluation-point bit length, the construction can also ensure $`H(p)\ne0`$. Its description and evaluation procedure are included in the parameter budget. A coordinate box for $`p`$ and auxiliary parameters has upper endpoint
>
> ```math
> r+s(r+1)+\deg H,
> ```
>
> where $`H=1`$ when no extra condition is imposed.

**Proposition** (Exact generic stress-rank test) · `prop:stress`

> For $`\rho=r_*`$, the maximum stress rank at every algebraically generic real placement is $`\sigma`$. Therefore $`G`$ is generically globally rigid in dimension $`d`$ if and only if
>
> ```math
> \rho=r_*,\qquad \sigma=k_*.
> ```

**Proposition** (Verifier soundness) · `prop:verifier`

> Let $`1\le d\le n-2`$. If any rational $`p,w`$ satisfy all four conditions in [eq:checks], then $`G`$ is generically globally rigid in dimension $`d`$.

**Corollary** (All dimensions and bounded deletion budgets) · `cor:profile`

> In the time form [eq:time], one can compute a given graph's complete generic global-rigidity profile for $`d=1,\ldots,n-2`$, with a certificate in every YES dimension. For each fixed integer $`b\ge0`$, one can also decide whether generic global rigidity in a specified dimension survives every deletion of at most $`b`$ edges, or every deletion of at most $`b`$ vertices.

<sub>Also in `deterministic_global_rigidity.tex`, not listed: 1 definition, 3 lemmas.</sub>

## diophantine_geometry

**Diophantine undecidability on smooth, everywhere locally soluble hypersurfaces — Point-preserving degree-eight and degree-five normal forms** — [`paper.tex`](diophantine_geometry/paper.tex)

Packet notes: [`README.md`](diophantine_geometry/README.md).

**Theorem** (Degree-eight locally soluble smooth normal form) · `thm:rational`

> There is a total computable map taking an integral polynomial $`f`$ to an integral polynomial $`F`$ of total degree eight. Let $`V=V(F)\subset\mathbb A^{N+5}_{\mathbb Q}`$ be the hypersurface and $`\mathcal V`$ its displayed integral model. The map has the following properties:
>
> **(i)** $`V`$ is smooth and geometrically integral, of dimension $`N+4`$.
>
> **(ii)** $`V(\mathbb R)`$ is smoothly diffeomorphic to $`\mathbb R^{N+4}`$.
>
> **(iii)** For every prime $`p`$, $`\mathcal V(\mathbb Z_p)`$ contains a point nonsingular modulo $`p`$. More strongly, the projection to the $`N`$ base coordinates is surjective on $`\mathbb Z_p`$\-points and on $`\mathbb Q_p`$\-points. In particular $`V`$ has adelic points.
>
> **(iv)** Projection to the original $`n`$ coordinates gives a bijection
>
> ```math
> V(\mathbb Q)\ \longrightarrow\ \lbrace \mathbf x\in\mathbb Q^n:f(\mathbf x)=0\rbrace .
> ```
>
> The map and its inverse on these point sets are computable by rational arithmetic. The bijection also restricts to integral and nonnegative integral points.
>
> No undecidability or conjectural arithmetic theorem is needed for the construction.

**Corollary** (Undecidability with local solubility and trivial real topology) · `cor:h10`

> Assume the rational Hilbert's tenth problem result and its Turing-degree assertion from family 004 [h10]. Then rational-point existence on the promised class in Theorem [thm:rational] is undecidable and has Turing degree $`0'`$ (in the sense that an oracle on promised inputs suffices to decide the halting problem, and the halting oracle suffices to answer rational-point queries). In particular, there is no decision algorithm for distinguishing successes of the Hasse principle from counterexamples among these everywhere locally soluble affine hypersurfaces.

**Corollary** (Smooth complete intersections of quadrics) · `cor:ci`

> The rational undecidability conclusion also holds for smooth geometrically integral affine complete intersections given by equations of degree at most two, with Euclidean real locus and integral points at every finite prime.

**Corollary** (No recursive least-point height bound) · `cor:height`

> Under the input of Corollary [cor:h10], no total computable function of the length of the defining integral equation bounds the height of a smallest rational point for every soluble instance in the class. Here the height of an affine tuple is the maximum of the absolute numerators and positive denominators of its reduced rational coordinates.

**Corollary** (A known rational point does not suffice) · `cor:secondQ`

> Under the same input, it is undecidable whether a hypersurface in the promised class has a second rational point when one rational point is explicitly supplied with the equation.

**Theorem** (Smooth rational quintic with exactly the input lattice points) · `thm:integral`

> The equation
>
> ```math
> G(\mathbf z,u,Y)=Y\bigl(1+P(\mathbf z)+u^2\bigr)-1=0
> ```
>
> defines an affine scheme $`\mathcal W`$ over $`\mathbb Z`$ of degree five in its displayed embedding. It is smooth over $`\mathbb Z`$ with nonempty geometrically integral rational fibers, and its real locus is diffeomorphic to $`\mathbb R^{N+1}`$. It has points over every $`\mathbb Z_p`$, projecting surjectively onto $`\mathbb Z_p^N`$. Projection induces a bijection from $`\mathcal W(\mathbb Z)`$ to the integer zero set of $`f`$, and from $`\mathcal W(\mathbb N)`$ to the nonnegative integer zero set of $`f`$ (where the latter notation means all coordinates nonnegative).

**Corollary** (An unconditional fixed-dimensional undecidability theorem) · `cor:fixedZ`

> Even in some fixed dimension, there is no algorithm deciding whether a smooth rational degree-five affine hypersurface of the form [eq:G] has an integer point, despite having points over every $`\mathbb Z_p`$ and Euclidean real locus, and despite the whole integral model being smooth over $`\mathbb Z`$. The same holds for nonnegative integer points.

**Theorem** (Cardinality universality) · `thm:card`

> Assume the single-fold theorem of family 242. There is a fixed-dimensional, computably indexed family $`\mathcal W_e`$ of hypersurfaces of the form [eq:G] such that
>
> ```math
> \#\mathcal W_e(\mathbb N)=\#W_e,
> ```
>
> where $`W_e\subseteq\mathbb N`$ is the $`e`$\-th computably enumerable set. The equality includes zero, finite positive values and countable infinity. All models satisfy the geometric and local properties in Theorem [thm:integral].

**Corollary** (Finite natural-point sets, exact counting, and known points) · `cor:finiteN`

> Under the same input, in fixed dimension in the class of Theorem [thm:integral]:
>
> **(a)** Existence of a nonnegative integral point is undecidable under the promise of at most one such point.
>
> **(b)** The number of nonnegative integral points cannot be computed even under a promise that it is one or two.
>
> **(c)** Given one explicitly known point and a promise that the nonnegative integral point set is finite, deciding whether there is a second point is undecidable.

**Corollary** (Finite integer-point promise) · `cor:finiteZ`

> Under the same input, deciding existence of an integer point in the class of Theorem [thm:integral] remains undecidable when the integer-point set is promised finite, in fixed dimension. Even with a known integer point and a promise of finitely many integer points, deciding whether another exists is undecidable.

**Corollary** (The finiteness decision problem) · `cor:fin`

> Under the single-fold input, the natural-point and integer-point finiteness decision problems in these fixed-dimensional classes are $`\Sigma^0_2`$\-complete, with hardness witnessed by computable reductions whose outputs always satisfy the geometric and local promises.

<sub>Also in `paper.tex`, not listed: 5 lemmas, 2 remarks.</sub>

## diophantine_universality_smooth_quartics

**Diophantine Universality on Smooth Quartics Finite integral-point undecidability beyond local and Brauer–Manin obstructions** — [`paper.tex`](diophantine_universality_smooth_quartics/paper.tex)

Packet notes: [`README.md`](diophantine_universality_smooth_quartics/README.md).

**Theorem** (Geometric compiler) · `thm:compiler`

> Given $`P(A,\mathbf w)\in\mathbb Z[A,w_1,\ldots,w_m]`$, there is an effective construction of two fixed polynomials $`F_+(A,\mathbf z)`$ and $`F_{\mathbb Z}(A,\mathbf z')`$, each of joint total degree at most four, and effective bounds $`M_+,M_{\mathbb Z}\in\mathbb N`$ such that for every integer $`a\ge M_+`$ or $`a\ge M_{\mathbb Z}`$, respectively:
>
> **1\.** The associated affine hypersurface over $`\mathbb Q`$ is smooth, geometrically integral, rational over $`\mathbb Q(i)`$, geometrically factorial, and geometrically simply connected (for the étale fundamental group). Its geometric units are constants.
>
> **2\.** An explicit $`\mathbb Q`$\-point, independent of $`a`$, and a $`\mathbb Z_p`$\-point for every prime $`p`$ exist. The Brauer group is exactly $`\mathop{\mathrm{Br}}(\mathbb Q)`$ under pullback. The integral adelic set is nonempty and all its elements are Brauer–Manin orthogonal; they also survive the usual finite-étale Brauer–Manin obstruction on the generic fiber.
>
> **3\.** There is a computable bijection
>
> ```math
> \mathcal X_{+,a}(\mathbb N)\simeq\lbrace \mathbf w\in\mathbb N^m:P(a,\mathbf w)=0\rbrace .
> ```
>
> There is a computable surjection
>
> ```math
> \mathcal X_{\mathbb Z,a}(\mathbb Z)\twoheadrightarrow\lbrace \mathbf w\in\mathbb N^m:P(a,\mathbf w)=0\rbrace
> ```
>
> with every fiber finite and nonempty. Its fiber cardinality over $`\mathbf w`$ is $`\prod_{j=1}^m r_4(w_j)`$, where $`r_4(n)`$ is the number of ordered signed four-square representations of $`n`$ (in particular $`r_4(0)=1`$).
>
> For individual specializations, instead of a fixed family valid past a threshold one can compute a suitable smoothing coefficient for every $`a\in\mathbb N`$, without exceptions.

**Theorem** (Promise undecidability) · `thm:undec`

> There is a fixed ambient dimension $`d`$ in which no algorithm decides whether an integer polynomial of degree at most four has a zero in $`\mathbb Z^d`$, even on inputs promised to have the properties (1)–(2) of Theorem [thm:compiler] and finitely many integer zeros. In a possibly different fixed dimension, the corresponding problem over $`\mathbb N`$ is undecidable under the promise of at most one nonnegative integral zero and the same geometric and local conditions.

*Proof uses an imported input. Proved from compiler plus imported single-fold Diophantine theorem (OpenAI family 242); "This proves Theorem undec".*

**Theorem** (Universality) · `thm:universality`

> For every computably enumerable relation $`E\subseteq\mathbb N^2`$, there are fixed quartics and computable families of specializations satisfying Theorem [thm:compiler](1)–(2), such that nonnegative integral points of the first family are in computable bijection with $`E_a=\lbrace n:(a,n)\in E\rbrace`$, while integer points of the second map onto $`E_a`$ with finite nonempty fibers. In particular:
>
> **1\.** Existence, exact nonnegative counting, and computation of a height bound for a point are not computable even on the respective finite/unique-point promise classes.
>
> **2\.** For a universal c.e. relation, the index problem of finiteness of the integral-point set is $`\Sigma^0_2`$\-complete, and infinitude is $`\Pi^0_2`$\-complete, in both versions. These assertions concern a computable family, not the complexity of recognizing the geometric promises themselves.

*Proof uses an imported input. Proved from compiler plus imported single-fold theorem (OpenAI family 242) in realizing-sections subsection.*

**Proposition** (Domain, factoriality, units and rationality) · `prop:factorial`

> The hypersurface [eq:suspension] is geometrically integral and rational over $`\mathbb Q(i)`$. Its coordinate ring over $`\overline{\mathbb Q}`$ is factorial, its units are constants, and its geometric Picard group is zero.

**Proposition** (Simply connectedness) · `prop:pi1`

> The complex manifold of [eq:suspension] is simply connected. In particular its geometric étale fundamental group is trivial.

**Proposition** (Constant Brauer group and finite descent) · `prop:brauer`

> For the smooth $`\mathbb Q`$\-variety $`X`$ in Theorem [thm:compiler], the pullback $`\mathop{\mathrm{Br}}(\mathbb Q)\to\mathop{\mathrm{Br}}(X)`$ is an isomorphism. Every integral adele survives the Brauer–Manin and usual finite-étale Brauer–Manin tests on $`X`$.

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

## distinguishing_primes_and_binary_automata

**When two number fields disagree at the fewest primes** — [`arithmetic/distinguishing_primes.tex`](distinguishing_primes_and_binary_automata/arithmetic/distinguishing_primes.tex)

**Exponential two-way state complexity on a binary cycle with one branching transition** — [`binary/binary_liveness.tex`](distinguishing_primes_and_binary_automata/binary/binary_liveness.tex)

Packet notes: [`README.md`](distinguishing_primes_and_binary_automata/README.md).

### `arithmetic/distinguishing_primes.tex`

**Theorem** · `thm:main`

> Let $`n\ge2`$. There are degree-$`n`$ number fields $`K,L`$ with different Dedekind zeta functions and $`\delta_1(K,L)=2/n^2`$ if and only if $`n`$ is a prime power. The same characterization holds with $`\delta_{\rm type}`$ in place of $`\delta_1`$.
>
> For $`n=p^k`$, with $`p`$ prime, put $`M=\widetilde K\widetilde L`$, the compositum of the Galois closures. The minimum possible $`[M:\mathbb Q]`$ for either equality is
>
> ```math
> n^2(p-1).
> ```
>
> There are pairs attaining both density equalities and this minimum at once. They may be chosen with $`M`$ totally real and every prime in any prescribed finite list split completely in $`M`$.

**Theorem** · `thm:gap`

> Let $`X_1,X_2`$ be transitive $`G`$\-sets of the same degree $`n\ge2`$, with distinct fixed-point characters $`\pi_1,\pi_2`$. Write $`\delta`$ for the fraction on which these characters differ. Then either
>
> ```math
> \delta=\frac{2}{n^2}
>  \qquad\text{or}\qquad
>  \delta\ge \frac{2}{n^2}+\frac{1}{4n^3}.
> ```
>
> In particular the second alternative applies in every degree divisible by two distinct primes. The same dichotomy holds for the fraction of elements with different cycle types.

**Theorem** · `thm:effective`

> Assume the Dedekind zeta functions of the field factors of
>
> ```math
> K\otimes_{\mathbb Q} K,\qquad K\otimes_{\mathbb Q} L,\qquad
>  L\otimes_{\mathbb Q} L
> ```
>
> satisfy the Riemann hypothesis. If $`K,L`$ are arithmetically inequivalent, some rational prime $`p\nmid D_KD_L`$ satisfies
>
> ```math
> a_K(p)\ne a_L(p),\qquad p \lt  (128B)^2.
> ```
>
> The repository theorem supplies the stated zero hypothesis whenever each of $`K`$ and $`L`$ is totally real or CM. Their Galois closures may be different. In particular, the degree-one prime counts of the good primes below [eff:prime-cutoff] determine whether the two Dedekind zeta functions coincide.

*Proof uses an imported input. Proved in effective-part.tex assuming RH for Dedekind zeta of factors of tensor products; for totally real/CM taken from AxiomMath ERH repository.*

### `binary/binary_liveness.tex`

**Theorem** · `thm:main`

> If an $`s`$\-state two-way deterministic automaton recognizes $`L_h`$ and a $`t`$\-state two-way nondeterministic automaton recognizes $`\lbrace 0,1\rbrace ^*\setminus L_h`$, then
>
> ```math
> 4(2s+3)^2\ \ge\ 2^{\lfloor(h-2)/31\rfloor},
>  \qquad
>  4(t+1)\ \ge\ 2^{\lfloor(h-2)/127\rfloor}.
> ```
>
> Both optimal two-way costs are $`2^{\Theta(N)}`$. The exact numbers of states needed by an ordinary one-way NFA and a complete one-way DFA for $`L_h`$ are $`N`$ and $`2^{N/2+1}-3`$, respectively.

*Proof uses an imported input. Proved by compiling relations into the automaton, but two-way lower bounds imported from source theorems (repository family 129).*

<sub>Also in `binary/binary_liveness.tex`, not listed: 4 lemmas.</sub>

## divisor_phase_transition

**A singular-to-absolutely-continuous transition for logarithmic divisors of consecutive integers** — [`divisor_phase_transition.tex`](divisor_phase_transition/divisor_phase_transition.tex)

Packet notes: [`README.md`](divisor_phase_transition/README.md).

**Theorem** (Arithmetic and geometric transition) · `thm:main`

> Assume the mixed-decorrelation input stated in Section [sec:input]. Let $`N_X`$ be uniformly distributed on $`\lbrace 2,\ldots,\lfloor X\rfloor\rbrace`$. As $`X\to\infty`$, jointly,
>
> ```math
> \begin{aligned}
> (W(N_X),W(N_X+1))&\Rightarrow(P,Q) &&\text{in }\ell^1\times\ell^1,\\
>  (D(N_X),D(N_X+1),D(N_X(N_X+1)))&\Rightarrow(A,B,K),\\
>  (\nu_{N_X},\nu_{N_X+1},\nu_{N_X(N_X+1)})&\Rightarrow(\mu_P,\mu_Q,M).
> \end{aligned}
> ```
>
> Almost surely $`\dim_H A=\dim_H B=\log 2`$, $`\mu_P`$ and $`\mu_Q`$ are singular, and $`M`$ is absolutely continuous with a square-integrable density. Moreover $`\mathop{\mathrm{supp}} M=K`$, $`\mathop{\mathrm{Leb}}(K)\gt 0`$, and $`\dim_H K=1`$ almost surely.

*Proof uses an imported input. Assumes imported mixed-decorrelation proposition (eq:input) from the joint Dickman source; rest proved.*

**Theorem** (Power-window divisor dichotomy) · `thm:window`

> For $`0\lt t\lt 1`$ define
>
> ```math
> H_X^{(1)}(t,\epsilon)=\mathbb P\bigl(\mathop{\mathrm{dist}}(t,D(N_X))\lt \epsilon\bigr),\quad
>  H_X^{(2)}(t,\epsilon)=\mathbb P\bigl(\mathop{\mathrm{dist}}(t,D(N_X(N_X+1)))\lt \epsilon\bigr).
> ```
>
> For $`i=1,2`$ the limit as $`X\to\infty`$ exists for all sufficiently small fixed $`\epsilon\gt 0`$ (depending on $`t`$). Under the input of Theorem [thm:main],
>
> ```math
> \lim_{\epsilon\downarrow0}\lim_{X\to\infty} H_X^{(1)}(t,\epsilon)=0,
>  \qquad
>  \lim_{\epsilon\downarrow0}\lim_{X\to\infty} H_X^{(2)}(t,\epsilon)=p(t),
> ```
>
> where $`p(t)=\mathbb P(t\in K)`$. There is an absolute constant $`c\gt 0`$ such that
>
> ```math
> p(t)\ge c\min(t,1-t)^2,\quad p(1/2)=1,\quad
>  0\lt p(t)\lt 1\quad(t\ne1/2).
> ```
>
> The function $`p`$ is symmetric under $`t\mapsto1-t`$.

**Proposition** (Almost-sure convolution regularity) · `prop:ac`

> For independent $`\mathop{\mathrm{PD}}(1)`$ partitions $`P,Q`$, the convolution $`\mu_P*\mu_Q`$ has an $`L^2`$ density almost surely.

**Corollary** (Macroscopic coverage) · `cor:coverage`

> Under [eq:input],
>
> ```math
> \begin{aligned}
> \lim_{\epsilon\downarrow0}\lim_{X\to\infty}
>       \mathbb E\mathcal V_\epsilon(D(N_X))&=0,\\
>  \lim_{\epsilon\downarrow0}\lim_{X\to\infty}
>       \mathbb E\mathcal V_\epsilon(D(N_X(N_X+1)))&=\mathbb E\mathop{\mathrm{Leb}}(K)\gt 0.
> \end{aligned}
> ```
>
> Moreover, given $`\eta\gt 0`$, there exists $`b=b(\eta)\gt 0`$ such that for every fixed $`\epsilon\gt 0`$,
>
> ```math
> \liminf_{X\to\infty}\mathbb P\bigl(
>  \mathcal V_\epsilon(D(N_X(N_X+1)))\gt b\bigr)\gt 1-\eta.
> ```
>
> The same $`b`$ works for all fixed radii, in this order of limits.

<sub>Also in `divisor_phase_transition.tex`, not listed: 7 lemmas.</sub>

## divisor_ratio_phase_transition

**A sharp density-integrability transition for divisor ratios of prime predecessors** — [`paper.tex`](divisor_ratio_phase_transition/paper.tex)

Packet notes: [`README.md`](divisor_ratio_phase_transition/README.md).

**Theorem** (Main arithmetic result) · `thm:main`

> Assume the prime-predecessor $`\mathrm{PD}(1)`$ theorem of [openai]. Then, as $`X\to\infty`$,
>
> ```math
> (\nu_{p-1},\rho_{p-1})\ \Longrightarrow\ (\nu,\rho),
>   \qquad \rho=\nu*\check\nu,
> ```
>
> where $`\nu`$ is the conditional law of $`\sum_{j\ge1} B_j\xi_j`$ given the stick-breaking weights $`B`$, and the digits $`\xi_j`$ are independent fair bits. The decreasing rearrangement of $`B`$ has law $`\mathrm{PD}(1)`$. Almost surely:
>
> **1\.** $`\nu`$ is singular; its support has Hausdorff dimension $`\log 2`$.
>
> **2\.** $`\rho`$ has a density $`f`$, with
>
> ```math
> f\in L^q(\mathbb R)\quad\Longleftrightarrow\quad 1\le q\lt q_*,
>   \qquad (1\le q\le\infty),
> ```
>
> where $`q_*\in(1,2)`$ is the unique nontrivial root of
>
> ```math
> 2^{-q}+2^{1-2q}=\exp(1-q).
> ```
>
> In particular $`f\notin L^{q_*}`$ and $`f\notin L^2`$.
>
> **3\.** For $`1\lt q\le2`$, the generalized dimension, in the ball-moment convention,
>
> ```math
> D_q(\rho):=\lim_{r\downarrow0}
>  \frac{\log\int\rho([t-r,t+r])^{q-1}\,d\rho(t)}{(q-1)\log r}
>  =\min\left(1,\frac{-\log(2^{-q}+2^{1-2q})}{q-1}\right).
> ```
>
> Consequently $`D_2(\rho)=\log(8/3)=0.980829253\ldots`$ despite absolute continuity.

*Proof uses an imported input. Assume the prime-predecessor PD(1) theorem of [openai]; deduction proved in paper.*

**Theorem** (Sharp random-measure regularity) · `thm:random`

> For each fixed $`(A,w)`$, with probability one in $`U`$, simultaneously for every $`1\lt q\le2`$,
>
> ```math
> \begin{aligned}
> \mu_U\text{ has an }L^q\text{ density}&\quad\Longleftrightarrow\quad H_q\gt 1,\\
>  D_q(\mu_U)&=\min(1,H_q).
> \end{aligned}
> ```
>
> For every finite $`q\gt 1`$ (including $`q\gt 2`$), $`H_q\le1`$ implies nonexistence of an $`L^q`$ density, almost surely. No sufficiency statement for $`q\gt 2`$ is made.

**Corollary** (All fixed divisor monomials) · `cor:linear`

> For fixed real coefficients $`c_1,\ldots,c_k`$, not all zero, let $`d_1,\ldots,d_k`$ be independently uniform divisors of the same $`p-1`$. The conditional law, given $`p`$, of
>
> ```math
> \frac{\sum_{i=1}^k c_i\log d_i}{\log(p-1)}
> ```
>
> converges in distribution as a random measure to the stick-breaking law with digit probabilities
>
> ```math
> w_a=2^{-k}\#\lbrace b\in\lbrace 0,1\rbrace ^k:\ \sum_i c_i b_i=a\rbrace .
> ```
>
> For this finite distribution the full conclusions of Theorem [thm:random] apply. In particular it has an $`L^2`$ density almost surely if and only if $`\sum_a w_a^2\lt e^{-1}`$.

**Corollary** (Iterated prime-window transition) · `cor:smooth`

> For fixed $`r\gt 0`$ and finite $`q\gt 1`$, $`N_q(p,r)\Longrightarrow N_q(U,r)`$ as $`X\to\infty`$. For $`1\lt q\lt q_*`$,
>
> ```math
> \lim_{M\to\infty}\limsup_{r\downarrow0}\limsup_{X\to\infty}
>  \mathbb P_p(N_q(p,r)\gt M)=0.
> ```
>
> For $`q\ge q_*`$ finite and every fixed $`M\gt 0`$,
>
> ```math
> \lim_{r\downarrow0}\liminf_{X\to\infty}\mathbb P_p(N_q(p,r)\gt M)=1.
> ```

<sub>Also in `paper.tex`, not listed: 3 lemmas, 1 remark.</sub>

## divisor_relation_laws

**A relation spectrum and a random fractal limit for divisors of prime predecessors — Consequences of the Poisson–Dirichlet law for $`p-1`$** — [`paper.tex`](divisor_relation_laws/paper.tex)

Packet notes: [`README.md`](divisor_relation_laws/README.md).

**Theorem** (Joint random measure and support limit) · `thm:limit`

> Under (P), as $`X\to\infty`$ over real cutoffs and $`p`$ is uniform among the odd primes up to $`X`$,
>
> ```math
> (\mu_{p-1},K_{p-1})\ \Rightarrow\ (\mu_B,K_B)
> ```
>
> in the product of the weak topology on probability measures on $`[0,1]`$ and the Hausdorff topology on nonempty compact subsets of $`[0,1]`$. The limiting measure has support exactly $`K_B`$.

**Theorem** (Averaged linear-relation spectrum) · `thm:annealed`

> Fix $`r\ge1`$ and a nonzero real $`m\times r`$ matrix $`A`$. Conditional on $`p`$, choose $`d_1,\dots,d_r`$ independently and uniformly among divisors of $`p-1`$. Write $`x_j=\log d_j/\log(p-1)`$. Set
>
> ```math
> a=a_A=2^{-r}\#\lbrace b\in\lbrace 0,1\rbrace ^r:Ab=0\rbrace ,\qquad q=1-a.
> ```
>
> In particular $`0\lt a\lt 1`$. Then for each $`\epsilon\gt 0`$ the limit
>
> ```math
> F_A(\epsilon)=\lim_{X\to\infty}\frac1{\pi(X)-1}
>  \sum_{3\le p\le X}\mathbb P\bigl(\left\lVert A\mathbf x\right\rVert_\infty\le\epsilon\mid p\bigr)
> ```
>
> exists under (P). The sums over $`p`$ in this note run only over primes. For some finite strictly positive explicit constant $`C_A`$,
>
> ```math
> F_A(\epsilon)=C_A\epsilon^{q}+O_A(\epsilon)\qquad(\epsilon\downarrow0).
> ```
>
> An integral formula for $`C_A`$ is given in Section [sec:annealed].

**Theorem** (Typical relation spectrum) · `thm:quenched`

> For $`A,a,q`$ as above and almost every $`B`$, let $`F_{A,B}(\epsilon)`$ denote the conditional probability of the same relation for $`r`$ independent samples from $`\mu_B`$. Set $`h=-\log a`$. Then
>
> ```math
> \min(1,h)\le\liminf_{\epsilon\downarrow0}\frac{\log F_{A,B}(\epsilon)}{\log\epsilon}
>  \le\limsup_{\epsilon\downarrow0}\frac{\log F_{A,B}(\epsilon)}{\log\epsilon}\le h.
> ```
>
> In particular, for $`a\ge e^{-1}`$ the typical exponent exists and equals $`h`$. For $`0\lt s\lt \min(1,h)`$ the conditional negative moment of order $`s`$ of the relation norm is finite a.s.; for $`s\ge h`$ it is infinite a.s. The averaged negative moment is finite precisely for $`0\lt s\lt q`$.

**Theorem** (Fractal limit and hitting bound) · `thm:fractal`

> Almost surely $`\mu_B`$ is exact-dimensional of dimension $`\log 2`$, and
>
> ```math
> \dim_H K_B=\underline{\dim}_{\mathrm B}K_B=\overline{\dim}_{\mathrm B}K_B=\log2.
> ```
>
> Define $`\kappa=1+c\log c-c`$ for $`c=1/\log2`$, so $`\kappa=0.086071332\ldots\gt 0`$. For each $`0\lt \eta\lt 1/2`$ there is $`C_\eta\lt \infty`$ such that for $`0\lt \epsilon\lt \eta/2`$,
>
> ```math
> \sup_{\eta\le t\le1-\eta}\mathbb P(\mathop{\mathrm{dist}}(t,K_B)\le\epsilon)\le C_\eta\epsilon^\kappa.
> ```
>
> In particular, under (P), for every fixed $`0\lt t\lt 1`$ and every positive function $`\epsilon_X\to0`$, the proportion of primes $`3\le p\le X`$ with a divisor in
>
> ```math
> [(p-1)^{t-\epsilon_X},(p-1)^{t+\epsilon_X}]
> ```
>
> tends to zero. The same holds uniformly in $`t`$ on compact subintervals of $`(0,1)`$ if $`t`$ is chosen before $`p`$.

**Corollary** (Arcsine and joint gcd–lcm laws) · `cor:gcd`

> Under (P), the logarithm of a uniform divisor of $`p-1`$, divided by $`\log(p-1)`$, converges to $`\mathop{\mathrm{Beta}}(1/2,1/2)`$. For $`r\ge2`$, let $`g=\gcd(d_1,\ldots,d_r)`$ and $`l=\mathop{\mathrm{lcm}}(d_1,\ldots,d_r)`$. Then the vector
>
> ```math
> \frac{1}{\log(p-1)}\bigl(\log g,\log(l/g),\log((p-1)/l)\bigr)
>  \ \Rightarrow\ \mathop{\mathrm{Dir}}(2^{-r},1-2^{1-r},2^{-r}).
> ```

**Corollary** (Two-divisor collision constant) · `cor:pair`

> For independent uniform divisors $`d_1,d_2`$ of the same prime predecessor, under (P),
>
> ```math
> \lim_{X\to\infty}\mathbb E_p\mathbb P\left(\left|\log(d_1/d_2)\right|\le\epsilon\log(p-1)\mid p\right)
>  \sim \frac{2\sqrt2}{\pi}\sqrt\epsilon\quad(\epsilon\downarrow0).
> ```
>
> The typical limiting probability instead has logarithmic exponent $`\log2`$; its negative moments have critical order $`\log2`$, with divergence at the endpoint.

**Corollary** (Products of $`k`$ divisors) · `cor:product`

> Let $`A=(1,\dots,1,-1,\dots,-1)`$ with $`k`$ copies of each sign, so $`r=2k`$. The averaged near-equality probability for the products of two independent $`k`$\-tuples of uniform divisors, on logarithmic scale, has exponent
>
> ```math
> q_k=1-\frac{\binom{2k}{k}}{4^k}.
> ```
>
> In particular for $`k=2`$ the averaged exponent is $`5/8`$ while the typical exponent is $`\log(8/3)`$, with divergence of the negative moment at that order. These statements refer to sampling with replacement and ordered tuples.

**Corollary** (Simultaneous proximity of $`r`$ divisors)

> For $`r\ge2`$, the averaged probability that the largest and smallest of $`r`$ independent logarithmically normalized divisors differ by at most $`\epsilon`$ is $`C_r\epsilon^{1-2^{1-r}}+O_r(\epsilon)`$, for some $`0\lt C_r\lt \infty`$.

<sub>Also in `paper.tex`, not listed: 6 lemmas.</sub>

## effective_fields_undecidable_lattices

**Effective Fields with Undecidable Intermediate-Field Lattice Realization — A fixed totally real base, effective Northcott property, and halting-complete witness bounds** — [`paper.tex`](effective_fields_undecidable_lattices/paper.tex)

Packet notes: [`README.md`](effective_fields_undecidable_lattices/README.md).

**Theorem** (Fixed-field universality and undecidability) · `main`

> There exist fixed algebraic extensions $`\mathbb Q\subset K\subset\Omega\subset\overline{\mathbb Q}`$ with the following properties, independent of inputs (I) and (II).
>
> **1\.** Both fields are totally real, recursive as subsets of the effective algebraic closure, and admit uniform algorithms factoring arbitrary nonzero polynomials over them. Their completions at every place above a rational prime have finite degree over the corresponding $`\mathbb Q_p`$, with computable bounds depending only on $`p`$. Both fields have the effective Northcott property: given a rational $`H\ge1`$, one can list all their elements of absolute multiplicative Weil height at most $`H`$.
>
> **2\.** $`\Omega/\mathbb Q`$ is Galois and $`\Omega/K`$ is Galois. There is a computable sequence of finite groups $`(G_i)`$ containing every finite group up to isomorphism infinitely often, with
>
> ```math
> \mathop{\mathrm{Gal}}(\Omega/K)\cong\prod_{i\ge1}G_i
> ```
>
> as profinite groups. For every finite group $`G`$ and every finite set $`S`$ of rational primes there is a finite Galois extension $`T/K`$ inside $`\Omega`$ with group $`G`$ which splits completely at every place of $`K`$ over $`S`$.
>
> **3\.** Given an irreducible polynomial over $`K`$ defining a finite extension $`E/K`$, the full intermediate-field lattice can be computed, with degree labels and explicit intermediate-field generators in the algebraic closure.
>
> **4\.** For every finite lattice $`L`$, every finite set $`S`$ of rational primes, and every $`d\ge1`$, the following are equivalent:
>
> **1\.** $`L\cong\mathop{\mathrm{Int}}(E/K)`$ for a finite extension $`E/K`$ of degree $`d`$ inside $`\Omega`$, completely split at every place over $`S`$;
>
> **2\.** $`L\cong\mathop{\mathrm{Int}}(E'/K)`$ for some finite extension $`E'/K`$ of degree $`d`$;
>
> **3\.** $`L^\mathrm{op}\cong[H,G]`$ for finite groups $`H\le G`$ with $`[G:H]=d`$.
>
> Assuming (I), the realization problem in item 4 with no bound on $`d`$ is undecidable, even with $`S`$ fixed and with the requirement $`E\subset\Omega`$. It is recursively enumerable, and under (T) its Turing degree is $`\mathbf 0'`$. In contrast, the problem with $`d`$ prescribed or bounded is decidable.

*Proof uses an imported input. Items 1-4 proved unconditionally; the undecidability clause assumes imported (I) OpenAI subgroup-interval result, degree 0' needs (T).*

**Theorem** (Exact Turing degree of the witness envelope) · `halting`

> Assume the imported quantitative template input (T). The numerical function $`b`$, and the decision set of realizable lattices, are each Turing equivalent to the halting set $`\mathbf 0'`$. In particular there is no total computable upper bound for $`b(n)`$, and the same conclusion applies with any prescribed finite splitting condition.

**Corollary** (No computable height cutoff) · `height`

> Fix any finite $`S`$ of rational primes. Every realizable lattice has a witness $`E=K(\alpha)\subset\Omega`$ split over $`S`$. Under (T), any oracle giving a rational upper bound $`H_S(n)\ge1`$ on the multiplicative height of some such generator for every realizable lattice of size at most $`n`$ computes $`\mathbf 0'`$. In particular no computable upper bound exists. For $`S=\varnothing`$, the least positive integer-valued upper-bound function $`H_\varnothing(n)`$ itself has Turing degree $`\mathbf 0'`$.

**Corollary** (Discriminant bounds are halting-hard) · `disc`

> For every $`S`$, a finite lattice $`L`$ occurs as $`\mathop{\mathrm{Int}}(E_0/k_0)`$ for $`(E_0/k_0)\in\mathcal W_S`$ if and only if $`L^\mathrm{op}`$ is a finite subgroup interval. Moreover for any $`d`$ the equivalence holds at exact relative degree $`d`$. There is no computable bound on the least possible absolute discriminant $`|D_{E_0}|`$ of a witness in terms only of $`|L|`$. Under (T), an oracle for any such upper bound computes the halting problem. Under input (II), these assertions continue to hold with the additional requirement that the finite fields and their normal closures satisfy the stated extended Riemann hypothesis.

<sub>Also in `paper.tex`, not listed: 1 lemma.</sub>

## elliptic_lifting

**Universal rational-point lifting through smooth octic hypersurfaces — Undecidability despite trivial real topology and surjective local projections** — [`paper.tex`](elliptic_lifting/paper.tex)

Packet notes: [`README.md`](elliptic_lifting/README.md).

**Theorem** (Universal locally surjective lifting) · `thm:lift`

> Let $`f_1,\ldots,f_m\in\mathbb Z[u_1,\ldots,u_n]`$ be any finite system, and write $`V(B)=\lbrace u\in B^n:f_i(u)=0\ \forall i\rbrace`$ for a commutative ring $`B`$. There is a terminating algorithm producing an integer polynomial $`H`$ of degree exactly $`8`$ in $`D+1`$ variables, a hypersurface $`X=\lbrace H=0\rbrace \subset\mathbb A^{D+1}_{\mathbb Q}`$, and a coordinate projection $`\pi:X\to\mathbb A^n_{\mathbb Q}`$ with the following properties.
>
> **1\.** $`X`$ is smooth and geometrically integral; it is finite flat of degree $`3`$ over $`\mathbb A^D`$ by a second coordinate projection.
>
> **2\.** The latter projection is a real-analytic diffeomorphism $`X(\mathbb R)\cong\mathbb R^D`$.
>
> **3\.** For every place $`v`$ of $`\mathbb Q`$, $`\pi:X(\mathbb Q_v)\to\mathbb Q_v^n`$ is surjective and admits local analytic sections near every point of the target. For each finite prime $`p`$, the integral model defined by $`H`$ also satisfies $`\pi:X(\mathbb Z_p)\twoheadrightarrow\mathbb Z_p^n`$; the lift can be chosen nonsingular modulo $`p`$.
>
> **4\.** For every subring $`B\subseteq\mathbb Q`$ containing $`1`$, $`\pi:X(B)\to V(B)`$ is a bijection, with polynomial inverse on $`V(B)`$ defined over $`\mathbb Z`$ (in the given affine coordinates).
>
> The dimension and coefficient sizes are allowed to depend on the input. When the input system is specified by a fixed arithmetic circuit with variable integer constants, $`D`$ can be held fixed.

**Corollary** (Rational-point undecidability) · `cor:rational`

> Under H, deciding whether $`X(\mathbb Q)`$ is nonempty is undecidable on the promised class in Theorem [thm:lift], even if the input includes the coordinate projection and the construction data. On the computably indexed output family the problem has Turing degree $`0'`$. The same holds for smooth geometrically integral affine complete intersections presented by quadratic equations and satisfying the corresponding real and local properties.

**Corollary** (Fixed-dimensional finite integral points) · `cor:int`

> Under S there exists one fixed ambient dimension in which integral-point existence for smooth geometrically integral octic affine hypersurfaces, with all the geometric and local properties of Theorem [thm:lift], is many-one complete for computably enumerable sets, even under the promise that $`X(\mathbb Z)`$ is finite. In a possibly different fixed dimension, nonnegative-integral-point existence is many-one complete even under the promise that $`X(\mathbb N)`$ has at most one point. Both versions hold for smooth complete intersections of quadrics as well.

**Proposition** (Exact smoothness criterion and search) · `prop:criterion`

> For $`c\in\mathbb Z_{\gt 0}`$, define the ideal in $`\mathbb Q[\mathbf b]`$, with $`\mathbf b=(w,t,z)`$,
>
> ```math
> I_c=\left\langle \partial_{b_j}F\ (1\le j\le D),\quad 27c^4F^4+4\right\rangle.
> ```
>
> Then $`X_c`$ is smooth over $`\mathbb Q`$ if and only if $`I_c=(1)`$. All but finitely many positive integers $`c`$ satisfy this. Testing $`c=1,2,\ldots`$ with a rational Gröbner basis and stopping when the basis is $`\lbrace 1\rbrace`$ is a terminating algorithm.

**Proposition** (Surjective local projections) · `prop:local`

> For all $`c\ne0`$, the projection forgetting $`x,z`$ from $`X_c`$ to $`\mathbb A^{N+1}`$ (coordinates $`w,t`$) is surjective on $`\mathbb Q_p`$\-points and on $`\mathbb Z_p`$\-points at every prime, as well as on real points. At each target point it admits a local analytic section. For integral $`p`$\-adic targets the lift can be chosen with $`\partial_x H_c=1`$.

**Proposition** (Quadratic complete intersections) · `prop:quadrics`

> There is an effective, integral graph embedding of every $`X_c`$ above into an affine space as a smooth geometrically integral complete intersection of quadrics of the same dimension, preserving all its rational and local point sets, the real analytic topology, and the morphisms just constructed.

**Corollary** (Further barriers) · `cor:barriers`

> Under H there is no computable bound on the height of a smallest rational point as a function of the bit length of the presented octic on this output family, whenever a rational point exists. Under S there is no such bound on the maximum coordinate size of a smallest integral point in the fixed-dimensional finite-point output family. In addition, deciding finiteness of $`X(\mathbb Q)`$ is undecidable on the rational output family, even when the input promises either an empty set or an infinite set of rational points.

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

## elliptic_ramsey_and_related_results

**Elliptic Ramsey configurations, Fourier extrema, and structured permanents** — [`research_report.tex`](elliptic_ramsey_and_related_results/research_report.tex)

**A fixed rank-one perturbation of symmetric circulants encodes the permanent** — [`circulant/circulant.tex`](elliptic_ramsey_and_related_results/circulant/circulant.tex)

**Elliptic curves inside the moduli of Euclidean Ramsey sets** — [`elliptic/elliptic_ramsey.tex`](elliptic_ramsey_and_related_results/elliptic/elliptic_ramsey.tex)

**Small primes with prescribed character values and Hamming errors** — [`primes/prime_signatures.tex`](elliptic_ramsey_and_related_results/primes/prime_signatures.tex)

Packet notes: [`README.txt`](elliptic_ramsey_and_related_results/README.txt).

### `circulant/circulant.tex`

**Theorem** · `t:main`

> For all $`N\ge3`$ there is an explicit $`u_N\in\lbrace 0,1\rbrace ^N`$ with the following property. Over any characteristic-zero field $`F`$, set
>
> ```math
> P_N(y)=\mathop{\mathrm{per}}(C_N(y)+u_Nu_N^{\mathsf T}),\qquad
> H_N(y)=\mathop{\mathrm{haf}}(C_N(y)+u_Nu_N^{\mathsf T})\quad (N\text{ even}).
> ```
>
> Assume the generic-permanent border lower bound in [vp]. For all sufficiently large admissible $`N`$, each of these polynomials has border circuit size at least $`\exp(a(\log N)^{4/3})`$ for an absolute $`a\gt 0`$. This also bounds the size of every exact circuit.

**Theorem** · `t:identity`

> Over the integers, and thus over any commutative ring, there are polynomial remainders $`G,L`$ satisfying the identities
>
> ```math
> \begin{aligned}
> \mathop{\mathrm{per}}(zC_X+u_Nu_N^{\mathsf T})&=z^{2n}K!\,\mathop{\mathrm{per}}(X)^2+z^{2n+1}G(z,X),\\
> \mathop{\mathrm{haf}}(zC_X+u_Nu_N^{\mathsf T})&=z^n(K-1)!!\,\mathop{\mathrm{per}}(X)+z^{n+1}L(z,X)\quad (N\text{ even}).
> \end{aligned}
> ```
>
> Here $`(K-1)!!=1\cdot3\cdots(K-1)`$.

**Corollary** · `c:numeric`

> Given an $`n\times n`$ binary matrix, its permanent can be computed with polynomial-time preprocessing and postprocessing and one exact evaluation of either $`P_N`$ or $`H_N`$ on nonnegative integers. The circulant weights used in that evaluation take only two values, and the binary rank-one update is fixed.

**Theorem** · `t:p`

> Over a field of characteristic $`p\gt 2`$, for every square $`A`$ and update $`E`$ of rank $`r`$,
>
> ```math
> \deg_t\mathop{\mathrm{per}}(A+tE)\le r(p-1).
> ```
>
> For symmetric $`A,E`$ of even order,
>
> ```math
> \deg_t\mathop{\mathrm{haf}}(A+tE)\le r(p-1)/2 .
> ```
>
> For the $`K`$\-vertex complement of our construction, both bounds permit isolation with the least possible rank $`\lceil K/(p-1)\rceil`$. Here isolation means obtaining a nonzero coefficient with $`K`$ update factors in the permanent, or $`K/2`$ in the hafnian.

<sub>Also in `circulant/circulant.tex`, not listed: 2 lemmas.</sub>

### `elliptic/elliptic_ramsey.tex`

**Theorem** · `th:main`

> The following assertions hold.
>
> **1\.** For every real $`P`$, the finite set $`A(P)`$ is Euclidean Ramsey. For transcendental $`P`$ all $`n`$ points are distinct and finite in the stereographic chart, and every four distinct labels have transcendental cross-ratio.
>
> **2\.** For $`n\ge5`$, the map from $`E`$ to ordered configurations modulo projectivity factors through multiplication by two, then gives a birational parametrization by $`E`$ of its image. The smooth projective model of that image is $`E`$. Over $`\mathbb C`$, two configurations with distinct entries at parameters $`P,P'`$ are projectively equivalent in their given order exactly when $`2P=2P'`$.
>
> **3\.** Fix one transcendental $`P`$. A nonconstant rational function $`f:\mathbb P^1\to\mathbb P^1`$ of degree $`d`$ over $`\mathbb C`$ takes algebraic projective inputs to at most $`4d`$ of the distinct $`t_i(P)`$. If $`n\ge9`$, any degree-two presentation of all labels by a map from an elliptic curve defined over $`\overline{\mathbb Q}`$, on algebraic input points, determines the geometric isomorphism class of $`E`$.

*Proof uses an imported input. Part 1 (Ramsey) uses imported tensor theorem (OpenAI family 172) in lem:cert; parts 2-3 proved unconditionally.*

**Corollary** (Poncelet trajectories for fixed algebraic conics) · `cor:poncelet`

> Let $`C`$ be a circle defined over $`k_{\mathrm r}`$ and let $`D`$ be a nonsingular conic defined over $`k_{\mathrm r}`$. Suppose their complex projective closures meet transversely in four points. Every finite set of vertices of a real Poncelet trajectory inscribed in $`C`$ and tangent to $`D`$ is Euclidean Ramsey. This includes every closed Poncelet polygon for the fixed pair $`(C,D)`$.

**Theorem** (Interpolation and elliptic recognition) · `th:degree`

> Let $`P`$ be transcendental and $`d\ge1`$.
>
> **1\.** If $`g:\mathbb P^1_\mathbb C\to\mathbb P^1_\mathbb C`$ has degree $`d`$, at most $`4d`$ distinct labels $`t_i(P)`$ belong to $`g(\mathbb P^1(\overline{\mathbb Q}))`$.
>
> **2\.** Suppose $`n\gt 4d`$ and $`E'/\overline{\mathbb Q}`$ is an elliptic curve. There exist a degree-$`d`$ map $`g:E'_\mathbb C\to\mathbb P^1_\mathbb C`$ and points $`R_i\in E'(\overline{\mathbb Q})`$ satisfying $`g(R_i)=t_i(P)`$ for every $`i`$ if and only if $`d`$ is even and there exists an isogeny $`E'\to E`$ of degree $`d/2`$ over $`\overline{\mathbb Q}`$.

<sub>Also in `elliptic/elliptic_ramsey.tex`, not listed: 3 lemmas.</sub>

### `primes/prime_signatures.tex`

**Theorem** · `t:intro`

> Assume Dirichlet GRH. For any $`r\ge2`$ independent quadratic characters modulo $`Q`$ and any $`r`$ target signs, there is a prime $`p\nmid Q`$ agreeing with all but at most one sign and satisfying
>
> ```math
> p\ll \binom r{\lfloor r/2\rfloor}^{\!2}\log^2(2Q).
> ```
>
> For fixed $`0\lt \rho\lt 1/2`$, allowing $`\lfloor\rho r\rfloor`$ errors gives
>
> ```math
> p\ \ll\ \log^2(2Q)\,
>   2^{\,\lbrace 2H_2(1/2-\sqrt{\rho(1-\rho)})+o(1)\rbrace r}.
> ```
>
> The $`o(1)`$ is uniform in $`Q`$, the characters and the target for fixed $`\rho`$.

*Proof uses an imported input. Assume Dirichlet GRH (from AxiomMath ERH theorem); bounds proved from it via Fourier/Hamming-ball argument.*

**Proposition** · `p:prime`

> Let $`f`$ be such a witness and set $`T=L(f)/\widehat f(0)`$. Assume that each nonzero frequency in its Fourier support gives a nonprincipal character $`\chi^u=\prod_i\chi_i^{u_i}`$. Let $`F`$ be the largest primitive conductor on this support, including conductor $`1`$ for the trivial term. Under Dirichlet GRH there is an absolute $`C`$ such that if
>
> ```math
> x\ge C\left[T^2(1+\log F)^2+T\log(2\mathop{\mathrm{rad}} Q)\right],
>  \qquad(1)
> ```
>
> then $`\#\lbrace p\le x:p\nmid Q,\ s(p)\in D\rbrace \ge x/(4T\log x)`$. In particular with full independence one may use $`T=\varphi_G(D)`$, and the least such prime is $`\ll T^2\log^2(2Q)`$.

**Theorem** · `t:exact`

> Take $`r\ge2`$, let $`m`$ be a median of $`\mathop{\mathrm{Bin}}(r-1,u)`$ and put $`j_0=m+1`$. Then
>
> ```math
> \boxed{\displaystyle
>  \varphi_G(B_1)=\frac{1}{j_0}\sum_{j=0}^{r}\binom rj(q-1)^j|j_0-j|.}
>  \qquad(2)
> ```
>
> For $`q=2`$ this equals $`\binom r{\lfloor r/2\rfloor}`$. For fixed $`q`$ it is asymptotic to $`q^r\sqrt{2/[\pi(q-1)r]}`$. Among probability measures avoiding $`B_1`$, the smallest possible maximum absolute nontrivial character expectation is exactly $`1/(\varphi_G(B_1)-1)`$.

**Theorem** · `t:product`

> On a product $`G_1\times\cdots\times G_b`$, with $`G_i=(\mathbb Z/q_i\mathbb Z)^{r_i}`$, let $`D=\prod_i B_1^{(i)}`$. Write $`T_i`$ for the value in [eq:exact] on the $`i`$th factor. Then
>
> ```math
> \varphi_{\prod_iG_i}(D)=\prod_i T_i .
> ```
>
> The optimum with nonnegative Fourier coefficients is $`\prod_i q_i^{r_i-1}`$. These formulas hold for integer $`r_i\ge2`$, independently of the alphabet sizes. For translated balls the first formula holds unchanged.

**Corollary** · `c:quartets`

> Group $`4b`$ independent quadratic characters modulo $`Q`$ into $`b`$ ordered quartets and prescribe all $`4b`$ signs arbitrarily. Under Dirichlet GRH some prime $`p\nmid Q`$ with
>
> ```math
> p\ll 36^b\log^2(2Q)
> ```
>
> matches exactly three signs in *every* quartet. For $`x\ge C36^b\log^2(2Q)`$ at least $`x/(4\cdot6^b\log x)`$ primes up to $`x`$ do so.

**Theorem** · `t:prop`

> If the characters are independent of order $`q`$, each $`B_{\lfloor\rho r\rfloor}(a)`$ contains the signature of some prime $`p\nmid Q`$ with
>
> ```math
> p\ll\log^2(2Q)\ q^{\lbrace 2H_q(a_q(\rho))+o(1)\rbrace r}.
> ```
>
> A more general version applies when every nonzero relation among the characters has weight greater than $`2k+1`$. Here one may take $`k=\lceil (a_q(\rho)+\eta)r\rceil`$ for any fixed sufficiently small $`\eta\gt 0`$, and use the exponent $`2H_q(a_q(\rho)+\eta)+o(1)`$.

## expander_cut_research

**Formal arithmetic hardness on every expander, despite easy evaluation over many finite fields** — [`paper.tex`](expander_cut_research/paper.tex)

Packet notes: [`README.md`](expander_cut_research/README.md).

**Theorem** (Transfer and main lower bound) · `thm:main`

> Let $`G`$ be connected, $`h=h(G)`$, and $`D`$ be prime to $`\mathop{\mathrm{char}} F`$ when the characteristic is positive (no restriction in characteristic zero). For $`m\ge2`$ with
>
> ```math
> r_m=1+(m-1)^2+(m-2)^2(m-1)\le h,
> ```
>
> there is an explicit coefficient-extraction reduction from $`Z_{G,D}`$ to $`\mathop{\mathrm{HC}}_m`$, with overhead polynomial in $`m,D`$ per circuit gate for exact and Laurent-border circuits. For the truncated Zariski border model the overhead is polynomial in $`N,M,D,m`$ per gate.
>
> Consequently, accepting the manuscript theorem of OpenAI [oaihc], for any fixed $`a\gt 0,b\gt 0`$ and sufficiently large $`N`$, every connected $`G`$ with $`h(G)\ge N^a`$ and every $`D\le N^b`$ satisfying the characteristic condition obey
>
> ```math
> \underline{L}_{\le DM}(Z_{G,D})\ge
>  \exp\!\left(c_a\frac{(\log N)^2}{(\log\log N)^2}\right),
> ```
>
> for some $`c_a\gt 0`$ (the threshold may depend on $`a,b`$ and the characteristic). In particular the same is a lower bound for exact and ordinary border circuits. Using only the Anthropic lower bound [anthvp] instead, exact and Laurent-border sizes are at least $`\exp(c'_a(\log N)^{4/3})`$.

**Theorem** (Many-field evaluation separation) · `thm:many`

> Fix a prime power $`q=p^f`$ and a positive vertex-expansion constant $`\alpha`$. Write $`\partial_V S`$ for the vertices outside $`S`$ adjacent to a vertex in $`S`$. For every sufficiently large connected $`N`$\-vertex graph $`G`$ satisfying
>
> ```math
> |\partial_V S|\ge\alpha |S|\qquad(0\lt |S|\le N/2),
> ```
>
> put $`\ell=\lfloor\sqrt{\log_q N}\rfloor`$ and $`D_N=\prod_{j=1}^{\ell}(q^j-1)`$. Then $`D_N\le N`$ and $`Z_{G,D_N}`$ has the lower bounds of Theorem [thm:main] in characteristic $`p`$, even over $`\overline{\mathbb F}_p`$. Yet, for each $`1\le j\le\ell`$, the function on $`\mathbb F_{q^j}^{E}`$ given by evaluating this same formal polynomial is computable uniformly in deterministic logarithmic space, with the graph and weights supplied as input. For bounded-degree graphs its degree is $`O(N^2)`$ and it has $`O(N)`$ variables. In characteristic two, evaluation is exactly the connectivity indicator for the spanning graph formed by zero-weight edges.

*Proof uses an imported input. Lower bounds follow from thm:main transfer, which accepts OpenAI Hamiltonian-cycle circuit lower bound; lem:easy part unconditional.*

**Corollary** (Explicit cubic examples) · `cor:ram`

> Assume OpenAI family 178 [oairam]. For every fixed $`d\ge3`$, every sufficiently large even $`N`$, and every fixed finite field $`\mathbb F_q`$, one can deterministically construct in polynomial bit time a simple $`d`$\-regular Ramanujan graph and the integer exponent $`D_N`$ of Theorem [thm:many]. These graphs give a uniformly specified polynomial family with the stated lower bounds, while all the indicated finite-field evaluation functions are in deterministic logarithmic space. In particular $`d=3`$ suffices.

*Proof uses an imported input. Assumes OpenAI family 178 (Ramanujan construction) plus lower bounds of thm:main/thm:many.*

**Corollary**

> For fixed maximum degree $`\Delta`$, fixed $`D\ge1`$, and fixed integer bound $`W\ge1`$, $`Z_{G,D}(w)`$ on $`0\le w_e\le W`$ has a uniform exact deterministic bit algorithm in time $`2^{O(N/\sqrt{\log N})}`$, accepting the clause-count theorem of Anthropic [antheth]. Thus for $`D=1`$ it applies over the integers to the very same zero-field cut polynomial with the all-characteristic arithmetic lower bound (over characteristic zero). This statement is for fixed $`D,W`$ only, not for the growing exponent $`D_N`$.

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

## fabius-derivatives

**Three universal derivatives and an obstruction at the fourth** — [`fabius.tex`](fabius-derivatives/fabius.tex)

Packet notes: [`README.txt`](fabius-derivatives/README.txt).

**Theorem** (Three orders and four orders) · `th:headline`

> The points where the signed triple at orders $`n,2n,4n`$ has finite cluster set $`\mathbb R^3`$ form a dense $`G_\delta`$ set of Hausdorff dimension $`1/8`$. At every $`x`$, if the first three derivatives approach nonzero real numbers $`a,b,c`$ and $`U^{(8n)}(x)`$ stays bounded on the same subsequence, then
>
> ```math
> \frac{|a|^2|c|}{|b|^3}\ \in\ \sqrt2\,\exp(4e\mathbb Z).
> ```

**Theorem** (Proportional orders) · `th:pairs`

> Fix $`c\gt 1`$ and $`m=\lfloor cn\rfloor`$. The largest possible finite cluster set of $`(U^{(n)}(x),U^{(m)}(x))`$, where largest means inclusion, and the Hausdorff dimension of the points realizing it are as follows.
>
> ```math
> \begin{array}{ccl}
> \text{Order ratio}&\text{Cluster set}&\text{Dimension}\\
> 1\lt c\lt 2 & \lbrace 0\rbrace \times\mathbb R & 1/(2c)\\
> c=2   & \mathbb R^2 & 1/4\\
> c\gt 2   & \mathbb R^2 & (c-1)/(2c)\\
> \end{array}
> ```
>
> In each case the set of realizing points is a dense $`G_\delta`$.

**Theorem** · `th:patterns`

> There are a point $`x\in(-1,1)`$ and a sequence $`n\to\infty`$ such that $`|U^{(2^jn)}(x)|\to a_j`$ for every $`0\le j\lt r`$ if and only if
>
> ```math
> \frac{a_{j+2}a_j^2}{a_{j+1}^3}\in
>        \bigl\lbrace \sqrt{2}\,\exp(4e\ell):\ell\in\mathbb Z\bigr\rbrace
>        \qquad(0\le j\le r-4).
> ```
>
> For $`2\le r\le4`$ every choice of signs of these limits can be prescribed as well.
>
> More precisely, take open neighborhoods of the prescribed magnitudes or, in the signed assertion, of the prescribed signed values. There exist $`c\gt 0`$ and arbitrarily large $`n`$ such that each pair $`[2s/2^n,(2s+2)/2^n]\subset[0,1]`$ contains a closed interval in the $`y=(x+1)/2`$ coordinate of length at least $`c\,4^{-m_{r-1}}`$ on which all the requested neighborhood conditions hold.

**Theorem** (The fourth derivative magnitude is predicted by the first three) · `th:prediction`

> Suppose that along a subsequence of $`n`$ the derivative magnitudes at the orders $`n,2n,4n`$ converge to $`a,b,c\gt 0`$. Set
>
> ```math
> R=\frac{1}{4e}\log\left(\frac{c a^2}{\sqrt2\,b^3}\right),
>  \qquad \|t\|=\mathop{\mathrm{dist}}(t,\mathbb Z).
> ```
>
> For every fixed integer $`h\ge0`$ one then has
>
> ```math
> \frac{|U^{(8n+h)}(x)|}{M_{8n+h}}\longrightarrow F(2\|2^hR\|).
> ```
>
> In particular, equal positive limiting magnitudes force $`|U^{(8n)}(x)|\sim F(\log 2/(4e))M_{8n}`$.

**Theorem** · `th:dimension`

> For each fixed $`r\ge2`$, the set of points realizing every admissible positive magnitude pattern of length $`r`$ is a dense $`G_\delta`$ of local Hausdorff dimension $`2^{-r}`$. For $`2\le r\le4`$ the same holds when all admissible signs at nonzero magnitudes are required. At lengths two and three the resulting signed cluster set is the whole Euclidean space. For a single fixed admissible positive pattern the dimension is again $`2^{-r}`$.

**Corollary**

> There is a dense $`G_\delta`$ of Hausdorff dimension zero on which every admissible positive magnitude pattern of every finite length occurs, and every signed triple occurs.

<sub>Also in `fabius.tex`, not listed: 2 lemmas.</sub>

## finite_integral_points_noncomputable

**Finite Integral Point Sets of Noncomputable Size — A smooth geometrically rational family with weak approximation and local integral sections** — [`paper.tex`](finite_integral_points_noncomputable/paper.tex)

Packet notes: [`README.md`](finite_integral_points_noncomputable/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Single-fold representation, imported) `thm:sf`.

**Theorem** (Universal finite-point compiler) · `thm:universal`

> Assume the single-fold Diophantine theorem of [singlefold]. For any partial computable function $`f:\mathbb N\rightharpoonup\mathbb N`$ there exist a fixed integer $`N_0`$ and a closed affine scheme
>
> ```math
> \mathcal X\subset\mathbb A^{N_0}_{\mathbb Z[a]}
> ```
>
> cut out by two polynomials of total degrees at most $`4`$ and $`2`$ (also counting the parameter $`a`$), with the following properties.
>
> **1\.** The morphism $`\mathcal X\to\mathop{\mathrm{Spec}}\mathbb Z[a]`$ is smooth of relative dimension $`N_0-2`$, and all geometric fibers are integral and rational.
>
> **2\.** It has sections after base change to $`\mathbb Z[1/2,a]`$ and to $`\mathbb Z[1/3,a]`$. Consequently, for each $`n\in\mathbb N`$, the specialization $`X_n`$ has points over $`\mathbb R`$, $`\mathbb Q`$, and every $`\mathbb Z_p`$, and in fact over every $`\mathbb Z/m\mathbb Z`$.
>
> **3\.** For every $`n\in\mathbb N`$, $`X_{n,\mathbb Q}`$ satisfies weak approximation.
>
> **4\.** $`X_n(\mathbb Z)`$ is finite and is nonempty precisely when $`f(n)`$ is defined. There is a distinguished coordinate $`h`$ which equals $`f(n)`$ at every integral point of $`X_n`$.
>
> **5\.** More precisely, there are fixed auxiliary natural-number coordinates $`x_2,\dots,x_r`$ such that, on a nonempty fiber, the projection onto $`(h,x_2,\ldots,x_r)`$ is a singleton $`(h_n,x_{2,n},\ldots,x_{r,n})`$. The number of integral points is exactly
>
> ```math
> \#X_n(\mathbb Z)=r_4(h_n)\prod_{i=2}^{r}r_4(x_{i,n}),
> ```
>
> where $`r_4(b)=\#\lbrace u\in\mathbb Z^4:\sum_{j=1}^4u_j^2=b\rbrace`$ (so $`r_4(0)=1`$).

**Theorem** (One fixed family with noncomputable finite point counts) · `thm:busy`

> There is a family as in Theorem [thm:universal] for which $`\lbrace n:X_n(\mathbb Z)\ne\varnothing\rbrace`$ is many-one complete among recursively enumerable subsets of $`\mathbb N`$. Moreover neither of the functions
>
> ```math
> C(n)=\#X_n(\mathbb Z),\qquad
> H(n)=\max\bigl(\lbrace 0\rbrace \cup\lbrace \|P\|_\infty:P\in X_n(\mathbb Z)\rbrace \bigr)
> ```
>
> has a total computable majorant. In particular, there is no algorithm deciding the integral local-to-global implication on these promised inputs, no computable bound on the heights of solutions, and no computable bound on the finite cardinalities of the integral point sets, even for this one fixed family.

**Proposition** (Smoothness in all characteristics) · `prop:smooth`

> The family [eq:family] is smooth over $`\mathop{\mathrm{Spec}}\mathbb Z[a]`$ of relative dimension $`M+4=N_0-2`$.

**Proposition** (Geometric integrality and rationality) · `prop:rational`

> Every geometric fiber of $`\mathcal X\to\mathop{\mathrm{Spec}}\mathbb Z[a]`$ is integral and rational.

**Proposition** (Explicit local integral sections) · `prop:local`

> The family admits sections over $`\mathbb Z[1/2,a]`$ and $`\mathbb Z[1/3,a]`$, and every specialization admits integral points modulo every positive integer and over every $`\mathbb Z_p`$.

**Proposition** (Weak approximation for the envelope) · `prop:weak`

> For every integer $`n`$, the $`\mathbb Q`$\-variety $`X_{n,\mathbb Q}`$ defined by [eq:family] satisfies weak approximation.

**Proposition** (All integral points, without exceptions) · `prop:points`

> For each integer $`n`$ the set of integral points of [eq:family] is in bijection with
>
> ```math
> \coprod_{\substack{x\in\mathbb N^r\\P(n,x)=0}}
> \prod_{i=1}^{r}\left\lbrace (u_{i1},\ldots,u_{i4})\in\mathbb Z^4:\sum_{j=1}^4u_{ij}^2=x_i\right\rbrace .
> ```
>
> The bijection preserves the projected tuple $`x`$.

**Corollary** (Busy-beaver envelopes) · `cor:bb`

> For a standard programming language with a universal interpreter and programs that can contain binary integer constants with $`O(\log L)`$ encoding length, let $`\ell(n)`$ be the bit length of a program code and set
>
> ```math
> C^*(L)=\max_{\ell(n)\le L}C(n),\qquad H^*(L)=\max_{\ell(n)\le L}H(n),
> ```
>
> with empty maxima interpreted as zero. Both functions eventually exceed every total computable function $`b:\mathbb N\to\mathbb N`$.

**Corollary** (Exact computability degree)

> Both $`C`$ and $`H`$ in Theorem [thm:busy] have Turing degree $`\mathbf{0}'`$. Moreover both have computable increasing approximations by finite boxes, but no computable convergence modulus.

**Corollary** (No complete effective finite-point enumerator) · `cor:enum`

> There is no algorithm which, given $`n`$, outputs the complete finite list of $`X_n(\mathbb Z)`$ and halts, even when supplied the promises and the two section formulas. Nor is there an algorithm deciding whether this finite set is empty, or computing its cardinality.

**Corollary** (A fixed uniform family of local–global counterexamples)

> The set $`\lbrace n:X_n(\mathbb Z)=\varnothing\rbrace`$ is co-recursively-enumerable complete. In each such case $`X_n`$ has points in $`\mathbb Z_p`$ for every prime and in $`\mathbb R`$, and its rational variety has weak approximation. In particular no effective criterion with recursively enumerable certificates for all and only these failures can exist.

Stated in the paper but not proved there:

**Theorem** (Single-fold representation, imported) · `thm:sf`

> For every recursively enumerable subset $`S\subseteq\mathbb N^k`$, there is an integer polynomial $`P(A_1,\ldots,A_k,W_1,\ldots,W_m)`$ such that for each $`a\in\mathbb N^k`$ the equation $`P(a,w)=0`$ has one solution $`w\in\mathbb N^m`$ if $`a\in S`$, and none otherwise.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 1 lemma, 2 remarks.</sub>

## fluid_averages_research

**Undecidable, convergent Lagrangian time averages in one smooth forced Navier–Stokes flow** — [`fluid_averages.tex`](fluid_averages_research/fluid_averages.tex)

Packet notes: [`README.md`](fluid_averages_research/README.md).

**Theorem** (Fixed-flow binary averages) · `main`

> Fix a positive computable $`\nu`$, an integer $`k\ge0`$, and a rational $`\eta\gt 0`$. One can construct a single computably smooth force $`f`$, velocity $`u`$, pressure $`p`$, observable $`h\ge0`$ and computable sequence $`a_e\in\mathbb Q^3/\mathbb Z^3`$ with the following properties.
>
> **1\.** The force and velocity are divergence free and mean zero, and are stationary for $`t\ge1`$. Equation [NS] has $`(u,p)`$ as its unique global classical solution from rest. All mixed derivatives are bounded effectively. The maximum over mixed derivatives of order at most $`k`$ of $`\|u\|_\infty+\|f\|_\infty`$ (with the derivatives applied to each field) is less than $`\eta`$.
>
> **2\.** All $`a_e`$ lie on a fixed rational coordinate line $`X=X_*, Z=0`$. For every $`e`$, the limit
>
> ```math
> A(e)=\lim_{T\to\infty}\frac1T\int_0^T h(\Phi_t(a_e))\,dt
>  =\mathbf 1_K(e)
> ```
>
> exists. The observable and field are independent of $`e`$.
>
> **3\.** There is a fixed rational strip $`H=\lbrace 1/32\lt Y\lt 1/8\rbrace`$ such that $`\Phi_t(a_e)`$ enters $`H`$ if and only if $`e\in K`$. For negative instances it never has $`Y\lt 3/16`$ in the chosen coordinate chart; for positive instances there is a visit with distance at least $`1/32`$ from the strip boundary.
>
> In particular no algorithm, even on the promise that the limit is $`0`$ or $`1`$, approximates it with error at most $`1/3`$ on every encoded input.

**Theorem** (A noncomputable ensemble limit) · `ensemble`

> For the same fixed fields and observable there is a computable probability measure $`\mu`$ on the rational coordinate line (supported on its closure if necessary) such that
>
> ```math
> \lim_{T\to\infty}\int \frac1T\int_0^T h(\Phi_t(a))\,dt\,d\mu(a)
>  = \Omega_K:=\sum_{e=0}^\infty 3\,4^{-e-1}\mathbf 1_K(e).
> ```
>
> The real $`\Omega_K`$ is left-c.e. and has Turing degree $`\mathbf 0'`$. Every finite-time ensemble integral at a positive rational $`T`$ is computable uniformly in $`T`$ and desired accuracy. There are rational times $`t_n\to\infty`$ and a fixed positive rational $`c`$ such that $`c^{-1}\int h(\Phi_{t_n}(a))\,d\mu(a)`$ is a computable, nondecreasing sequence converging to $`\Omega_K`$.

**Corollary** (No effective convergence modulus) · `modulus`

> There is no computable function $`M(e)`$ giving a time beyond which all the averages $`A_T(e)`$ are within $`1/3`$ of their limits, uniformly on encoded labels. Nor is there a computable modulus of convergence for the sequence $`B_n`$ or the ensemble integral in [Omega].

<sub>Also in `fluid_averages.tex`, not listed: 1 lemma.</sub>

## four_cycle_research

**Sparse Four-Cycle Counting and All-Edge Sensitivity — A deterministic exponent of $`(13-\sqrt{19})/6`$** — [`paper.tex`](four_cycle_research/paper.tex)

Packet notes: [`README.md`](four_cycle_research/README.md).

**Theorem** (Main algorithm) · `thm:main`

> Assume the rectangular upper bound [eq:mm] below. For every fixed $`\varepsilon\gt 0`$ there is a uniform deterministic algorithm which, given $`G`$, integer vectors $`w,h\in\mathbb Z^E`$ with $`|w_e|,|h_e|\lt 2^B`$, computes
>
> ```math
> F_G(w),\qquad \nabla F_G(w),\qquad \nabla^2 F_G(w)h
> ```
>
> exactly, using $`O_\varepsilon(M^{\gamma_\star+\varepsilon})`$ word operations when $`B=O(\log M)`$, where words have $`O(\log M)`$ bits. More generally, its random-access bit-cost is at most
>
> ```math
> O_\varepsilon\big(M^{\gamma_\star+\varepsilon}(B+\log M)^2\big),\qquad
>  \gamma_\star=\frac{13-\sqrt{19}}6.
> ```
>
> The same bound, with $`O(|V|)`$ additional words for explicit isolated vertices, gives all weighted edge and vertex participation totals. All computation paths satisfy the time bound; no randomized hashing is needed.

**Theorem** (Marked-edge distributions) · `thm:marked`

> Under the same assumption, for any designated subset $`S\subseteq E`$, the exact integers
>
> ```math
> D_{e,j}=\#\lbrace C\in\mathcal C_4(G):e\in E(C),\ |E(C)\cap S|=j\rbrace
> \quad (e\in E,\ 0\le j\le4)
> ```
>
> can all be computed within $`O_\varepsilon(M^{\gamma_\star+\varepsilon})`$ word time, as can the unconditional histogram $`D_j`$ and the analogous vertex-conditioned histograms. Integer-weighted versions have the cost [eq:bit]. More generally a fixed number of marked edge sets can be handled simultaneously, with a constant depending on that number.

**Corollary** (Permutation profiles)

> Under the same rectangular premise, for a permutation of length $`n`$, all 24 exact counts of order-isomorphic subsequences of length four can be computed deterministically in time $`O_\varepsilon(n^{\gamma_\star+\varepsilon})`$ in the word model.

<sub>Also in `paper.tex`, not listed: 1 lemma, 1 remark.</sub>
