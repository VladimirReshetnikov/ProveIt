# Results in the research packages

Theorem, proposition and corollary statements from every package in [`packages/`](packages/), grouped by subject category as in `packages/`, in package and document order. [`README.md`](README.md) explains how they were extracted and what the proof notes mean.

## Number theory

### ai_math_research_extensions_2026-12-01

**Rational-point universality on nearly round algebraic spheres — An explicit degree-eight construction and its undecidability consequences** — [`geometry/near_round_undecidability.tex`](packages/number-theory/ai_math_research_extensions_2026-12-01/geometry/near_round_undecidability.tex)

**Superlinear gate lower bounds for exact and exponentially accurate quantum circuits** — [`quantum/quantum_lower_bounds.tex`](packages/number-theory/ai_math_research_extensions_2026-12-01/quantum/quantum_lower_bounds.tex)

Package notes: [`README.txt`](packages/number-theory/ai_math_research_extensions_2026-12-01/README.txt).

#### `geometry/near_round_undecidability.tex`

**Theorem** (Rational universality in degree eight) · `thm:main`

> There is an algorithm that, given
>
> ```math
> f\in\mathbb Z[x_1,\ldots,x_m]\ (m\ge1),\qquad
>  \epsilon\in\mathbb Q,\qquad 0\lt \epsilon\le\tfrac12,
> ```
>
> constructs an integer $`d\ge3`$ and a polynomial $`H\in\mathbb Z[X_1,\ldots,X_d]`$ of total degree exactly eight such that the following hold.
>
> **(i)** The entire real zero set $`\Sigma=H^{-1}(0)`$ is the boundary of the compact strictly convex body
>
> ```math
> K=\lbrace X\in\mathbb R^d:H(X)\le0\rbrace .
> ```
>
> It is connected and real analytic, and $`\nabla H`$ is nonzero at every point of $`\Sigma`$.
>
> **(ii)** There is a positive real-analytic function $`r:\mathbb S^{d-1}\to\mathbb R`$ with
>
> ```math
> \Sigma=\lbrace r(\omega)\omega:\omega\in\mathbb S^{d-1}\rbrace ,
>  \qquad \left\lVert r-1\right\rVert_{C^2_*}\le\epsilon.
> ```
>
> Every principal curvature of $`\Sigma`$ belongs to $`[1-\epsilon,1+\epsilon]`$.
>
> **(iii)** For $`N=(0,\ldots,0,1)`$, there is an explicit bijection
>
> ```math
> \Sigma(\mathbb Q)\setminus\lbrace N\rbrace
>  \longleftrightarrow
>  \lbrace x\in\mathbb Q^m:f(x)=0\rbrace \times\mathbb Q.
> ```
>
> All rational points of $`\Sigma`$ lie on the exact unit sphere.
>
> For each specified finite integer $`k\ge2`$, the algorithm can instead ensure arbitrary prescribed $`C^k`$ closeness of $`r`$ to $`1`$, while retaining total degree eight and the same rational-point bijection.

**Corollary** (Undecidability under explicit geometric promises) · `cor:undecidable`

> Accept the arithmetic premise above and fix any rational $`0\lt \epsilon\le1/2`$. No algorithm, on every valid input from the family in Theorem \[thm:main\], can decide whether $`N`$ is the only rational point, whether a second rational point exists, or whether the rational-point set is finite. An oracle for any of these promised questions suffices to compute $`0'`$, and an oracle for $`0'`$ suffices to answer them. The construction gives a computable many-one reduction *from rational polynomial solvability* to the additional-point problem; it does not establish many-one completeness for the halting problem.

**Proposition** · `prop:rational`

> For every positive integer $`M`$,
>
> ```math
> \lbrace X\in\mathbb Q^d:H(X)=0\rbrace
>  =\lbrace X\in\mathbb S^{d-1}(\mathbb Q):P(X)=0\rbrace .
> ```
>
> In particular, it has the rational-point description \[eq:mainbijection\].

**Corollary** (No computable additional-point height bound) · `cor:height`

> Under the same accepted premise, no total computable function of the binary description length of $`H`$ bounds the height of some rational point of $`\Sigma`$ different from $`N`$, whenever such a point exists, even within the family of Theorem \[thm:main\] with fixed $`\epsilon`$.

<sub>Also in `geometry/near_round_undecidability.tex`, not listed: 5 lemmas.</sub>

#### `quantum/quantum_lower_bounds.tex`

**Theorem** (Main theorem) · `thm:main`

> Assume the repository counting theorem stated in Section \[sec:input\]. There is one language $`F\in\mathsf{E}^{\mathsf{NP}}`$ such that, for every fixed finite algebraic gate set $`G`$ as above, there is a constant $`c_G\gt 0`$ with
>
> ```math
> \mathop{\mathrm{QSize}}_G^{\,2^{-N}}(F|_{\lbrace 0,1\rbrace ^N})
>    \gt  c_G N\sqrt{\log_2 N}
> ```
>
> for infinitely many $`N`$. The same language $`F`$ works for all such $`G`$. Consequently the same bound holds for exact computation.

*Proof uses an imported input. Theorem begins "Assume the repository counting theorem" (Anthropic clause-sensitive counting, Section input); extension proved from it.*

**Corollary** · `cor:littleo`

> For every fixed finite algebraic $`G`$, the language $`F`$ has no family of exact $`G`$\-circuits of size $`o(N\sqrt{\log_2 N})`$. In particular, it has no linear-size exact $`G`$\-circuit family.

**Corollary** (A quantitative witness checker) · `cor:checker`

> The value $`V(Q)`$ can be compared exactly with
>
> ```math
> \tau=2^{-\ell-b-1}
> ```
>
> in deterministic time $`2^{O((s+n)/\sqrt{\log_2(s+n+2)})}`$. Every unsatisfiable system rejects every guessed $`Q`$ under the rule $`V(Q)\lt \tau`$. A circuit describing a satisfying assignment with error $`\epsilon\lt \tau/b`$ is accepted.

<sub>Also in `quantum/quantum_lower_bounds.tex`, not listed: 2 definitions, 5 lemmas.</sub>

### algebraic_spheres_degree12

**Undecidability of the Hasse principle on smooth algebraic spheres of degree twelve** — [`paper.tex`](packages/number-theory/algebraic_spheres_degree12/paper.tex)

Package notes: [`README.md`](packages/number-theory/algebraic_spheres_degree12/README.md).

**Theorem** (Effective spherical normal form) · `thm:main`

> There is a computable transformation sending every finite nonempty list $`q_1,\dots,q_s\in\mathbb Z[X_1,\dots,X_n]`$ of degree at most two to an integer polynomial $`F`$ in $`n+11`$ variables of degree exactly twelve with the following properties. Put $`V=\lbrace F=0\rbrace \subset\mathbb A^{n+11}_{\mathbb Q}`$.
>
> **1\.** $`V`$ is smooth over $`\mathbb Q`$ and geometrically integral.
>
> **2\.** $`V(\mathbb R)`$ is a compact smooth radial graph about a known rational center, hence diffeomorphic to $`S^{n+10}`$.
>
> **3\.** $`V(\mathbb Z_p)\ne\varnothing`$ for every prime $`p`$ (using the displayed integral equation).
>
> **4\.** $`V(\mathbb Q)\ne\varnothing`$ if and only if the simultaneous equations $`q_i=0`$ have a solution in $`\mathbb Q^n`$. There is an explicit rational decoding map on all rational points of $`V`$.

**Corollary** · `cor:degree`

> Under \[h10\], the rational-point decision problem on the promised class in Theorem \[thm:main\] is undecidable and has oracle complexity $`0'`$ in the sense of mutual Turing reductions with the halting problem that only query promised instances. It remains undecidable to distinguish Hasse-principle failures from rationally soluble members of this class.

*Proof uses an imported input. Proved in Compiler section from reduction plus imported OpenAI H10(Q) undecidability and Turing degree 0' (cite h10).*

**Theorem** · `thm:fixed`

> Assume additionally the Diophantine definition of $`\mathbb Z`$ in $`\mathbb Q`$ claimed by Bhargava and Burungale \[bb\]. There exists a fixed integer $`d_0`$ and a computable family of degree-twelve polynomials in exactly $`d_0+1`$ variables, each defining a smooth geometrically integral affine hypersurface with real locus diffeomorphic to $`S^{d_0}`$ and with points over every $`\mathbb Z_p`$, such that rational-point existence in this family is many-one equivalent to the halting problem.

**Corollary** (Projective algebraic spheres) · `cor:projective`

> Under \[h10\], rational-point existence is undecidable for smooth projective geometrically integral varieties over $`\mathbb Q`$ which have points at every completion and whose real loci are diffeomorphic to spheres. Under the additional hypothesis of Theorem \[thm:fixed\] this remains true in one fixed dimension with many-one hardness.

**Corollary** (No computable least-point height bound) · `cor:height`

> Under \[h10\], no total computable function of the bit length of an integer polynomial can bound the minimum rational-coordinate height of a rational point on every soluble promised hypersurface. Even a bound only on the denominators of all coordinates of some rational point is impossible.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### arithmetic_equivalence

**Arithmetic equivalence from small primes — A Galois-closure-free effective second-moment theorem** — [`paper.tex`](packages/number-theory/arithmetic_equivalence/paper.tex)

Package notes: [`README.md`](packages/number-theory/arithmetic_equivalence/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Adopted ERH input, AxiomMath) `input`.

**Theorem** (Small-prime criterion) · `main`

> For admissible fields $`K,L`$, assuming Input \[input\] below, if their Dedekind zeta functions differ, $`W((100B)^2)`$ is nonempty. Consequently,
>
> ```math
> \zeta_K=\zeta_L\iff a_K(p)=a_L(p)
>  \quad\text{for every prime }p\le (100B)^2,\ p\nmid R.
> ```
>
> If the degrees are equal to $`n`$, then, for $`x\ge(100B)^2`$,
>
> ```math
> \# W(x)\ge \frac{x}{2n^2\log x}.
> ```
>
> In fact for every real $`X\ge (1000B)^2`$,
>
> ```math
> \#\lbrace X\lt p\lt 2X:p\nmid R,\ a_K(p)\ne a_L(p)\rbrace
>  \ge \frac{X}{2n^2\log(2X)}.
> ```
>
> These assertions also hold for admissible finite étale algebras, with the conventions above.

**Theorem** (Exact modular moment recovery) · `gram`

> For admissible finite étale algebras $`A,C`$ of degrees $`a,c`$, and $`R`$ a multiple of $`D_AD_C`$, let $`r(A,C)`$ be the number of field factors of $`A\otimes_\mathbb Q C`$. Write
>
> ```math
> H=ac+c\log D_A+a\log D_C+\log R.
> ```
>
> For $`x\ge (200H)^2`$, $`r(A,C)`$ is the unique nearest integer to
>
> ```math
> \frac{2}{x}\sum_{\substack{p\le x\\p\nmid R}}
>        a_A(p)a_C(p)\log p\,(1-p/x).
> ```
>
> In particular the complete Gram matrix of any finite family of permutation characters of admissible fields can be recovered by a finite scan of small primes. All rational linear relations between these characters, and hence all integer multiplicative relations between their Dedekind zeta functions, are then determined by rational linear algebra.

**Corollary** (Recovering ordered-tuple orbits) · `tuples`

> Let $`K`$ be admissible of degree $`n`$, $`1\le k\le n`$, and let $`R`$ be a positive multiple of $`D_K`$. Let $`o_k`$ be the number of orbits of its Galois group on ordered $`k`$\-tuples of distinct embeddings. Put
>
> ```math
> H_k=n^k+k n^{k-1}\log D_K+\log R.
> ```
>
> For $`x\ge(200H_k)^2`$, $`o_k`$ is the nearest integer to
>
> ```math
> \frac{2}{x}\sum_{\substack{p\le x\\p\nmid R}}
>  (a_K(p))_k\log p\,(1-p/x),
>  \qquad (v)_k=v(v-1)\cdots(v-k+1).
> ```
>
> Thus fixed-order transitivity can be tested by a prime scan with a degree bound polynomial in $`n`$, without constructing a resolvent or Galois closure.

**Theorem** (Cyclotomic-restricted separation) · `cyc`

> Let $`K,L`$ be admissible fields or finite étale algebras, $`q\ge1`$ an integer, $`J=\mathbb Q(\zeta_q)`$, $`j=\varphi(q)`$, and $`R`$ a positive multiple of $`qD_KD_L`$. In a common normal closure including $`J`$, put $`H_0=\mathop{\mathrm{Gal}}(E/J)`$ and $`M_0=\|\eta|_{H_0}\|^2`$. With $`N=d_K+d_L`$, set
>
> ```math
> B_q=j\big(N^2+2N\log R+N^2\log q\big).
> ```
>
> If the restrictions of the permutation characters to $`H_0`$ differ, there exists $`p\equiv1\pmod q`$, $`p\nmid R`$, $`p\le(100B_q)^2`$, for which $`a_K(p)\ne a_L(p)`$. Equivalently, agreement for these finitely many primes holds if and only if the two base-changed algebras $`K\otimes J,L\otimes J`$ have equal Dedekind zeta functions. The equivalence concerns their absolute zeta functions; no assertion about arbitrary residue classes is made.

Stated in the paper but not proved there:

**Theorem** (Adopted ERH input, AxiomMath) · `input`

> The pole-removed Dedekind zeta function of every totally real or CM field has no zero with real part greater than $`1/2`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 3 lemmas, 1 remark.</sub>

### artin-real-cm

**The Riemann hypothesis for Artin $`L`$-functions cut out by totally real and CM fields** — [`paper.tex`](packages/number-theory/artin-real-cm/paper.tex)

Package notes: [`README.md`](packages/number-theory/artin-real-cm/README.md).

Imported inputs, stated below but not proved in the packet: Theorem AX (\[AX\], `totallyReal_uniformSign`, `totallyReal_poleRemovedZeta`); Theorem OA (\[OA, Theorem 1.1\]).

**Theorem** · `thm:A`

> Let $`L`$ be a number field that is totally real or CM, let $`F\subset L`$ be a subfield with $`L/F`$ Galois, and let $`\rho`$ be a complex representation of $`\mathop{\mathrm{Gal}}(L/F)`$.
>
> **(i)** [U] There are totally real number fields $`E_1,\dots,E_r`$, ray class characters $`\xi_j`$ of $`E_j`$, each totally even or totally odd, and integers $`n_1,\dots,n_r`$ such that
>
> ```math
> L(s,\rho)=\prod_{j=1}^{r}L(s,\xi_j)^{n_j}
> ```
>
> as Euler products, and likewise for the completed $`L`$\-functions.
>
> **(ii)** [AX] $`L(s,\rho)`$ is holomorphic and non-vanishing on $`\lbrace \mathop{\mathrm{Re}} s\gt \tfrac12\rbrace \setminus\lbrace 1\rbrace`$, with $`\mathop{\mathrm{ord}}_{s=1}L(s,\rho)=-\dim V^{\mathop{\mathrm{Gal}}(L/F)}`$. Every zero of $`\Lambda(s,\rho)`$, and every pole of $`\Lambda(s,\rho)`$ other than $`s=0,1`$, lies on the line $`\mathop{\mathrm{Re}} s=\tfrac12`$.
>
> **(iii)** [U] Conversely, let $`\rho`$ be an Artin representation of $`G_\mathbb{Q}`$ with character $`\chi_\rho`$. If $`m\chi_\rho=\sum_j n_j\mathop{\mathrm{Ind}}_{G_{E_j}}^{G_\mathbb{Q}}\xi_j`$ for some integers $`m\ge1`$, $`n_j`$, totally real fields $`E_j`$ and finite-order characters $`\xi_j`$ of $`G_{E_j}`$ that are totally even or totally odd, then $`\rho`$ is of real-or-CM type.

**Theorem** ([AX]) · `thm:B`

> Let $`\rho`$ be as in Theorem \[thm:A\]. If $`\Lambda(s,\rho)`$ has no pole on the line $`\mathop{\mathrm{Re}} s=\frac12`$, then $`\Lambda(s,\rho)`$ is entire apart from possible poles at $`s=0,1`$ and all its zeros lie on $`\mathop{\mathrm{Re}} s=\frac12`$. This holds in particular
>
> **(a)** if $`\rho`$ is a direct sum of monomial representations, for instance whenever $`\mathop{\mathrm{Gal}}(L/F)`$ is nilpotent or supersolvable;
>
> **(b)** if $`\dim\rho=2`$ and $`\rho`$ has solvable image.

**Theorem** ([AX]) · `thm:C`

> Let $`\rho\colon G_\mathbb{Q}\to\mathop{\mathrm{GL}}_2(\mathbb{C})`$ be irreducible and even with solvable image, and let $`f_\rho`$ be the Maass cusp form of weight $`0`$ and Laplace eigenvalue $`\tfrac14`$ on $`\Gamma_0(N)`$, $`N`$ the Artin conductor of $`\rho`$, with nebentypus $`\det\rho`$ and $`L(s,f_\rho)=L(s,\rho)`$. Then all non-trivial zeros of $`L(s,f_\rho)`$ lie on $`\mathop{\mathrm{Re}} s=\frac12`$. The same is true of $`L(s,\mathop{\mathrm{Sym}}^2 f_\rho)`$ and of the Rankin–Selberg $`L`$\-functions $`L(s,f_\rho\times f_{\rho'})`$ for two such representations.

**Theorem** ([AX]) · `thm:D`

> **(a)** (Chebotarev.) Let $`L/F`$ be a Galois extension with $`L`$ totally real or CM, $`G=\mathop{\mathrm{Gal}}(L/F)`$, $`C\subset G`$ a conjugacy class, $`n_L=[L:\mathbb{Q}]`$ and $`d_L=|\mathrm{disc}(L)|`$. Then
>
> ```math
> \Bigl|\pi_C(x)-\frac{|C|}{|G|}\mathop{\mathrm{Li}}(x)\Bigr|\le c_1\Bigl(\frac{|C|}{|G|}\sqrt x\,\log\bigl(d_Lx^{n_L}\bigr)+\log d_L\Bigr)
>  \qquad(x\ge2)
> ```
>
> with an absolute effective constant $`c_1`$; and if $`L\ne\mathbb{Q}`$, some prime $`\mathfrak{p}`$ of $`F`$ of absolute degree one, unramified in $`L`$, with $`\mathop{\mathrm{Frob}}_\mathfrak{p}=C`$, has $`\mathrm{N}\mathfrak{p}\le(4\log d_L+2.5\,n_L+5)^2`$.
>
> **(b)** (Discriminants.) For every $`\varepsilon\gt 0`$, all totally real fields $`K`$ of sufficiently large degree $`n`$ satisfy $`d_K^{1/n}\ge 8\pi e^{\gamma+\pi/2}-\varepsilon=215.33\ldots-\varepsilon`$, and all CM fields of sufficiently large degree satisfy $`d_K^{1/n}\ge8\pi e^{\gamma}-\varepsilon=44.76\ldots-\varepsilon`$. A totally real field of root discriminant $`\lt 8\pi e^{\gamma+\pi/2}`$ has a finite Hilbert class field tower.
>
> **(c)** (Class groups.) The ideal class group of a totally real field $`K`$ is generated by the classes of prime ideals of norm at most $`12\log^2d_K`$.
>
> **(d)** (Real cyclotomic fields.) The class number of $`\mathbb{Q}(\zeta_p+\zeta_p^{-1})`$ is $`1`$ for every prime $`p\le241`$ except $`p=163,191,229`$, where it is $`4`$, $`11`$, $`3`$. The class numbers of $`\mathbb{Q}(\zeta_m+\zeta_m^{-1})`$ for $`m=212`$ and $`m=512`$ are $`5`$ and $`1`$.

**Theorem** ([OA]) · `thm:E`

> Let $`E=\mathbb{Q}(\sqrt{-3})`$ and let $`\rho`$ be an Artin representation of $`G_\mathbb{Q}`$ such that $`\rho(G_E)`$ is abelian. Then $`L(s,\rho)`$ is a product of Dirichlet $`L`$\-functions and of finite-order Hecke $`L`$\-functions over $`E`$; it is holomorphic for $`s\ne1`$ and has no zero in $`\mathop{\mathrm{Re}} s\gt 7/8`$. Consequently $`\zeta_K(s)\ne0`$ for $`\mathop{\mathrm{Re}} s\gt 7/8`$ for every number field $`K\subset E^{\mathrm{ab}}`$, in particular for every pure cubic field $`\mathbb{Q}(\sqrt[3]{m})`$, and $`L(s,f)\ne0`$ for $`\mathop{\mathrm{Re}} s\gt 7/8`$ for every holomorphic newform $`f`$ of weight one with complex multiplication by $`E`$.

**Proposition** (Induction through a central involution) · `prop:ind`

> Let $`G`$ be a finite group and $`c\in G`$ a central element with $`c^2=1`$. Every character $`\chi`$ of $`G`$ can be written
>
> ```math
> \chi=\sum_j n_j\mathop{\mathrm{Ind}}_{M_j}^{G}\lambda_j,\qquad n_j\in\mathbb{Z},
> ```
>
> with subgroups $`M_j\ni c`$ and linear characters $`\lambda_j`$ of $`M_j`$. If $`\chi(c)=\varepsilon\chi(1)`$ with $`\varepsilon\in\lbrace \pm1\rbrace`$, one may moreover take $`\lambda_j(c)=\varepsilon`$ for all $`j`$.

**Proposition** (Converse) · `prop:conv`

> Let $`\rho`$ be an Artin representation of $`G_\mathbb{Q}`$. Suppose that $`m\chi_\rho=\sum_jn_j\mathop{\mathrm{Ind}}_{G_{E_j}}^{G_\mathbb{Q}}\xi_j`$ with $`m\ge1`$, $`n_j\in\mathbb{Z}`$, totally real fields $`E_j`$ and finite-order characters $`\xi_j`$ of $`G_{E_j}`$ such that $`\xi_j(c)=\varepsilon_j`$ for all complex conjugations $`c`$. Then $`\rho`$ is of real-or-CM type.

**Proposition** ([U]) · `prop:ring`

> Let $`K`$ be a real quadratic field, $`\mathcal{O}\subset\mathcal{O}_K`$ an order, and $`H`$ the narrow ring class field of $`\mathcal{O}`$, so that $`\mathop{\mathrm{Gal}}(H/K)\cong\mathrm{Pic}^+(\mathcal{O})`$. Then $`H`$ is totally real or CM. Consequently every character of $`\mathrm{Pic}^+(\mathcal{O})`$ is a totally even or totally odd ray class character of $`K`$.

**Corollary** ([AX]) · `cor:forms`

> Let $`D\gt 0`$ be a non-square discriminant, $`\mathcal{O}`$ the quadratic order of discriminant $`D`$, $`h^+=|\mathrm{Pic}^+(\mathcal{O})|`$, and $`\mathcal C\in\mathrm{Pic}^+(\mathcal{O})`$. Let $`\pi_{\mathcal C}(x)`$ be the number of primes $`p\le x`$, $`p\nmid D`$, that are norms of an invertible $`\mathcal{O}`$\-ideal in the class $`\mathcal C`$ (equivalently, primes represented by the primitive indefinite binary quadratic forms of discriminant $`D`$ in the class corresponding to $`\mathcal C`$). Then, with $`\delta=1/(2h^+)`$ if $`\mathcal C^2=1`$ and $`\delta=1/h^+`$ otherwise,
>
> ```math
> \pi_{\mathcal C}(x)=\delta\mathop{\mathrm{Li}}(x)+O\bigl(\sqrt x\log(Dx)+h^+\log D\bigr),
> ```
>
> with an absolute implied constant. For every character $`\psi`$ of $`\mathrm{Pic}^+(\mathcal{O})`$ the Hecke $`L`$\-function $`L(s,\psi)`$, which is the $`L`$\-function of a Maass form of eigenvalue $`\frac14`$ when $`\psi^2\ne1`$, satisfies the Riemann hypothesis.

**Corollary** ([OA]) · `cor:cubic`

> Let $`N/\mathbb{Q}`$ be a Galois extension with $`N\subset\mathbb{Q}(\sqrt{-3})^{\mathrm{ab}}`$, $`G=\mathop{\mathrm{Gal}}(N/\mathbb{Q})`$ and $`C\subset G`$ a conjugacy class. Then $`\pi_C(x)=\frac{|C|}{|G|}\mathop{\mathrm{Li}}(x)+O_N(x^{7/8}\log x)`$. For instance, for $`m`$ not a cube the number of primes $`p\le x`$, $`p\equiv1\bmod3`$, modulo which $`m`$ is a cubic residue is $`\frac16\mathop{\mathrm{Li}}(x)+O_m(x^{7/8}\log x)`$, and so is the number of primes $`p\le x`$ of the form $`a^2+27b^2`$.

Stated in the paper but not proved there:

**Theorem AX** (\[AX\], `totallyReal_uniformSign`, `totallyReal_poleRemovedZeta`)

> Let $`k`$ be a totally real number field, $`\mathfrak{m}`$ a nonzero ideal of $`\mathcal{O}_k`$, and $`\chi`$ a character of the narrow ray class group of $`k`$ modulo $`\mathfrak{m}`$ that is totally even or totally odd. Put $`\delta=1`$ if $`\chi`$ is principal and $`\delta=0`$ otherwise. Then
>
> ```math
> (s-1)^{\delta}L(s,\chi),\qquad L(s,\chi)=\sum_{(\mathfrak{a},\mathfrak{m})=1}\chi(\mathfrak{a})\,\mathrm{N}\mathfrak{a}^{-s}\quad(\mathop{\mathrm{Re}} s\gt 1),
> ```
>
> extends to an entire function with no zero in the half-plane $`\mathop{\mathrm{Re}} s\gt 1/2`$.

*Imported input: the packet assumes it and does not prove it.*

**Theorem OA** (\[OA, Theorem 1.1\])

> Every finite-order Hecke $`L`$\-function over $`\mathbb{Q}(\sqrt{-3})`$, and every Dirichlet $`L`$\-function, has no zero in $`\mathop{\mathrm{Re}} s\gt 7/8`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 2 examples, 3 lemmas, 5 remarks.</sub>

### common_discriminant_research

**Common fundamental discriminants from three independent elliptic points and nonabelian unramified towers** — [`common_discriminant.tex`](packages/number-theory/common_discriminant_research/common_discriminant.tex)

Package notes: [`README.md`](packages/number-theory/common_discriminant_research/README.md).

**Theorem** (Main construction) · `thm:main`

> Assume Input 1. For a positive proportion of the integers $`n\ge1`$, with $`u=2+Mn`$, the following hold.
>
> **(i)** $`D(u)\lt 0`$ is squarefree, $`D(u)\equiv1\pmod8`$, and is a fundamental discriminant. The curve $`E_u`$ is globally minimal and semistable, has conductor $`|D|`$, every finite local Tamagawa number equal to one, and $`E_u(\mathbb Q)_{\rm tors}=0`$. The three points
>
> ```math
> P_1=(1,q-1/2),\quad P_2=(-1,q+1/2),\quad P_3=(t,q+t/2-1)
> ```
>
> are independent even modulo $`2E_u(\mathbb Q)`$.
>
> **(ii)** $`F_u`$ is a cubic field of signature $`(1,1)`$ with $`\mathop{\mathrm{disc}}(F_u)=D`$, Galois closure $`L_u`$ of group $`S_3`$, and $`\dim_{\mathbb F_2}\mathop{\mathrm{Cl}}(F_u)[2]\ge2`$.
>
> **(iii)** There are at least three pairwise nonisomorphic quartic $`S_4`$\-fields of signature $`(2,1)`$, discriminant $`D`$, and cubic resolvent $`F_u`$.
>
> **(iv)** There is an everywhere-unramified Galois extension $`N/K_u`$ with
>
> ```math
> \mathop{\mathrm{Gal}}(N/K_u)\simeq (C_2)^4\rtimes C_3,
> ```
>
> where the action is the direct sum of two copies of the unique irreducible two-dimensional $`\mathbb F_2[C_3]`$\-module. In particular $`[N:K_u]=48`$. The cyclic cubic extension $`L_u/K_u`$ is unramified, so $`3\mid\#\mathop{\mathrm{Cl}}(K_u)`$.
>
> Writing $`A=432\cdot1024^2`$, the number of distinct discriminants supplied by this progression with $`|D|\le X`$ is
>
> ```math
> c_M\,(A M^8)^{-1/8}X^{1/8}+o(X^{1/8}),\qquad
>  c_M=\prod_p\left(1-\frac{\rho_{D(2+M\cdot)}(p^2)}{p^2}\right)\gt 0.
> ```

*Proof uses an imported input. Lemmas and proposition prove it; sole nonclassical input is imported OpenAI family 020 squarefree-values theorem.*

**Corollary** (Infinite towers and arbitrarily large central part) · `cor:tower`

> For every fixed integer $`s\ge0`$ there is a fixed progression contained in $`u\equiv2\pmod M`$ on which a positive proportion of parameters meet Theorem \[thm:main\], and in addition $`\dim_{\mathbb F_2}\mathop{\mathrm{Cl}}(K_u)[2]\ge s`$. On that progression $`K_u`$ has an everywhere-unramified Galois extension with group
>
> ```math
> (C_2)^s\times\bigl((C_2)^4\rtimes C_3\bigr).
> ```
>
> For $`s\ge5`$ the $`2`$\-class field tower of $`K_u`$ is infinite. Each fixed progression again supplies $`\gg_s X^{1/8}`$ distinct discriminants up to absolute value $`X`$. In particular, a single explicit progression forcing the infinite tower is $`u\equiv2\pmod{M\,D(2)^2}`$.

**Corollary** (Simultaneous blocks) · `cor:blocks`

> For every fixed $`r\ge1`$ there is a positive integer $`M_r`$ divisible by $`M D(2)^2`$ such that a positive proportion of $`n\ge1`$ give $`r`$ successive parameters $`2+M_r(n+j)`$, $`0\le j\lt r`$, all satisfying the conclusions of Theorem \[thm:main\] and having infinite $`2`$\-class towers. Their discriminants are distinct.

**Proposition** (General simultaneous extension lemma) · `prop:group`

> Suppose a complex cubic $`S_3`$\-field $`F`$ has odd squarefree discriminant $`D`$ prime to 3, and let $`r\le\dim_{\mathbb F_2}\mathop{\mathrm{Cl}}(F)[2]`$. Then the imaginary quadratic field $`K=\mathbb Q(\sqrt D)`$ has an everywhere-unramified Galois extension with group $`(C_2)^{2r}\rtimes C_3`$, with $`r`$ copies of the irreducible two-dimensional action. There are at least $`2^r-1`$ pairwise nonisomorphic quartic $`S_4`$\-fields of discriminant $`D`$ with cubic resolvent $`F`$.

<sub>Also in `common_discriminant.tex`, not listed: 6 lemmas, 1 remark.</sub>

### common_divisor_exponents

**The three-to-four transition for common divisor exponents — Exact dimensions of intersections of Poisson–Dirichlet subsum sets, and arithmetic limit theorems** — [`paper.tex`](packages/number-theory/common_divisor_exponents/paper.tex)

Package notes: [`README.md`](packages/number-theory/common_divisor_exponents/README.md).

**Theorem** (Mixed-parameter intersection law) · `thm:mixed`

> For fixed $`k\ge2`$, almost surely the following hold.
>
> **1\.** If $`D\gt 0`$, then $`\dim_{\mathrm H} J=D`$, and for every $`a\in(0,1)`$,
>
> ```math
> \dim_{\mathrm H}(J\cap(0,a))=\dim_{\mathrm H}(J\cap(1-a,1))=D.
> ```
>
> **2\.** If $`D\lt 0`$, then $`J=\lbrace 0,1\rbrace`$. If $`D=0`$, then $`\dim_{\mathrm H} J=0`$; whether there are additional common points at the critical boundary is not settled here.
>
> **3\.** For every compact interval $`I\subset(0,1)`$ and every $`\eta\gt 0`$, for all sufficiently small $`\varepsilon`$ (depending on the realization, $`I`$ and $`\eta`$),
>
> ```math
> M_\varepsilon(\mathbf K;I)\le \varepsilon^{-\max(D,0)-\eta}.
> ```
>
> If $`D\lt 0`$, the stronger conclusion $`M_\varepsilon(\mathbf K;I)=0`$ holds for all sufficiently small $`\varepsilon`$.

**Corollary** (The sharp threshold at parameter one) · `cor:one`

> For independent $`\mathop{\mathrm{PD}}(1)`$ partitions,
>
> ```math
> \boxed{\quad \dim_{\mathrm H} J=\max\lbrace 1-k(1-\log2),0\rbrace .\quad}
> ```
>
> The values for $`k=1,2,3`$ are $`\log2`$, $`2\log2-1`$, and $`3\log2-2`$, respectively. If $`k\ge4`$, $`J=\lbrace 0,1\rbrace`$ almost surely. For $`k=2,3`$, the common exponents accumulate at both endpoints in a set of the stated positive Hausdorff dimension.

**Theorem** (Macroscopic abundance and exclusion) · `thm:arith`

> Under the indicated arithmetic inputs:
>
> **1\.** For $`k=2,3`$, for every $`a\in(0,1)`$ and $`0\lt \eta\lt D_k`$,
>
> ```math
> \lim_{\varepsilon\downarrow0}\liminf_{X\to\infty}
>  \mathbb P\left(M_\varepsilon(\mathbf K_X;[0,a])\ge
>            \left\lceil\varepsilon^{-D_k+\eta}\right\rceil\right)=1.
> ```
>
> In addition, the interval can be kept away from zero at arbitrarily high limiting probability: for every $`\gamma\gt 0`$ there is a fixed $`\delta\in(0,a)`$ such that the liminf in \[eq:abundance\], with $`[\delta,a]`$ in place of $`[0,a]`$, is at least $`1-\gamma`$.
>
> **2\.** For $`k=2,3`$, any fixed compact $`I\subset(0,1)`$ and any $`\eta\gt 0`$ satisfy
>
> ```math
> \lim_{\varepsilon\downarrow0}\limsup_{X\to\infty}
>  \mathbb P\left(M_\varepsilon(\mathbf K_X;I)\ge
>           \left\lceil\varepsilon^{-D_k-\eta}\right\rceil\right)=0.
> ```
>
> **3\.** If $`k\ge4`$, then for every compact $`I\subset(0,1)`$ and *every* deterministic sequence $`\varepsilon_X\gt 0`$ tending to zero,
>
> ```math
> \boxed{\quad \lim_{X\to\infty}\mathbb P(M_{\varepsilon_X}(\mathbf K_X;I)\gt 0)=0.\quad}
> ```
>
> Equivalently, with probability tending to one there is no $`t\in I`$ and no tuple of divisors $`d_i\mid m_i`$ satisfying $`m_i^{t-\varepsilon_X}\le d_i\le m_i^{t+\varepsilon_X}`$ simultaneously for all $`i`$.
>
> In the marked consecutive case all applicable conclusions hold conditional on every prescribed pair of residues. In (1) there also exists a deterministic tolerance $`\varepsilon_X\downarrow0`$, possibly arbitrarily slowly, for which the unconditional or conditional probability in \[eq:abundance\] tends to one along the single limit $`X\to\infty`$.

**Corollary** (Consecutive integers of either Liouville sign) · `cor:sign`

> For every $`a\in(0,1)`$ and $`0\lt \eta\lt 2\log2-1`$, there is a deterministic $`\varepsilon_X\downarrow0`$ such that, for a density tending to one within each of the four classes of $`(\lambda(n),\lambda(n+1))`$, the two divisor sets of $`n,n+1`$ admit at least $`\lceil\varepsilon_X^{-2\log2+1+\eta}\rceil`$ separated common approximate exponents in $`[0,a]`$. The tolerance can be chosen common to all four classes. Here density within a class means the ratio of the number satisfying the property to the number in that class up to $`X`$; $`\lambda(m)=(-1)^{\Omega(m)}`$.

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

### consequences_package

**The congruent number problem after the low-corank Birch–Swinnerton-Dyer theorems** — [`congruent_numbers.tex`](packages/number-theory/consequences_package/congruent_numbers.tex)

**Queneau numbers, perfect shuffles, cyclic numbers and all-one polynomials: four infinitude statements from Artin's conjecture** — [`primitive_root_notes.tex`](packages/number-theory/consequences_package/primitive_root_notes.tex)

Package notes: [`README.md`](packages/number-theory/consequences_package/README.md).

#### `congruent_numbers.tex`

**Theorem** (Density) · `thm:density`

> Assume Input G.
>
> **(i)** Among the squarefree $`n\le X`$ with $`n\equiv1,2,3\pmod 8`$, the proportion with $`r(E_n)=0`$ tends to $`1`$. Hence $`100\%`$ of them are not congruent.
>
> **(ii)** Among the squarefree $`n\le X`$ with $`n\equiv5,6,7\pmod 8`$, the proportion with $`a(E_n)=r(E_n)=1`$ tends to $`1`$. Hence $`100\%`$ of them are congruent.
>
> **(iii)** The set of congruent numbers has natural density $`1/2`$ in the positive integers:
>
> ```math
> \lim_{X\to\infty}\frac{\#\lbrace m\le X: m\text{ congruent}\rbrace }{X}=\frac12 .
> ```

**Theorem** (Descent criterion) · `thm:descent`

> Assume Inputs F and B. Let $`n`$ be squarefree.
>
> **(i)** If $`M_n`$ is nonsingular, then $`n`$ is not congruent, $`L(E_n,1)\ne0`$, and $`\mathrm{Sha}(E_n/\mathbb{Q})`$ is finite of odd order.
>
> **(ii)** If $`M_n`$ has corank $`1`$, then $`n`$ is congruent, $`r(E_n)=a(E_n)=1`$, $`n\equiv5,6,7\pmod8`$, and $`\mathrm{Sha}(E_n/\mathbb{Q})`$ is finite of odd order. If $`P`$ generates $`E_n(\mathbb{Q})`$ modulo torsion, then
>
> ```math
> L'(E_n,1)=\frac{\varpi}{\kappa\sqrt n}\,4^{t}\,H(P)\,\#\mathrm{Sha}(E_n/\mathbb{Q}),\qquad
> \kappa=4\ (n\text{ odd}),\quad \kappa=2\ (n\text{ even}).
> ```

**Theorem** (Exact order of $`\mathrm{Sha}`$ in analytic rank zero) · `thm:sha`

> Assume Input B. Let $`n`$ be squarefree with $`\tau_n\neq0`$. Then
>
> ```math
> \#\mathrm{Sha}(E_n/\mathbb{Q})=\Bigl(\frac{\tau_n}{2^{t}}\Bigr)^2 .
> ```

**Theorem** (Tunnell's criterion with one primary part) · `thm:converse`

> Assume Input C. Let $`n`$ be squarefree with $`\tau_n=0`$. If $`\mathrm{Sha}(E_n/\mathbb{Q})[p^\infty]`$ is finite for at least one prime $`p`$, then $`n`$ is congruent. Equivalently, if $`\tau_n=0`$ and $`n`$ is not congruent, then $`\mathrm{Sha}(E_n/\mathbb{Q})`$ contains a copy of $`(\mathbb{Q}_p/\mathbb{Z}_p)^2`$ for every prime $`p`$.

**Corollary** (A congruence for ternary representation numbers) · `cor:ternary`

> Assume Inputs F and B. For every squarefree $`n`$:
>
> **(i)** $`2^{t}`$ divides $`\tau_n`$;
>
> **(ii)** $`\tau_n/2^{t}`$ is odd if and only if $`M_n`$ is nonsingular;
>
> **(iii)** if $`\tau_n\ne0`$, then $`2^{\,t+s(n)/2}`$ divides $`\tau_n`$.

<sub>Also in `congruent_numbers.tex`, not listed: 1 input b, 1 input c, 1 input f, 1 input g, 3 lemmas, 2 remarks.</sub>

#### `primitive_root_notes.tex`

**Theorem** · `thm:queneau`

> Assume Input A. For all large $`x`$ there are at least $`c\,x/(\log x)^2`$ Queneau numbers in $`(x,2x]`$, with an absolute constant $`c\gt 0`$. In particular there are infinitely many.

**Theorem** · `thm:shuffle`

> Assume Input A. There are infinitely many deck sizes $`2m`$ for which the in-shuffle permutes all $`2m`$ cards in a single cycle, and infinitely many for which the out-shuffle has order $`2m-2`$, the largest value its order $`\mathop{\mathrm{ord}}_{2m-1}(2)`$ can take, and permutes the $`2m-2`$ interior cards in a single cycle. In each case the number of such sizes in $`(x,2x)`$ is at least $`c\,x/(\log x)^2`$ for large $`x`$.

**Theorem** · `thm:cyclic`

> Assume Input A. If $`b\ge2`$ is not a perfect square, then $`1/p`$ has period exactly $`p-1`$ in base $`b`$ for infinitely many primes $`p`$, and $`C_{b,p}`$ is cyclic for these $`p`$. In particular there are infinitely many cyclic numbers in base $`10`$; the equivalent question about full-period primes goes back to Gauss. If $`b`$ is a perfect square there are none with $`p\ge3`$.

**Theorem** · `thm:aop`

> Assume Input A. Let $`q`$ be a prime power that is not a perfect square. Then $`1+x+\dots+x^{p-1}`$ is irreducible over $`\mathbb{F}_q`$ for infinitely many primes $`p`$. Consequently $`\mathbb{F}_{q^{\,p-1}}`$ has a type I optimal normal basis over $`\mathbb{F}_q`$ for infinitely many $`p`$; for $`q=2`$ these give infinitely many extension degrees $`p-1`$ of $`\mathbb{F}_2`$.

<sub>Also in `primitive_root_notes.tex`, not listed: 1 input a, 1 lemma, 1 remark.</sub>

### cubic_class_number_clusters

**Arbitrary class-number contrasts in clusters of almost identical totally real cubic fields — Explicit fundamental units, disjoint ramification, and a smooth full-support joint law** — [`paper.tex`](packages/number-theory/cubic_class_number_clusters/paper.tex)

Package notes: [`README.md`](packages/number-theory/cubic_class_number_clusters/README.md).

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
> converges in distribution to a law having a $`C^\infty`$, strictly positive density at every point of $`(0,\infty)^r`$. The law is described explicitly as a convergent random Euler product in Theorem \[thm:law\].
>
> In particular for any $`\lambda_1,\ldots,\lambda_r\gt 0`$ and $`\epsilon\gt 0`$, the set of $`t\in\mathcal T`$ such that every coordinate in \[eq:normalized\] differs from $`\lambda_i`$ by less than $`\epsilon`$ has positive natural density. One can prescribe any relative class-number ordering, or approximate any vector of positive ratios $`h_{t+b_i}/h_{t+b_1}`$ ($`i\geq2`$), with positive lower density, while the discriminant ratios tend to one and regulator differences tend to zero.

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

> Under Inputs S and Z, the vectors $`(\log\kappa_{K_{t+b_i}})_i`$ for uniform $`t\in\mathcal T\cap[1,X]`$ converge weakly to $`Z=\sum_p Z_p`$. The normalized class-number vector \[eq:normalized\] converges weakly to $`\mathcal L=(e^{Z_i})_i`$.

**Theorem** (Full-support smooth law) · `thm:smooth`

> The distribution of $`Z`$ has a bounded $`C^\infty`$ density on $`\mathbb R^r`$ that is strictly positive everywhere. Consequently the law of $`\mathcal L`$ has a strictly positive $`C^\infty`$ density on $`(0,\infty)^r`$.

<sub>Also in `paper.tex`, not listed: 6 lemmas.</sub>

### diophantine_geometry

**Diophantine undecidability on smooth, everywhere locally soluble hypersurfaces — Point-preserving degree-eight and degree-five normal forms** — [`paper.tex`](packages/number-theory/diophantine_geometry/paper.tex)

Package notes: [`README.md`](packages/number-theory/diophantine_geometry/README.md).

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

> Assume the rational Hilbert's tenth problem result and its Turing-degree assertion from family 004 \[h10\]. Then rational-point existence on the promised class in Theorem \[thm:rational\] is undecidable and has Turing degree $`0'`$ (in the sense that an oracle on promised inputs suffices to decide the halting problem, and the halting oracle suffices to answer rational-point queries). In particular, there is no decision algorithm for distinguishing successes of the Hasse principle from counterexamples among these everywhere locally soluble affine hypersurfaces.

**Corollary** (Smooth complete intersections of quadrics) · `cor:ci`

> The rational undecidability conclusion also holds for smooth geometrically integral affine complete intersections given by equations of degree at most two, with Euclidean real locus and integral points at every finite prime.

**Corollary** (No recursive least-point height bound) · `cor:height`

> Under the input of Corollary \[cor:h10\], no total computable function of the length of the defining integral equation bounds the height of a smallest rational point for every soluble instance in the class. Here the height of an affine tuple is the maximum of the absolute numerators and positive denominators of its reduced rational coordinates.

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

> Even in some fixed dimension, there is no algorithm deciding whether a smooth rational degree-five affine hypersurface of the form \[eq:G\] has an integer point, despite having points over every $`\mathbb Z_p`$ and Euclidean real locus, and despite the whole integral model being smooth over $`\mathbb Z`$. The same holds for nonnegative integer points.

**Theorem** (Cardinality universality) · `thm:card`

> Assume the single-fold theorem of family 242. There is a fixed-dimensional, computably indexed family $`\mathcal W_e`$ of hypersurfaces of the form \[eq:G\] such that
>
> ```math
> \#\mathcal W_e(\mathbb N)=\#W_e,
> ```
>
> where $`W_e\subseteq\mathbb N`$ is the $`e`$\-th computably enumerable set. The equality includes zero, finite positive values and countable infinity. All models satisfy the geometric and local properties in Theorem \[thm:integral\].

**Corollary** (Finite natural-point sets, exact counting, and known points) · `cor:finiteN`

> Under the same input, in fixed dimension in the class of Theorem \[thm:integral\]:
>
> **(a)** Existence of a nonnegative integral point is undecidable under the promise of at most one such point.
>
> **(b)** The number of nonnegative integral points cannot be computed even under a promise that it is one or two.
>
> **(c)** Given one explicitly known point and a promise that the nonnegative integral point set is finite, deciding whether there is a second point is undecidable.

**Corollary** (Finite integer-point promise) · `cor:finiteZ`

> Under the same input, deciding existence of an integer point in the class of Theorem \[thm:integral\] remains undecidable when the integer-point set is promised finite, in fixed dimension. Even with a known integer point and a promise of finitely many integer points, deciding whether another exists is undecidable.

**Corollary** (The finiteness decision problem) · `cor:fin`

> Under the single-fold input, the natural-point and integer-point finiteness decision problems in these fixed-dimensional classes are $`\Sigma^0_2`$\-complete, with hardness witnessed by computable reductions whose outputs always satisfy the geometric and local promises.

<sub>Also in `paper.tex`, not listed: 5 lemmas, 2 remarks.</sub>

### diophantine_universality_smooth_quartics

**Diophantine Universality on Smooth Quartics Finite integral-point undecidability beyond local and Brauer–Manin obstructions** — [`paper.tex`](packages/number-theory/diophantine_universality_smooth_quartics/paper.tex)

Package notes: [`README.md`](packages/number-theory/diophantine_universality_smooth_quartics/README.md).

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

> There is a fixed ambient dimension $`d`$ in which no algorithm decides whether an integer polynomial of degree at most four has a zero in $`\mathbb Z^d`$, even on inputs promised to have the properties (1)–(2) of Theorem \[thm:compiler\] and finitely many integer zeros. In a possibly different fixed dimension, the corresponding problem over $`\mathbb N`$ is undecidable under the promise of at most one nonnegative integral zero and the same geometric and local conditions.

*Proof uses an imported input. Proved from compiler plus imported single-fold Diophantine theorem (OpenAI family 242); "This proves Theorem undec".*

**Theorem** (Universality) · `thm:universality`

> For every computably enumerable relation $`E\subseteq\mathbb N^2`$, there are fixed quartics and computable families of specializations satisfying Theorem \[thm:compiler\]\(1)–(2), such that nonnegative integral points of the first family are in computable bijection with $`E_a=\lbrace n:(a,n)\in E\rbrace`$, while integer points of the second map onto $`E_a`$ with finite nonempty fibers. In particular:
>
> **1\.** Existence, exact nonnegative counting, and computation of a height bound for a point are not computable even on the respective finite/unique-point promise classes.
>
> **2\.** For a universal c.e. relation, the index problem of finiteness of the integral-point set is $`\Sigma^0_2`$\-complete, and infinitude is $`\Pi^0_2`$\-complete, in both versions. These assertions concern a computable family, not the complexity of recognizing the geometric promises themselves.

*Proof uses an imported input. Proved from compiler plus imported single-fold theorem (OpenAI family 242) in realizing-sections subsection.*

**Proposition** (Domain, factoriality, units and rationality) · `prop:factorial`

> The hypersurface \[eq:suspension\] is geometrically integral and rational over $`\mathbb Q(i)`$. Its coordinate ring over $`\overline{\mathbb Q}`$ is factorial, its units are constants, and its geometric Picard group is zero.

**Proposition** (Simply connectedness) · `prop:pi1`

> The complex manifold of \[eq:suspension\] is simply connected. In particular its geometric étale fundamental group is trivial.

**Proposition** (Constant Brauer group and finite descent) · `prop:brauer`

> For the smooth $`\mathbb Q`$\-variety $`X`$ in Theorem \[thm:compiler\], the pullback $`\mathop{\mathrm{Br}}(\mathbb Q)\to\mathop{\mathrm{Br}}(X)`$ is an isomorphism. Every integral adele survives the Brauer–Manin and usual finite-étale Brauer–Manin tests on $`X`$.

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

### distinguishing_primes_and_binary_automata

**When two number fields disagree at the fewest primes** — [`arithmetic/distinguishing_primes.tex`](packages/number-theory/distinguishing_primes_and_binary_automata/arithmetic/distinguishing_primes.tex)

**Exponential two-way state complexity on a binary cycle with one branching transition** — [`binary/binary_liveness.tex`](packages/number-theory/distinguishing_primes_and_binary_automata/binary/binary_liveness.tex)

Package notes: [`README.md`](packages/number-theory/distinguishing_primes_and_binary_automata/README.md).

#### `arithmetic/distinguishing_primes.tex`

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
> The repository theorem supplies the stated zero hypothesis whenever each of $`K`$ and $`L`$ is totally real or CM. Their Galois closures may be different. In particular, the degree-one prime counts of the good primes below \[eff:prime-cutoff\] determine whether the two Dedekind zeta functions coincide.

*Proof uses an imported input. Proved in effective-part.tex assuming RH for Dedekind zeta of factors of tensor products; for totally real/CM taken from AxiomMath ERH repository.*

#### `binary/binary_liveness.tex`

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

### divisor_phase_transition

**A singular-to-absolutely-continuous transition for logarithmic divisors of consecutive integers** — [`divisor_phase_transition.tex`](packages/number-theory/divisor_phase_transition/divisor_phase_transition.tex)

Package notes: [`README.md`](packages/number-theory/divisor_phase_transition/README.md).

**Theorem** (Arithmetic and geometric transition) · `thm:main`

> Assume the mixed-decorrelation input stated in Section \[sec:input\]. Let $`N_X`$ be uniformly distributed on $`\lbrace 2,\ldots,\lfloor X\rfloor\rbrace`$. As $`X\to\infty`$, jointly,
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
> For $`i=1,2`$ the limit as $`X\to\infty`$ exists for all sufficiently small fixed $`\epsilon\gt 0`$ (depending on $`t`$). Under the input of Theorem \[thm:main\],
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

> Under \[eq:input\],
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

### divisor_ratio_phase_transition

**A sharp density-integrability transition for divisor ratios of prime predecessors** — [`paper.tex`](packages/number-theory/divisor_ratio_phase_transition/paper.tex)

Package notes: [`README.md`](packages/number-theory/divisor_ratio_phase_transition/README.md).

**Theorem** (Main arithmetic result) · `thm:main`

> Assume the prime-predecessor $`\mathrm{PD}(1)`$ theorem of \[openai\]. Then, as $`X\to\infty`$,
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
> For this finite distribution the full conclusions of Theorem \[thm:random\] apply. In particular it has an $`L^2`$ density almost surely if and only if $`\sum_a w_a^2\lt e^{-1}`$.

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

### divisor_relation_laws

**A relation spectrum and a random fractal limit for divisors of prime predecessors — Consequences of the Poisson–Dirichlet law for $`p-1`$** — [`paper.tex`](packages/number-theory/divisor_relation_laws/paper.tex)

Package notes: [`README.md`](packages/number-theory/divisor_relation_laws/README.md).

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
> An integral formula for $`C_A`$ is given in Section \[sec:annealed\].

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

### effective_fields_undecidable_lattices

**Effective Fields with Undecidable Intermediate-Field Lattice Realization — A fixed totally real base, effective Northcott property, and halting-complete witness bounds** — [`paper.tex`](packages/number-theory/effective_fields_undecidable_lattices/paper.tex)

Package notes: [`README.md`](packages/number-theory/effective_fields_undecidable_lattices/README.md).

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

### elliptic_lifting

**Universal rational-point lifting through smooth octic hypersurfaces — Undecidability despite trivial real topology and surjective local projections** — [`paper.tex`](packages/number-theory/elliptic_lifting/paper.tex)

Package notes: [`README.md`](packages/number-theory/elliptic_lifting/README.md).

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

> Under H, deciding whether $`X(\mathbb Q)`$ is nonempty is undecidable on the promised class in Theorem \[thm:lift\], even if the input includes the coordinate projection and the construction data. On the computably indexed output family the problem has Turing degree $`0'`$. The same holds for smooth geometrically integral affine complete intersections presented by quadratic equations and satisfying the corresponding real and local properties.

**Corollary** (Fixed-dimensional finite integral points) · `cor:int`

> Under S there exists one fixed ambient dimension in which integral-point existence for smooth geometrically integral octic affine hypersurfaces, with all the geometric and local properties of Theorem \[thm:lift\], is many-one complete for computably enumerable sets, even under the promise that $`X(\mathbb Z)`$ is finite. In a possibly different fixed dimension, nonnegative-integral-point existence is many-one complete even under the promise that $`X(\mathbb N)`$ has at most one point. Both versions hold for smooth complete intersections of quadrics as well.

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

### finite_integral_points_noncomputable

**Finite Integral Point Sets of Noncomputable Size — A smooth geometrically rational family with weak approximation and local integral sections** — [`paper.tex`](packages/number-theory/finite_integral_points_noncomputable/paper.tex)

Package notes: [`README.md`](packages/number-theory/finite_integral_points_noncomputable/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Single-fold representation, imported) `thm:sf`.

**Theorem** (Universal finite-point compiler) · `thm:universal`

> Assume the single-fold Diophantine theorem of \[singlefold\]. For any partial computable function $`f:\mathbb N\rightharpoonup\mathbb N`$ there exist a fixed integer $`N_0`$ and a closed affine scheme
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

> There is a family as in Theorem \[thm:universal\] for which $`\lbrace n:X_n(\mathbb Z)\ne\varnothing\rbrace`$ is many-one complete among recursively enumerable subsets of $`\mathbb N`$. Moreover neither of the functions
>
> ```math
> C(n)=\#X_n(\mathbb Z),\qquad
> H(n)=\max\bigl(\lbrace 0\rbrace \cup\lbrace \|P\|_\infty:P\in X_n(\mathbb Z)\rbrace \bigr)
> ```
>
> has a total computable majorant. In particular, there is no algorithm deciding the integral local-to-global implication on these promised inputs, no computable bound on the heights of solutions, and no computable bound on the finite cardinalities of the integral point sets, even for this one fixed family.

**Proposition** (Smoothness in all characteristics) · `prop:smooth`

> The family \[eq:family\] is smooth over $`\mathop{\mathrm{Spec}}\mathbb Z[a]`$ of relative dimension $`M+4=N_0-2`$.

**Proposition** (Geometric integrality and rationality) · `prop:rational`

> Every geometric fiber of $`\mathcal X\to\mathop{\mathrm{Spec}}\mathbb Z[a]`$ is integral and rational.

**Proposition** (Explicit local integral sections) · `prop:local`

> The family admits sections over $`\mathbb Z[1/2,a]`$ and $`\mathbb Z[1/3,a]`$, and every specialization admits integral points modulo every positive integer and over every $`\mathbb Z_p`$.

**Proposition** (Weak approximation for the envelope) · `prop:weak`

> For every integer $`n`$, the $`\mathbb Q`$\-variety $`X_{n,\mathbb Q}`$ defined by \[eq:family\] satisfies weak approximation.

**Proposition** (All integral points, without exceptions) · `prop:points`

> For each integer $`n`$ the set of integral points of \[eq:family\] is in bijection with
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

> Both $`C`$ and $`H`$ in Theorem \[thm:busy\] have Turing degree $`\mathbf{0}'`$. Moreover both have computable increasing approximations by finite boxes, but no computable convergence modulus.

**Corollary** (No complete effective finite-point enumerator) · `cor:enum`

> There is no algorithm which, given $`n`$, outputs the complete finite list of $`X_n(\mathbb Z)`$ and halts, even when supplied the promises and the two section formulas. Nor is there an algorithm deciding whether this finite set is empty, or computing its cardinality.

**Corollary** (A fixed uniform family of local–global counterexamples)

> The set $`\lbrace n:X_n(\mathbb Z)=\varnothing\rbrace`$ is co-recursively-enumerable complete. In each such case $`X_n`$ has points in $`\mathbb Z_p`$ for every prime and in $`\mathbb R`$, and its rational variety has weak approximation. In particular no effective criterion with recursively enumerable certificates for all and only these failures can exist.

Stated in the paper but not proved there:

**Theorem** (Single-fold representation, imported) · `thm:sf`

> For every recursively enumerable subset $`S\subseteq\mathbb N^k`$, there is an integer polynomial $`P(A_1,\ldots,A_k,W_1,\ldots,W_m)`$ such that for each $`a\in\mathbb N^k`$ the equation $`P(a,w)=0`$ has one solution $`w\in\mathbb N^m`$ if $`a\in S`$, and none otherwise.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 1 lemma, 2 remarks.</sub>

### frobenius_prime_certificates

**Polynomial-scale prime certificates for Frobenius identities — Exact conditional moments, arithmetic equivalence, and Galois-group tests after the totally real/CM extended Riemann hypothesis** — [`frobenius_moments.tex`](packages/number-theory/frobenius_prime_certificates/frobenius_moments.tex)

Package notes: [`README.md`](packages/number-theory/frobenius_prime_certificates/README.md).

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
> x\ge\max\left\lbrace 2,\bigl(44000\,\varphi(q)H_{2r}\mathcal L(P)^2\bigr)^2\right\rbrace
> ```
>
> there is a prime $`x\lt p\lt 2x`$, $`p\equiv a\pmod q`$, $`p\nmid Bq`$, at which $`P`$ is nonzero. In fact at least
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

> Under the input ERH, the whole matrix \[eq:gram\], and hence the space of all real polynomial identities of weighted degree at most $`r`$ on $`\pi^{-1}(a)`$, can be recovered from factor-degree data at primes in a single interval $`(x,2x)`$ and the residue class $`a`$, where one may take
>
> ```math
> x=\max\lbrace 2,(88000\,\varphi(q) H^*_{2r}(2d)^{2r})^2\rbrace ,\qquad
>  H_k^*=1+\lceil\log_2 q\rceil+(k+1)\lceil\log_2 B\rceil.
> ```
>
> For each fixed $`r`$ the computation is deterministic and polynomial in the dense input bit lengths and the numerical value of $`q`$. It requires no construction of the splitting field, its Galois group, or the tensor resolvents. For $`q=1`$ it is a deterministic polynomial-time algorithm in the ordinary bit model, on the stated field-class promise.

**Corollary** · `cor:arith`

> Let $`K=\mathbb Q[T]/(f)`$ and $`L=\mathbb Q[T]/(h)`$ for monic irreducible polynomials as above, of degrees $`n,m`$, and put $`B=2|\mathop{\mathrm{disc}} f\,\mathop{\mathrm{disc}} h|`$. If $`\zeta_K\ne\zeta_L`$, then in every dyadic interval $`(x,2x)`$ with
>
> ```math
> x\ge\max\lbrace 2,(88000(n+m)(n+m+\log B))^2\rbrace
> ```
>
> there is a prime $`p\nmid B`$ for which $`f`$ and $`h`$ have different numbers of roots modulo $`p`$. In particular a least such prime is $`O((n+m)^2(n+m+\log B)^2)`$ with an absolute, explicit implied constant. If the prime tests agree throughout one such interval, the two zeta functions are equal. The statement applies also to arithmetic equivalence of finite products of such fields, interpreting their zeta functions as products.

**Corollary** (Simultaneous relation lattice) · `cor:lattice`

> For a family of fields $`K_i=\mathbb Q[T]/(f_i)`$ satisfying the hypotheses (with irreducible $`f_i`$), the entire lattice
>
> ```math
> \mathcal R=\left\lbrace u\in\mathbb Z^m:\prod_{i=1}^m\zeta_{K_i}(s)^{u_i}=1\text{ identically}\right\rbrace
> ```
>
> is determined exactly by rational-prime root counts in one dyadic interval with $`q=1`$ and
>
> ```math
> x=\max\lbrace 2,(176000 d(d+\lceil\log_2 B\rceil))^2\rbrace .
> ```
>
> It has a deterministically computable integer basis in polynomial bit time in the dense inputs. The prime sampling bound is independent of the sizes of the coefficients of a relation. No common normal closure need be constructed.

**Corollary** (Prime-only transitivity test) · `cor:trans`

> For every fixed $`t\le d`$, the number of orbits on ordered distinct $`t`$\-tuples, and hence whether $`G_f`$ is $`t`$\-transitive, is determined exactly by prime root counts in $`(x,2x)`$, where
>
> ```math
> x=\max\lbrace 2,(88000 d^{t-1}(d+(t+1)\lceil\log_2 B\rceil))^2\rbrace ,\qquad q=1.
> ```
>
> Here $`B=2|\mathop{\mathrm{disc}} f|`$. For $`d\ge8`$, the choice $`t=6`$ decides whether $`G_f`$ is $`A_d`$ or $`S_d`$ (as opposed to any other subgroup). In the affirmative case the square test on $`\mathop{\mathrm{disc}} f`$ distinguishes $`A_d`$ from $`S_d`$.

<sub>Also in `frobenius_moments.tex`, not listed: 6 lemmas, 1 remark.</sub>

### generic_information_law

**Optimal Generic Information from Discrete Logarithms — A Poisson–Dirichlet law at random primes** — [`generic_information_law.tex`](packages/number-theory/generic_information_law/generic_information_law.tex)

Package notes: [`README.md`](packages/number-theory/generic_information_law/README.md).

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
>  F(t)=\sum_{j\ge1}V_j\mathbf 1_{\lbrace V_j\le2t\rbrace },
>  \quad(V_j)\sim\mathop{\mathrm{PD}}(1),
> ```
>
> as random elements of $`L^1([0,1/2])`$. For any fixed $`0\lt t_1\lt \cdots\lt t_m\lt 1/2`$, the corresponding vectors of values converge in distribution, and all their joint moments converge. In particular,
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

> For each $`0\lt t\lt 1/2`$,
>
> ```math
> F(t)\in(0,1-2t)\cup\lbrace 1\rbrace \quad\text{almost surely},
>  \qquad
>  \mathbb P(F(t)=1)=\rho\!\left(\frac1{2t}\right),
> ```
>
> where $`\rho`$ is the Dickman function. For $`1/4\le t\lt 1/2`$, the full probability law is
>
> ```math
> \mathcal L(F(t))(dr)=
>  \frac{\mathbf 1_{\lbrace 0\lt r\lt 1-2t\rbrace }}{1-r}\,dr
>  +\bigl(1+\log(2t)\bigr)\delta_1(dr).
> ```

*Proof uses an imported input. Law of F(t) comes from accepted OpenAI prime-predecessor PD(1) theorem (limit statements); deterministic part proved.*

**Corollary** (Exact full-recovery density) · `cor:recoverydensity`

> Fix $`0\lt t\lt 1/2`$. The asymptotic proportion of primes $`p`$ for which a deterministic generic algorithm recovers every exponent in the full group of order $`p-1`$, for every encoding, using at most $`\left\lfloor (p-1)^t\right\rfloor`$ queries, is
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

> Let $`Y\ge1`$, $`a=D_N(Y)`$, $`b=N/a\gt 1`$, and $`r=P^-(b)`$, the least prime divisor of $`b`$. Suppose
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

> Under the hypotheses of Theorem \[thm:sim\],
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
>  \qquad0\lt m\lt 1-a.
> ```
>
> Only $`k`$ with $`ka\lt 1-m`$ contribute, so the sum is finite.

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

### injective_polynomial_research

**Polynomial injections with undecidable images — Single-fold universality, efficient inversion off powers, and noncomputable inverse growth** — [`paper.tex`](packages/number-theory/injective_polynomial_research/paper.tex)

Package notes: [`README.md`](packages/number-theory/injective_polynomial_research/README.md).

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

> For each fixed integer $`r\ge2`$, replace \[eq:P\] by $`P_r=u^r+v`$. All conclusions of Theorem \[thm:main\] hold with squares replaced by $`r`$th powers, degree at most $`r(m+9)`$, and $`U=\lfloor X^{1/r}\rfloor`$ in the counting bound. In particular, for any fixed $`\epsilon\gt 0`$ there is a polynomial injection with c.e.-complete image having $`O(X^\epsilon)`$ values at most $`X`$.

**Theorem** (Cubic universal line-trace embedding) · `thm:cubic`

> For every c.e. $`S\subseteq\mathbb N`$, assuming (SF), there exist fixed $`m,\ell\ge1`$ and an injective polynomial map
>
> ```math
> G:\mathbb N^{m+1}\longrightarrow\mathbb Z^{1+\ell+\ell m}
> ```
>
> of total degree at most three such that $`G`$ has the exact trace $`\lbrace (a,0,\ldots,0):a\in S\rbrace`$ on the nonnegative first-coordinate axis. Membership and inversion away from that axis are polynomial-time in the full binary query length. Its image has the same Turing degree as $`S`$.

**Corollary** (Nonnegative vector outputs) · `cor:nat`

> A similar line-trace theorem with codomain $`\mathbb N^{m+2}`$ and degree at most five holds, using $`G_+(a,w)=(a,F(a,w),F(a,w)w_1,\ldots,F(a,w)w_m)`$.

**Proposition** (Exact degree of the inverse modulus) · `prop:degree`

> For the polynomial constructed for $`S`$ in Theorem \[thm:main\], $`H_P\equiv_T S`$ (the same statement holds for $`P_r`$).

**Theorem** (Eventual Busy-Beaver growth) · `thm:bb`

> Assume (SF). There exists a fixed injective integer polynomial $`P:\mathbb N^d\to\mathbb N`$ satisfying Theorem \[thm:main\], with c.e.-complete image and with the following property:
>
> ```math
> \forall g:\mathbb N\to\mathbb N\text{ total computable},\quad
>  \exists X_0\ \forall X\ge X_0,\qquad H_P(X)\gt g(X).
> ```
>
> The same property can be arranged for every fixed $`P_r`$ in Corollary \[cor:power\], using the same underlying $`F`$.

**Corollary** (No effective discrete properness) · `cor:proper`

> For the polynomial in Theorem \[thm:bb\], there is no total computable $`b`$ such that $`P(z)\le X`$ implies $`\|z\|_\infty\le b(X)`$. In fact no total computable $`b`$ bounds this height for all sufficiently large $`X`$.

**Theorem** (Equivalence with the single-fold theorem) · `thm:equiv`

> Over ordinary classical computability and elementary polynomial arithmetic, the following assertions are equivalent:
>
> **(a)** (SF), in every positive arity.
>
> **(b)** For every c.e. $`S\subseteq\mathbb N`$, there exists an injective integer polynomial $`P:\mathbb N^d\to\mathbb N`$ with $`a^2\in\mathop{\mathrm{im}} P\iff a\in S`$.
>
> **(c)** The full assertion of Theorem \[thm:main\], for every c.e. $`S\subseteq\mathbb N`$.

**Corollary** (Completeness of range counting)

> For each fixed $`P`$ from Theorem \[thm:main\], the counting function $`N_P(X)=\#\lbrace z:P(z)\le X\rbrace`$ has the same Turing degree as $`S`$. In particular it can be noncomputable despite its finite values and explicit sublinear upper bound.

**Corollary** (Fixed-polynomial promise problem)

> For a fixed polynomial $`P`$ as in Theorem \[thm:bb\], the input-only-in-the-target problem of deciding whether $`P(z)=y`$ has a natural solution is c.e.-complete, even under the promise that $`y`$ is a square and that every target has at most one preimage. Its restriction to nonsquares is in deterministic polynomial time.

<sub>Also in `paper.tex`, not listed: 1 definition, 2 lemmas, 1 remark.</sub>

### local_global_undecidability

**Undecidable rational points on everywhere locally soluble smooth quadratic complete intersections** — [`paper.tex`](packages/number-theory/local_global_undecidability/paper.tex)

Package notes: [`README.md`](packages/number-theory/local_global_undecidability/README.md).

**Theorem** (Uniform smooth integral model) · `thm:main`

> There is an effective map from every integer polynomial $`f(X_1,\dots,X_n)`$ to a finite list of polynomials $`P_1,\dots,P_r\in\mathbb Z[Z_1,\dots,Z_N]`$ such that the closed subscheme
>
> ```math
> V_f=\mathop{\mathrm{Spec}}\mathbb Z[Z_1,\dots,Z_N]/(P_1,\dots,P_r)
> ```
>
> has the following properties:
>
> **(i)** The list is a regular sequence, and every $`P_i`$ has total degree at most two and coefficients in $`\lbrace -1,0,1\rbrace`$. Every equation involves at most three distinct variables. Optionally, every variable occurs in at most three equations as well.
>
> **(ii)** $`V_f\to\mathop{\mathrm{Spec}}\mathbb Z`$ is smooth of relative dimension $`n+3`$ and every geometric fiber is integral. In particular every reduction modulo a prime is smooth and geometrically integral.
>
> **(iii)** $`V_f(\mathbb R)\ne\varnothing`$ and $`V_f(\mathbb Z_p)\ne\varnothing`$ for every prime $`p`$. Moreover, $`V_f(\mathbb Z/m\mathbb Z)\ne\varnothing`$ for every positive integer $`m`$.
>
> **(iv)** $`V_f(\mathbb Q)\ne\varnothing`$ if and only if $`f`$ has a rational zero.
>
> **(v)** With sparse monomials, binary coefficients and binary exponents, and an explicitly listed set of input variables, the map can be implemented in time polynomial in the input encoding length.

**Corollary** · `cor:undec`

> Assuming (H), rational-point existence is undecidable on the simultaneous promise (i)–(iii) of Theorem \[thm:main\]. A $`0'`$ oracle solves the promised problem, and conversely any oracle solving the promised problem computes $`0'`$ with all queries inside the promise. The computably indexed set $`\lbrace f:V_f(\mathbb Q)\ne\varnothing\rbrace`$ has Turing degree $`0'`$.

**Corollary** (No effective height bound) · `cor:height`

> Assuming (H), no total computable function of the bit length of a presentation satisfying the promises of Theorem \[thm:main\] bounds the height of a smallest rational point on every member having a rational point. The statement also holds with the full presentation, rather than its length, as input.

**Corollary** (No complete effective negative certificate system) · `cor:cert`

> Assuming (H), there is no computably enumerable collection of pairs of valid presentations and finite certificates that is sound for absence of rational points on the promised class and complete for all its negative instances. In particular there is no uniform algorithmically checkable finite obstruction system that detects all local–global failures in this class.

**Theorem** · `thm:hyp`

> Assuming (H), rational-point existence has Turing degree $`0'`$ (with the same promise-oracle convention) even for single integral equations of total degree at most $`18`$ defining smooth geometrically integral affine hypersurfaces over $`\mathbb Q`$, with a real point and a nonsingular point modulo every prime, hence an integral $`p`$\-adic point for every prime.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 1 remark.</sub>

### marked_joint_pd_proof

**A marked joint Poisson–Dirichlet law for consecutive integers** — [`paper.tex`](packages/number-theory/marked_joint_pd_proof/paper.tex)

Package notes: [`README.md`](packages/number-theory/marked_joint_pd_proof/README.md).

**Theorem** (Marked joint Poisson–Dirichlet law) · `thm:main`

> For fixed integers $`r,s\ge2`$, sample $`n`$ uniformly from $`1,\ldots,\lfloor X\rfloor`$. Then, as $`X\to\infty`$,
>
> ```math
> \bigl(\mathbf L(n),\mathbf L(n+1),\Omega(n)\bmod r,
>                    \Omega(n+1)\bmod s\bigr)
>  \ \Longrightarrow\ \mathop{\mathrm{PD}}(1)\otimes\mathop{\mathrm{PD}}(1)\otimes\mathop{\mathrm{Unif}}_r\otimes\mathop{\mathrm{Unif}}_s.
> ```
>
> The two sequence coordinates have the $`\ell^1`$ topology; the two residues have the discrete topology. Thus all four limiting coordinates are independent. The conclusion assumes the analytic results identified in Section \[sec:inputs\].

*Proof uses an imported input. Assumes analytic results of Section inputs (Inputs A and B, OpenAI families); rest proved.*

**Corollary** (Congruence-refined Dickman law) · `cor:dickman`

> Let $`0\lt a,b\lt 1`$, $`i\in\mathbb Z/r\mathbb Z`$, and $`j\in\mathbb Z/s\mathbb Z`$. The ordinary natural density of the integers $`n\ge2`$ satisfying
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

> Fix $`h\ge1`$, $`r,s\ge2`$, $`\delta\gt 0`$, and $`k,l\ge0`$. With $`n`$ uniform on $`1,\ldots,N`$, let $`R_N=(\Omega(n)\bmod r,\Omega(n+h)\bmod s)`$. Then
>
> ```math
> \sup_{E,F}\big\|\mathcal L(C_N,R_N)-
>      \mathcal L(C_N)\otimes\mathop{\mathrm{Unif}}_r\otimes\mathop{\mathrm{Unif}}_s\big\|_{\mathrm{TV}}
>  \longrightarrow 0.
> ```
>
> Here the supremum is over the prime sets above, and total variation is half the sum of the absolute differences of the finite probabilities. In particular, for any such observation, the average conditional total-variation error of the two residues tends to zero. The theorem does not assert a relative error on observations of vanishing probability.

**Theorem** (Uniform marked correlation) · `thm:array`

> Fix $`h\ge1`$, $`\delta\gt 0`$, and roots of unity $`z_1,z_2`$ with at least one different from 1. Uniformly over all the prime weights in \[eq:array\],
>
> ```math
> \frac1N\sum_{n\le N} f_{1,N}(n)f_{2,N}(n+h)=o(1).
> ```
>
> No decay rate is asserted. The prime weights and prime sets may be selected afresh at each scale subject to \[eq:array\].

*Proof uses an imported input. Proved using the imported Input A (graph constants/estimates) of the OpenAI sources, accepted as correct.*

**Corollary** (Comparison and symmetry inside residue classes)

> For every pair $`i,j`$ as in Corollary \[cor:dickman\], the density of $`n`$ with $`P^+(n)\lt P^+(n+1)`$ and the indicated residues is $`1/(2rs)`$; the reverse comparison has the same density. More generally any continuity set in the two ranked partitions has conditional limiting probability equal to its independent $`\mathop{\mathrm{PD}}(1)`$ product probability, in every residue pair.

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

### mathematical_research_notes

**Infinitely many integral points on smooth quartics and orbit intersections with Veronese varieties** — [`sources/diophantine/integral_orbits.tex`](packages/number-theory/mathematical_research_notes/sources/diophantine/integral_orbits.tex)

**A degree-three threshold for connected correlations of stationary Gaussian squares** — [`sources/gaussian/stationary-cumulants.tex`](packages/number-theory/mathematical_research_notes/sources/gaussian/stationary-cumulants.tex)

**Which splitting laws are independent of Lucas ranks?** — [`sources/lucas/lucas.tex`](packages/number-theory/mathematical_research_notes/sources/lucas/lucas.tex)

**The exponent of many-color Ramsey multiplicity** — [`sources/ramsey/multiplicity.tex`](packages/number-theory/mathematical_research_notes/sources/ramsey/multiplicity.tex)

Package notes: [`README.md`](packages/number-theory/mathematical_research_notes/README.md).

#### `sources/diophantine/integral_orbits.tex`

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
> \big\lbrace t:\big|(\mathop{\mathrm{Aut}}(B_{\mathbb C})p)\cap L_tV\big|
>   =\infty\big\rbrace
>   \quad\text{is }\Pi^0_2\text{-complete}.
> ```
>
> The action here agrees with that of $`\mathop{\mathrm{Aut}}_{\mathbb Q}(B)`$. The same conclusion holds within $`E`$ for the fixed free abelian group of integral translations of its affine chart.

**Corollary** · `cor:open`

> For a fixed $`m`$ there is a one-parameter family $`U_t`$ of principal open subschemes of $`\mathbb A^m_\mathbb Z`$ such that the omitted hypersurface has degree four and has no real points. Every $`U_t`$ is smooth over $`\mathbb Z`$, and under the given open immersion $`U_t(\mathbb Q)=\mathbb Q^m`$ and $`U_t(\mathbb R)=\mathbb R^m`$. Nevertheless $`\lbrace t:|U_t(\mathbb Z)|=\infty\rbrace`$ is $`\Pi^0_2`$\-complete.

<sub>Also in `sources/diophantine/integral_orbits.tex`, not listed: 3 lemmas.</sub>

#### `sources/gaussian/stationary-cumulants.tex`

**Theorem** · `thm`

> For every $`m\ge3`$ there is a polynomial-time construction of $`N=N_m`$ sites with $`m\le N=O(m^2)`$, $`0=t_1\lt \cdots\lt t_N=D\lt 4N^2`$, and a stationary Gaussian covariance $`r_x(d)`$ depending affinely on $`m(m-1)`$ parameters $`0\le x_{ij}\le1`$. For an explicitly computable integer $`L\le ND`$ set $`a_m=16^{-N}4^{-L}`$. The following statements hold.
>
> **1\.** $`r_x(0)=1`$, $`r_x(d)=0`$ for $`|d|\gt D`$, and $`0\le r_x(d)\le 4^{-|d|}/16`$ for $`d\ne0`$. The spectral density, normalized to average one, satisfies $`|f_x(z)-1|\le1/8`$ throughout $`|\mathop{\mathrm{Im}}z|\le\log 2`$.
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
> gates for sufficiently large $`m`$, by the source theorem of Anthropic \[anthropic\]. Using OpenAI's stronger manuscript theorem \[openai\], the bound becomes $`\exp\!\bigl(\Omega((\log N)^2/(\log\log N)^2)\bigr)`$.
>
> **3\.** For every centered real Gaussian vector with $`N\ge3`$ and marked covariance graph of maximum degree at most two, $`K_N`$ vanishes unless this graph is a single cycle of length $`N`$. On such a cycle it equals the product of its edge covariances.

*Proof uses an imported input. Cycle formula proved; circuit lower bound clauses rely on imported Anthropic and OpenAI source theorems.*

**Corollary**

> On the subcube $`1/2\le x_{ij}\le1`$, evaluating the joint cumulant to additive error $`a_m 16^{-m}/4`$ is #P-hard under polynomial-time oracle reductions. For each fixed rational $`B\gt 1`$, producing a number $`y`$ satisfying $`K_N/B\le y\le B K_N`$ is NP-hard, even with positive cumulants and with the same marked covariance graph at each fixed $`m`$.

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

#### `sources/lucas/lucas.tex`

**Theorem** (Independence criterion) · `thm:main`

> For finite Boolean combinations $`B`$ of tests $`n\mid I_j(p)`$, the joint density $`\mathop{\mathrm{dens}}(B,\mathop{\mathrm{Frob}}_p\in C)`$ exists. The following are equivalent.
>
> **(i)** Every such $`B`$ and every such $`C`$ satisfy $`\mathop{\mathrm{dens}}(B,\mathop{\mathrm{Frob}}_p\in C)=\mathop{\mathrm{dens}}(B)|C|/|G|`$.
>
> **(ii)** The only totally real abelian extension of $`\mathbb Q`$ contained in $`M`$ is $`\mathbb Q`$.
>
> **(iii)** The image of a complex conjugation generates $`G^{\mathrm{ab}}=G/[G,G]`$.
>
> Assume in addition that every totally real field has its nontrivial Dedekind zeta zeros on $`\Re s=1/2`$. Then the same equivalence holds when $`B`$ ranges over *every* event $`\mathbf I(p)\in S`$, $`S\subseteq\mathbb N^r`$, and every joint density in this assertion exists. It suffices to assume the zeta assertion for the fields $`E_{j,\ell}`$ of Lemma \[lem:field\], for prime $`\ell`$.

**Theorem** · `thm:exact`

> For any index event $`B`$ covered by Theorem \[thm:main\], under the corresponding hypotheses,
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

#### `sources/ramsey/multiplicity.tex`

**Theorem** · `thm:main`

> For every $`F`$ as above, in the extended real sense,
>
> ```math
> \lim_{q\to\infty}\frac{-\log c_q(F)}{\log q}
>  =\lim_{q\to\infty}\frac{-\log c_q^{\mathrm{sym}}(F)}{\log q}=s(F)-1.
> ```
>
> If $`s(F)\lt \infty`$, then $`q^{1-s(F)}\le c_q(F)\le c_q^{\mathrm{sym}}(F)=q^{1-s(F)+o(1)}`$.

**Theorem** · `thm:profile`

> Fix $`W,J`$ and suppose $`t(J_i,W)\gt 0`$ for each nonempty class in the pattern under consideration. Writing $`m=|E(J)|`$, construction (5) satisfies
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

### multiquadratic_rank_patterns

**A sharp classification of minimal elliptic-curve rank patterns in real multiquadratic extensions — Boolean cubic rigidity, simultaneous realization, and full BSD in every subfield** — [`rank_patterns.tex`](packages/number-theory/multiquadratic_rank_patterns/rank_patterns.tex)

Package notes: [`README.md`](packages/number-theory/multiquadratic_rank_patterns/README.md).

**Theorem** (Classification and universality) · `thm:main`

> Assume the two repository inputs in Section \[sec:inputs\]. For every $`r\ge1`$ and every $`c\in\lbrace 0,1\rbrace`$ there exists an elliptic curve $`E_{r,c}/\mathbb Q`$ of analytic and algebraic rank $`c`$ such that the following are equivalent for a Boolean function $`q:V\to\mathbb F_2`$ with $`q(0)=c`$:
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

> Let $`r\ge3`$, let $`E/\mathbb Q`$ and $`K/\mathbb Q`$ be as in Theorem \[thm:main\], and suppose every constituent has analytic and algebraic rank equal in $`\lbrace 0,1\rbrace`$. Put $`D=[K:\mathbb Q]=2^r`$. Then either $`\mathop{\mathrm{rank}} E(K)\in\lbrace 0,D\rbrace`$ or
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

### octic_hasse_and_fractal_closures

**Undecidable Hasse principles and fractal rational-point closures on nearly round algebraic spheres of degree eight** — [`paper.tex`](packages/number-theory/octic_hasse_and_fractal_closures/paper.tex)

Package notes: [`README.md`](packages/number-theory/octic_hasse_and_fractal_closures/README.md).

**Theorem** (Octic local–global universality) · `thm:main`

> There is a total computable transformation of a nonempty list of integer polynomials $`q_1,\ldots,q_s`$ of degree at most two in $`n\ge1`$ variables, and a rational $`0\lt \epsilon\le1/2`$, into a degree-eight integer polynomial $`H`$ in $`d=n+14`$ variables. The hypersurface $`V=(H=0)`$ has the following properties.
>
> **1\.** $`V`$ is smooth and geometrically integral over $`\mathbb Q`$ (in particular, its entire complex affine hypersurface is nonsingular and irreducible).
>
> **2\.** $`V(\mathbb R)`$ is the entire boundary of a compact strictly convex body. It is a real-analytic radial graph $`r(\omega)\omega`$, $`\omega\in\mathbb S^{d-1}`$, with $`\lVert r-1\rVert_{C^2_*}\le\epsilon`$ and all principal curvatures in $`[1-\epsilon,1+\epsilon]`$.
>
> **3\.** For every prime $`p`$, $`V(\mathbb Z_p)`$ contains a point computable uniformly to arbitrary $`p`$\-adic precision. The real and finite-place witnesses can be chosen independently of the $`q_i`$ and the scale of the defining equation (for fixed $`n`$).
>
> **4\.** Every rational point of $`V`$ lies on the exact round unit sphere. There is an explicit rational decoding map from $`V(\mathbb Q)`$ onto the rational common zero set of the $`q_i`$. Every nonempty decoded fiber is infinite. In particular $`V(\mathbb Q)`$ is empty if and only if the input system is insoluble over $`\mathbb Q`$.
>
> For any specified finite integer $`k\ge2`$, the construction can additionally enforce arbitrary prescribed $`C^k`$ radial closeness to the round sphere.

**Corollary** (Undecidability and heights) · `cor:undecidable`

> Assume the OpenAI family 004 theorem and its Turing-degree refinement \[h10\]. For any fixed $`\epsilon`$ as above, the rational-point problem and the distinction between Hasse-principle failures and soluble members of the family in Theorem \[thm:main\] are undecidable, of Turing degree $`0'`$ in the promise-oracle sense. There is no total computable upper bound, in terms of the bit length of a displayed integer equation in this family, for the minimum common denominator of its rational points when they exist.

*Proof uses an imported input. Proved in "Computability and projective consequences" by reductions; assumes family 004 theorem that rational Hilbert tenth problem has degree 0'.*

**Theorem** (Marked universality) · `thm:marker`

> Suppose $`S\subset \lbrace y\in\mathbb Q^\ell:\lVert y\rVert\le1/4\rbrace`$ is Diophantine over $`\mathbb Q`$, with a supplied presentation. For every $`\epsilon`$ as in Theorem \[thm:main\] there is an effective construction of an octic with all the geometric and local properties of that theorem and with $`\ell`$ specified ordinary ambient coordinates $`y`$ such that
>
> ```math
> \mathop{\mathrm{pr}}_y V(\mathbb Q)=S,\qquad
>   \mathop{\mathrm{pr}}_y \overline{V(\mathbb Q)}=\overline{S}.
> ```
>
> The second equality holds also for $`S=\varnothing`$. All rational points still lie on the exact unit sphere, and every nonempty fiber of the rational projection is infinite.

**Corollary** (Fractal and noncomputable rational-point closures) · `cor:fractal`

> Assume the additional Diophantine definition of $`\mathbb Z`$ in $`\mathbb Q`$ cited in \[degree12\], namely the theorem of Bhargava–Burungale \[BB\]. For every prescribed rational near-roundness tolerance there exists a single smooth geometrically integral affine octic with all the properties in Theorem \[thm:main\], having rational points, such that the closure of its rational points has exactly continuum many connected components and the supremum of one of its ordinary coordinates on its rational points has Turing degree $`0'`$. More precisely a two-coordinate projection of the closure is
>
> ```math
> (C_{\mathrm{Cantor}}/8)\times [0,\alpha],\qquad
>  \alpha=\sum_{j\in K}4^{-(j+2)},
> ```
>
> where $`C_{\mathrm{Cantor}}`$ is the usual middle-thirds Cantor set and $`K\subset\mathbb N`$ is a fixed halting set. Thus the closure is not a computable compact set in the Hausdorff representation by finite rational nets.

*Proof uses an imported input. Proof ends "This proves Corollary"; uses Lemma on c.e. sets, which assumes the Bhargava-Burungale Diophantine definition of the integers in the rationals.*

**Proposition** (Complex smoothness after effective scaling) · `prop:smooth`

> For all but finitely many positive integers $`M`$, the affine complex hypersurface $`H_M=0`$ is smooth. There is a terminating exact procedure to choose a smooth $`M`$ exceeding any prescribed bound.

**Proposition** (Geometric integrality at every scale) · `prop:irr`

> For every positive integer $`M`$, the polynomial $`H_M`$ is absolutely irreducible.

**Corollary** (Smooth projective models with the same real locus) · `cor:projective`

> Each output admits a smooth geometrically integral projective model over $`\mathbb Q`$ with exactly the same real and rational point sets under the identification with the original affine open. All finite-place points remain available. Using effective resolution in characteristic zero, the model can be constructed computably. Consequently the undecidability and rational-closure conclusions also hold for these smooth projective models, without a bound on their projective equation degrees.

**Corollary** (Fixed dimension and many-one completeness under the additional input) · `cor:fixed`

> Assume the Diophantine definition of $`\mathbb Z`$ in $`\mathbb Q`$ in \[BB\]. There is a fixed $`d_0`$ and a computable sequence of octics in $`d_0`$ variables satisfying Theorem \[thm:main\] for a fixed prescribed $`\epsilon`$, whose rational-solvability index set is many-one equivalent to the halting set.

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

### octic_spheres_research

**Undecidable Hasse principles on nearly round smooth algebraic spheres of degree eight — Compact rational universality with index one** — [`paper.tex`](packages/number-theory/octic_spheres_research/paper.tex)

Package notes: [`README.md`](packages/number-theory/octic_spheres_research/README.md).

**Theorem** (Compact octic universality) · `main`

> For every $`f\in\mathbb Z[X_1,\dots,X_m]`$, integer $`k\ge2`$ and rational $`0\lt \epsilon\lt 1/2`$, there is a total computable construction of $`d\ge3`$ and $`H\in\mathbb Z[Y_1,\ldots,Y_d]`$ of degree exactly eight. Let $`V=V(H)\subset\mathbb A^d_{\mathbb Q}`$ and $`K=\lbrace Y\in\mathbb R^d:H(Y)\le0\rbrace`$. Then:
>
> **1\.** $`V`$ is smooth and geometrically integral. Its real locus is exactly the boundary of the compact strictly convex body $`K`$.
>
> **2\.** There is a positive real-analytic $`r`$ on $`\mathbb S^{d-1}`$ with $`V(\mathbb R)=\lbrace 3r(\omega)\omega:\omega\in\mathbb S^{d-1}\rbrace`$. After dividing coordinates by $`3`$, the radial function is within $`\epsilon`$ of $`1`$ in $`C^k`$ and every principal curvature is within $`\epsilon`$ of $`1`$. The original curvatures are consequently within $`\epsilon/3`$ of $`1/3`$.
>
> **3\.** The displayed model has a point over $`\mathbb Z_p`$ for every prime $`p`$, hence also modulo every positive integer. In particular it has adelic points. No smoothness of the displayed special fibers is asserted.
>
> **4\.** There are effectively constructible points over the fixed fields $`K_2=\mathbb Q(\sqrt{-23})`$ and $`K_3=\mathbb Q(\theta)`$, $`\theta^3-\theta-1=0`$, whose fields of definition are exactly $`K_2`$ and $`K_3`$. Thus $`V`$ has a zero-cycle of degree one.
>
> **5\.** Every rational point lies on $`\sum Y_i^2=9`$. An explicit rational decoding map $`V(\mathbb Q)\to Z_f(\mathbb Q)`$ is surjective, and a rational lift of any given input solution is effectively obtainable. In fact every fiber of this map is infinite. In particular
>
> ```math
> V(\mathbb Q)\ne\varnothing\quad\Longleftrightarrow\quad Z_f(\mathbb Q)\ne\varnothing.
> ```

**Corollary** (Hasse undecidability at degree eight) · `undec`

> Accept the negative solution of $`\mathrm{H10}(\mathbb Q)`$ and its Turing-degree refinement in OpenAI family 004 \[h10\]. Rational-point existence, and therefore the Hasse principle on the everywhere locally soluble class of Theorem \[main\], is undecidable. The indexed output problem has Turing degree $`0'`$, and a halting oracle decides the promise problem. No total computable bound in the binary input length bounds the least height of a rational point whenever one exists. Rational-point finiteness is also undecidable on the same class.

**Corollary** (Smooth projective version) · `projective`

> Accept \[h10\]. There is no decision algorithm for rational-point existence among smooth projective geometrically integral varieties of index one with adelic points, whose entire real locus is a near-round positively curved sphere in a specified affine open chart. The projective family may be obtained by effective resolution of the explicitly constructed octic closures, with the same rational point sets.

<sub>Also in `paper.tex`, not listed: 5 lemmas, 1 remark.</sub>

### prime_constellation_packing

**Almost-complete packings by growing polynomial-difference grids** — [`prime_constellations.tex`](packages/number-theory/prime_constellation_packing/prime_constellations.tex)

Package notes: [`README.md`](packages/number-theory/prime_constellation_packing/README.md).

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
> Then, simultaneously for every conjugacy class $`\mathcal C\subset\mathop{\mathrm{Gal}}(E/\mathbb Q)`$, all but an $`o(1)`$ fraction of the primes $`X\lt p\le2X`$ unramified in $`E`$ with $`\mathop{\mathrm{Frob}}_p=\mathcal C`$ can be partitioned into grids \[eq:grid\] with steps $`(q_i-1)^2`$ and $`r,L`$ as in Theorem \[thm:packing\]. The fraction left out is
>
> ```math
> O\bigl(n\log X\exp(- (\log X)^\gamma)\bigr)=o(1),
> ```
>
> with an absolute implied constant for sufficiently large $`X`$ (threshold depending on the fixed parameters). Packings for distinct classes are disjoint. The generator primes $`q_i`$ need not have the specified Frobenius class.

**Proposition** (Grid threshold) · `prop:threshold`

> Assume \[eq:indep\]–\[eq:sparse\] and \[eq:sz\]. For each fixed $`k\ge3`$, there exist $`\eta\gt 0`$ and $`N_0`$ such that whenever $`N\ge N_0`$, $`|B|\ge\delta N`$ and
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

> With the same parameters and $`0\lt \tau\lt \gamma`$, for every integer modulus $`1\le m\le\exp((\log X)^\tau)`$, simultaneously in every reduced residue class modulo $`m`$, almost all primes in $`(X,2X]`$ in that class can be partitioned into separated grids with shifted-prime-square steps, with the uniform bound of Theorem \[thm:frob\] (using $`n=\varphi(m)`$).

**Corollary** (Many independent quadratic restrictions) · `cor:quad`

> Fix $`M\gt 0`$ and $`0\lt \tau\lt \gamma`$. Let $`s=s(X)`$ be an integer with $`s\log2\le(\log X)^\tau`$. Let $`d_1,\ldots,d_s`$ be positive squarefree integers at most $`X^M`$, independent modulo $`(\mathbb Q^\times)^2`$. For each sign vector $`\boldsymbol\sigma\in\lbrace -1,1\rbrace ^s`$, simultaneously, almost all primes $`p\in(X,2X]`$ satisfying
>
> ```math
> p\nmid 2\prod_i d_i,\qquad \left(\frac{d_i}{p}\right)=\sigma_i\quad(1\le i\le s)
> ```
>
> can be packed into grids with $`k2^r`$ distinct primes, as above. Every sign vector has asymptotically $`X/(2^s\log X)`$ such primes, uniformly. In particular one may impose a growing number of independent quadratic residue or nonresidue conditions on every vertex of the grid.

<sub>Also in `prime_constellations.tex`, not listed: 2 lemmas, 1 remark.</sub>

### prime_fingerprints

**Small primes distinguish number fields in prescribed progressions — A normal-closure-free quantitative theorem from totally real ERH** — [`paper.tex`](packages/number-theory/prime_fingerprints/paper.tex)

Package notes: [`README.md`](packages/number-theory/prime_fingerprints/README.md).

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
> Assume (E). For each reduced class $`a`$, the integer $`m_a`$ of (\[eq:m\]), with $`v(g)=\sum_i c_i|\mathop{\mathrm{Fix}}_{X_i}(g)|`$, is zero exactly when $`v(p)=0`$ for every $`p\nmid Bq`$ in that class. If $`m_a\gt 0`$, then for every $`x\ge X`$,
>
> ```math
> \#\lbrace x/2\lt p\lt x:p\nmid Bq,\ p\equiv a\pmod q,\ v(p)\ne0\rbrace
>  \ \ge\ \frac{m_a x}{8\varphi(q)M_0^2\log x},
> ```
>
> where $`M_0`$ is any positive bound for $`|v(g)|`$ (one may use $`M_0=N`$). Moreover the integer $`m_a`$ can be recovered exactly by rounding the normalized smoothed prime sum in (\[eq:rounding\]) below.

**Corollary** (Bounded-degree identities) · `cor:poly`

> Let $`P(t_1,\ldots,t_r)=\sum_\alpha b_\alpha t^\alpha`$ be a nonzero integral polynomial, and $`F_i`$ totally real or CM fields. Write $`d_i=d_{F_i}`$, $`D_i=D_{F_i}`$. Define
>
> ```math
> n_\alpha=\prod_i d_i^{\alpha_i},\quad
>  N_P=\sum_\alpha |b_\alpha|n_\alpha,\quad
>  L_P=\sum_\alpha |b_\alpha|n_\alpha\sum_i\frac{\alpha_i\log D_i}{d_i}.
> ```
>
> Let $`B`$ contain the primes dividing $`\prod_i D_i`$. Use the cutoff in (\[eq:generalU\]) with $`N=N_P,L=L_P`$. For each reduced residue class, the equality $`P(a_{F_1}(p),\ldots,a_{F_r}(p))=0`$ holds at every good prime if and only if it holds at every good prime up to that cutoff in the class. If false, it fails at many primes in every subsequent dyadic interval. For fixed degree of $`P`$, and coefficients of polynomially bounded total absolute value, this is a polynomial bound in the degrees, log discriminants, number of monomials and numerical modulus. For arbitrary binary coefficients it can be pseudopolynomial in their magnitudes.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 1 remark.</sub>

### prime_polynomial_cubes

**Growing-dimensional polynomial Hilbert cubes of completely split primes in short intervals — A power-saving recurrence transfer from pairs to proper cubes** — [`prime_cubes.tex`](packages/number-theory/prime_polynomial_cubes/prime_cubes.tex)

Package notes: [`README.md`](packages/number-theory/prime_polynomial_cubes/README.md).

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

> For any fixed integer $`M\geq1`$ and $`h(T)=(T-1)^k`$, Theorem \[thm:split\] can additionally require that every vertex prime be $`1\pmod{M^k}`$ and every direction prime $`p_i`$ be $`1\pmod M`$.

**Theorem** (Quantitative proper-cube transfer) · `thm:transfer`

> Suppose \[eq:assumptions\] holds. Define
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

> Under \[eq:assumptions\], fix $`r\geq1`$ and $`0\lt \eta\lt c/\lambda^{r-1}`$. For all sufficiently large $`N`$, every $`A\subseteq[1,N]`$ with $`\lvert A\rvert\geq N^{1-\eta}`$ contains a proper $`r`$\-cube with all directions in $`D`$. In particular every coloring of $`[1,N]`$ with at most $`\lfloor N^\eta\rfloor`$ colors has a monochromatic such cube. For any $`s\gt 1-c/\lambda^{r-1}`$, every set $`A\subseteq\mathbb N`$ for which $`\sum_{n\in A}n^{-s}=\infty`$ contains such a cube.

**Proposition** · `prop:polynomial`

> Assume Input P. For a prime-intersective polynomial $`h`$ as above, the set
>
> ```math
> D_h=\lbrace h(p):p\in\mathbb P,\ h(p)\gt 0\rbrace
> ```
>
> satisfies \[eq:assumptions\] with $`a=1/k`$ and some $`0\lt c\leq1/k`$. In particular, Theorem \[thm:transfer\] and Corollary \[cor:sparse\] apply with $`\lambda_h=1+1/(kc)\geq2`$.

<sub>Also in `prime_cubes.tex`, not listed: 2 lemmas.</sub>

### prime_progressions_research

**Prime progressions whose common difference generates every residue group — Uniform multiplicative orders for growing families of rational numbers** — [`paper.tex`](packages/number-theory/prime_progressions_research/paper.tex)

Package notes: [`README.md`](packages/number-theory/prime_progressions_research/README.md).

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

> In any progression supplied by Theorem \[thm:progressions\], three consecutive terms $`a,a+d,a+2d`$ satisfy
>
> ```math
> \mathop{\mathrm{ord}}_a(a+d)=a-1,\quad
>  \mathop{\mathrm{ord}}_{a+d}(a+2d)=a+d-1,\quad
>  \mathop{\mathrm{ord}}_{a+2d}(a)=a+2d-1.
> ```
>
> Every reverse order is half the corresponding maximum.

<sub>Also in `paper.tex`, not listed: 5 lemmas, 3 remarks.</sub>

### prime_splitting_gumbel_research

**A Gumbel law for collecting all simultaneous prime-splitting patterns — An explicit squarefree-discriminant family of totally real quartic fields** — [`prime_splitting.tex`](packages/number-theory/prime_splitting_gumbel_research/prime_splitting.tex)

Package notes: [`README.md`](packages/number-theory/prime_splitting_gumbel_research/README.md).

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

### prime_splitting_transition

**A Gaussian–Gumbel phase transition in repeated prime-splitting patterns — A two-scale extremal law for totally real quartic fields** — [`paper.tex`](packages/number-theory/prime_splitting_transition/paper.tex)

Package notes: [`README.md`](packages/number-theory/prime_splitting_transition/README.md).

**Theorem** (Two-race coupling) · `thm:coupling`

> There is a coupling, for each $`r`$, of the limiting independent-prime experiment and independent variables $`A_r,G_{r,1},\ldots,G_{r,r}`$, all with law $`\mathop{\mathrm{Gamma}}(m,1)`$, such that, with probability $`1-o(1)`$,
>
> ```math
> \left|\alpha_r J_r^{(m)}-\max\left(A_r,\frac13\max_{1\le i\le r}G_{r,i}\right)\right|\le\alpha_r.
> ```
>
> The last completed word is then either the all-$`\mathsf I`$ word or a word containing one $`\mathsf D`$ and otherwise $`\mathsf I`$. More precisely, their individual $`m`$th arrival indices agree, after multiplication by $`\alpha_r`$, with the corresponding independent gamma times rounded up to the grid $`\alpha_r\mathbb Z`$, with probability $`1-o(1)`$. The continuous and discrete winners agree on this event.

**Theorem** (Phase diagram and two-scale limit) · `thm:main`

> All the following statements hold for $`J=J_r^{(m)}`$ in the limiting model and for $`J=J_{r,T}^{(m)}`$ in the iterated limit $`T\to\infty`$ then $`r\to\infty`$.
>
> **1\.** If $`a_r\to+\infty`$ (in particular if $`c\lt c_*`$), then
>
> ```math
> 3h(c)(\alpha_r J-b_r)\ \xrightarrow{\ d\ }\ \mathrm{Gumbel}.
> ```
>
> The last word contains exactly one $`\mathsf D`$ with probability tending to one.
>
> **2\.** If $`a_r\to-\infty`$ (in particular if $`c\gt c_*`$), then
>
> ```math
> (\alpha_r J-m)/\sqrt m\ \xrightarrow{\ d\ }\ N(0,1).
> ```
>
> The last word is the all-$`\mathsf I`$ word with probability tending to one.
>
> **3\.** If $`a_r\to a\in\mathbb R`$ (necessarily $`c=c_*`$), then
>
> ```math
> (\alpha_r J-m)/\sqrt m\ \xrightarrow{\ d\ }\ \max(Z,a),\qquad Z\sim N(0,1).
> ```
>
> The limiting law has an atom of mass $`\Phi(a)`$ at $`a`$, and density $`\phi(x)`$ for $`x\gt a`$, where $`\phi`$ is the standard normal density. At the finer scale, for every real $`x`$,
>
> ```math
> \mathbb P\big(3h(c_*)(\alpha_r J-b_r)\le x\big)\longrightarrow \Phi(a)\mathcal G(x).
> ```
>
> This is a defective distribution function: the remaining mass escapes to $`+\infty`$ at this scale. The probability that one of the $`r`$ single-$`\mathsf D`$ words wins tends to $`\Phi(a)`$. Conditional on this event, the fine-scale variable converges to a standard Gumbel law; conditional on the all-$`\mathsf I`$ word winning, the coarse-scale variable converges to a standard normal conditioned to exceed $`a`$.
>
> **4\.** In the critical window
>
> ```math
> m=c_* L+s\sqrt L+o(\sqrt L),
> ```
>
> one has $`a=-s/(2c_*^{3/2})`$. In particular at $`m=\lfloor c_* L\rfloor`$, the two possible classes of last words win with asymptotically equal probabilities, and the coarse limit has an atom of mass $`1/2`$ at zero.

*Proof uses an imported input. Proved in the limiting model by coupling and gamma analysis; arithmetic transfer rests on imported source arithmetic sampling law and squarefree-quartic and ERH inputs.*

**Corollary** (Leading prime scale and explicit centering) · `cor:scale`

> Let $`y_r\gt 1`$ solve $`I(y_r)=L/m`$. Then
>
> ```math
> u_r=m y_r-\frac{\tfrac12\log m+\log((y_r-1)\sqrt{2\pi})}{1-1/y_r}+o(1).
> ```
>
> In iterated probability,
>
> ```math
> \frac{J_{r,T}^{(m)}}{24^r\log r}\longrightarrow c\max(1,y(c)/3),\qquad
> \frac{M_{r,T}^{(m)}}{24^r\, r\log24\,\log r}\longrightarrow c\max(1,y(c)/3).
> ```

*Proof uses an imported input. Centering formula proved in gamma lemma; prime-scale limits follow only via the imported arithmetic sampling theorem and accepted ERH and squarefree-quartic inputs.*

**Corollary** (Fixed repetitions) · `cor:fixed`

> For every fixed positive integer $`m`$, in the same iterated arithmetic limit,
>
> ```math
> 3\alpha_r J_{r,T}^{(m)}-L-(m-1)\log L+\log((m-1)!)
> \xrightarrow{d}\mathrm{Gumbel}.
> ```
>
> The last word is a single-$`\mathsf D`$ word with probability tending to one.

**Theorem** (General product-alphabet extension) · `thm:general`

> Let a fixed finite alphabet have weights $`w_b\gt 0`$ summing to one, with a unique smallest weight $`w_0\lt 1`$, and second-smallest weight $`d w_0`$ with $`d\ge2`$. Suppose exactly $`k\ge1`$ labels have the second-smallest weight. In an independent-prime experiment with $`r`$ independent coordinates, assume $`q_{p,b}=w_b+O(p^{-1/2})`$ and $`\sup_p q_{p,0}\lt 1`$, with optional residual mass for no observation. Define $`J`$ by requiring $`m`$ copies of every word, $`m/L\to c\in(0,\infty)`$, and put $`\alpha=w_0^r`$. Let $`u_r`$ now satisfy $`\mathbb P(\mathop{\mathrm{Gamma}}(m,1)\gt u_r)=1/(kr)`$ and let $`b_r=u_r/d`$. The conclusions of Theorems \[thm:coupling\]–\[thm:main\] hold with $`r`$ secondary clocks replaced by $`kr`$ clocks, rate $`3`$ replaced by $`d`$, and
>
> ```math
> c_*=I(d)^{-1},\qquad
> m=c_*L+s\sqrt L+o(\sqrt L)\ \Longrightarrow\ a=-\frac{s}{(d-1)c_*^{3/2}}.
> ```
>
> The explicit center \[eq:center\] holds on replacing $`L`$ by $`\log(kr)`$, including in the definition of $`y_r`$. The winning words are the unique all-minimum word and those differing in exactly one coordinate by a second-minimum label. Any arithmetic realization with the stated finite-prime limit inherits these laws.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### proveit_extensions_2026-12-01

**Three extensions of the ProveIt theorem collection — Critical collision laws, elliptic rank fluctuations, and trace formulas without a parity restriction** — [`overview.tex`](packages/number-theory/proveit_extensions_2026-12-01/overview.tex)

**The critical collision law for random arithmetic measures — Brownian maxima, a full critical window, and an essential singularity of density energy** — [`papers/critical_collisions/paper.tex`](packages/number-theory/proveit_extensions_2026-12-01/papers/critical_collisions/paper.tex)

**Removing the parity restriction in numerical-range trace formulas — A single boundary representation gives an order-independent constant** — [`papers/odd_trace_bounds/paper.tex`](packages/number-theory/proveit_extensions_2026-12-01/papers/odd_trace_bounds/paper.tex)

**Elliptic rank fluctuations with two limiting laws and one moment sequence — A universal Markov law along random multiquadratic subfield flags** — [`papers/rank_fluctuations/paper.tex`](packages/number-theory/proveit_extensions_2026-12-01/papers/rank_fluctuations/paper.tex)

Package notes: [`README.txt`](packages/number-theory/proveit_extensions_2026-12-01/README.txt).

#### `overview.tex`

**Theorem** (Critical window)

> Let $`w_T`$ be any deterministic laws on the same finite alphabet with $`\sqrt T(h(w_T)-1)\to\lambda\in\mathbb R`$. If $`W`$ is standard Brownian motion, then, in the uniform topology on $`C([0,1])`$,
>
> ```math
> \left(\frac{\log F_{w_T,U}(Tu)+Tu}{\sqrt T}\right)_{0\le u\le1}
>  \Longrightarrow
>  \left(\sup_{0\le s\le u}\lbrace W(s)-\lambda s\rbrace \right)_{0\le u\le1}.
> ```
>
> In particular, at $`h=1`$,
>
> ```math
> \frac{\log F_{w,U}(t)+t}{\sqrt t}\Longrightarrow |N(0,1)|,
>  \qquad e^tF_{w,U}(t)\longrightarrow\infty\quad\text{almost surely}.
> ```
>
> Consequently the critical measure has no $`L^2`$ density.

**Theorem** (Uniform near-critical divergence)

> For arbitrary laws on this fixed alphabet with $`h(w_\varepsilon)=1+\varepsilon`$, the conditional measure has an $`L^2`$ density $`f_\varepsilon`$ almost surely. Writing $`Z_\varepsilon=\|f_\varepsilon\|_2^2`$, one has
>
> ```math
> \varepsilon\log Z_\varepsilon\Longrightarrow\mathop{\mathrm{Exp}}(2),
>  \qquad \varepsilon\downarrow0.
> ```
>
> The Kolmogorov distance is $`O_A(\varepsilon\log(1/\varepsilon))`$, uniformly over the laws. Hence its $`p`$\-quantile obeys
>
> ```math
> \log z_p(\varepsilon)
>    =\frac{-\log(1-p)+o(1)}{2\varepsilon}\qquad(0\lt p\lt 1).
> ```
>
> In particular, the median density energy is $`\exp\lbrace (\log2+o(1))/(2\varepsilon)\rbrace`$.

**Theorem** (Moment convergence without distribution convergence)

> Under this accepted realization input, there are minimal pairs $`(E_n,K_n)`$ with $`[K_n:\mathbb Q]=2^{2n^2}`$ and twist-rank pattern
>
> ```math
> q_n(x)=\sum_{i=1}^{n^2}x_{2i-1}x_{2i}\quad\text{over }\mathbb F_2.
> ```
>
> Choose $`F_n`$ uniformly among the degree-$`2^n`$ intermediate fields and put
>
> ```math
> X_n=\frac{2^n-2\mathop{\mathrm{rank}} E_n(F_n)}{2^{n/2}}.
> ```
>
> The even and odd subsequences converge in total variation to different laws $`\mu_0`$ and $`\mu_1`$. Nevertheless every moment converges along the full sequence, with
>
> ```math
> \mathbb E X_n^{2m}\longrightarrow\prod_{i=1}^{m-1}(1+2^i),
>  \qquad \mathbb E X_n^{2m-1}\longrightarrow0\quad(m\ge1).
> ```
>
> Both limiting laws have exactly this common moment sequence.

*Proof uses an imported input. Proved in rank\_fluctuations paper, section "Completion of the arithmetic and path proofs", but existence of realizing pairs and BSD is the accepted rank-pattern input.*

**Theorem** (Removing the parity restriction)

> Under the accepted numerical-range and positive-representation inputs, for every integer $`k\ge2`$ and every $`f`$ holomorphic near $`K`$, the remainder is trace class and
>
> ```math
> \left|\mathop{\mathrm{Tr}}\mathcal R_k(f;A,E)\right|
>  \le\frac{c_k}{k!}\|E\|_{\mathrm{HS}}^k\max_K|f^{(k)}|,
>  \qquad c_k=\begin{cases}2,&k\text{ even},\\4,&k\text{ odd}.\end{cases}
> ```
>
> There is one finite complex Borel measure $`\mu_k`$ on $`\partial K`$, independent of $`f`$, with
>
> ```math
> \mathop{\mathrm{Tr}}\mathcal R_k(f;A,E)=\int_{\partial K}f^{(k)}(z)\,d\mu_k(z),
>  \qquad \|\mu_k\|_{\mathrm{TV}}\le\frac{c_k}{k!}\|E\|_{\mathrm{HS}}^k.
> ```
>
> Its total mass is $`\mathop{\mathrm{Tr}}(E^k)/k!`$.

*Proof uses an imported input. Proved in odd\_trace\_bounds paper (cyclic estimate, boundary measures) from two accepted inputs: positive boundary representation (family 325.2) and open-chain bound.*

#### `papers/critical_collisions/paper.tex`

**Theorem** (Reflection envelope at every parameter) · `thm:envelope`

> There is a constant $`C_A\lt \infty`$ depending only on the alphabet, and for each digit law $`w`$ a nonnegative finite random variable $`K_w`$, such that
>
> ```math
> \mathbb P(K_w\gt x)\le \frac{C_A}{x}\qquad(x\gt 0),
> ```
>
> uniformly over $`w`$. Almost surely, for every real $`t\ge0`$,
>
> ```math
> \frac12 e^{-t+M_h(t)}\le F_{w,U}(t)
>  \le e^{-t+M_h(t)}
>        \left[1+eK_w(N(t)+1)^3(1+t)^2\right].
> ```
>
> In particular, for every fixed $`w`$,
>
> ```math
> \log F_{w,U}(t)+t=L_h(t)+O_{w,U}(\log(2+t))
>  \qquad(t\ge0)
> ```
>
> uniformly in real $`t`$. For arbitrary deterministic laws $`w_T`$ on the same alphabet with bounded $`h(w_T)`$,
>
> ```math
> \sup_{0\le u\le1}
>  \left|\log F_{w_T,U}(Tu)+Tu-L_{h(w_T)}(Tu)\right|
>        =O_{\mathbb P,A}(\log(2+T)).
> ```
>
> The implied probabilistic bound is uniform over those laws.

**Theorem** (The full critical window) · `thm:window`

> Let $`w_T`$ be any deterministic digit laws on the fixed alphabet $`A`$. Suppose
>
> ```math
> \sqrt T\bigl(h(w_T)-1\bigr)\longrightarrow\lambda\in\mathbb R.
> ```
>
> Then, in $`C([0,1],\mathbb R)`$ with the uniform topology,
>
> ```math
> \left(\frac{\log F_{w_T,U}(Tu)+Tu}{\sqrt T}\right)_{0\le u\le1}
>  \ \Longrightarrow\
>  \left(\sup_{0\le s\le u}\lbrace W(s)-\lambda s\rbrace \right)_{0\le u\le1}.
> ```
>
> For $`u\gt 0`$ and $`x\ge0`$, the one-time limit distribution is
>
> ```math
> \mathbb P\left(\sup_{0\le s\le u}\lbrace W(s)-\lambda s\rbrace \le x\right)
>  =\Phi\left(\frac{x+\lambda u}{\sqrt u}\right)
>   -e^{-2\lambda x}
>     \Phi\left(\frac{\lambda u-x}{\sqrt u}\right),
> ```
>
> where $`\Phi`$ is the standard normal distribution function. No regularity of the map $`T\mapsto w_T`$ is required.

**Corollary** (Criticality: half-normal fluctuations and no $`L^2`$ density) · `cor:critical`

> If $`a(w)=e^{-1}`$, then
>
> ```math
> \frac{\log F_{w,U}(t)+t}{\sqrt t}\Rightarrow |G|,
>  \qquad G\sim N(0,1).
> ```
>
> Almost surely,
>
> ```math
> \begin{aligned}
> e^tF_{w,U}(t)&\longrightarrow\infty,\\
>  \limsup_{t\to\infty}
>  \frac{\log F_{w,U}(t)+t}{\sqrt{2t\log\log t}}&=1.
> \end{aligned}
> ```
>
> The measure $`\mu_{w,U}`$ has no density in $`L^2(\mathbb R)`$. This assertion does not decide whether it is singular or has a density belonging to weaker function spaces.

**Theorem** (An essential singularity of density energy) · `thm:energy`

> Let $`w_\varepsilon`$ be arbitrary deterministic digit laws on the same fixed alphabet $`A`$ satisfying $`h(w_\varepsilon)=1+\varepsilon`$, $`\varepsilon\gt 0`$. Let $`f_{\varepsilon,U}`$ be the almost-sure $`L^2`$ density of $`\mu_{w_\varepsilon,U}`$, and put
>
> ```math
> Z_\varepsilon=\left\lVert f_{\varepsilon,U}\right\rVert_2^2.
> ```
>
> Then
>
> ```math
> \varepsilon\log Z_\varepsilon\Rightarrow \mathop{\mathrm{Exp}}(2)
>  \qquad(\varepsilon\downarrow0).
> ```
>
> More quantitatively, there are constants $`C_A\lt \infty`$ and $`\varepsilon_A\gt 0`$ such that, whenever $`0\lt \varepsilon\lt \varepsilon_A`$,
>
> ```math
> \sup_{x\in\mathbb R}
>  \left|\mathbb P(\varepsilon\log Z_\varepsilon\le x)
>              -G_2(x)\right|
>  \le C_A\varepsilon\log(1/\varepsilon),
> ```
>
> where $`G_2(x)=0`$ for $`x\lt 0`$ and $`G_2(x)=1-e^{-2x}`$ for $`x\ge0`$. The constants are independent of the choice of the laws.
>
> For every fixed $`p\in(0,1)`$, the $`p`$\-quantile $`z_p(\varepsilon)`$ of $`Z_\varepsilon`$ consequently satisfies
>
> ```math
> \log z_p(\varepsilon)
>        =\frac{-\log(1-p)+o(1)}{2\varepsilon}.
> ```
>
> In particular the median is $`\exp\lbrace (\log2+o(1))/(2\varepsilon)\rbrace`$.

**Theorem** (Critical arithmetic collision fluctuations) · `thm:arithmetic`

> Assume the prime-predecessor factor theorem just stated. Let $`w_T`$ be laws on $`\lbrace 0,1/2,1\rbrace`$ satisfying $`\sqrt T(h(w_T)-1)\to\lambda`$. For every finite list $`0\lt u_1\lt \cdots\lt u_m\le1`$ and every bounded continuous function $`\varphi:\mathbb R^m\to\mathbb R`$,
>
> ```math
> \begin{aligned}
> &\lim_{T\to\infty}\lim_{X\to\infty}
>   \frac1{\pi(X)-1}\sum_{\substack{3\le p\le X\\p\ \mathrm{prime}}}
>  \varphi\left(
>    \left(\frac{\log F_{p,w_T}(Tu_i)+Tu_i}{\sqrt T}\right)_{i=1}^m
>           \right)\\
>  &\hspace{20mm}=
>  \mathbb E\varphi\left(
>    \left(\sup_{0\le s\le u_i}\lbrace W(s)-\lambda s\rbrace \right)_{i=1}^m
>           \right).
> \end{aligned}
> ```
>
> For the fixed law \[eq:criticalexample\], at one time this is the half-normal law \[eq:halfnormal\]. The order of limits is part of the theorem: the prime bound tends to infinity first. No uniform rate connecting $`X`$ and $`T`$ is asserted.

<sub>Also in `papers/critical_collisions/paper.tex`, not listed: 2 lemmas.</sub>

#### `papers/odd_trace_bounds/paper.tex`

**Theorem** (One represented factor opens the cycle) · `thm:cyclic`

> For every $`k\ge2`$,
>
> ```math
> |\mathcal C_k(h)|\le
>  \frac{C_{\mathrm{nr}}C_{\mathrm{rep}}}{(k-1)!}\max_K|h^{(k-1)}|
>              \prod_{j=1}^k\|E_j\|_{\mathrm{HS}}.
> ```
>
> More precisely, fix an admissible $`\Omega`$ with $`K\subset\Omega`$ and with $`h`$ holomorphic near $`\overline\Omega`$. If $`S`$ is any similarity supplied by Input 1 for $`A_0`$ and this $`\Omega`$, then
>
> ```math
> |\mathcal C_k(h)|\le
>  \frac{C_{\mathrm{nr}}}{(k-1)!}\max_{\overline\Omega}|h^{(k-1)}|
>  \|SE_1\|_{\mathrm{HS}}\|E_kS^{-1}\|_{\mathrm{HS}}
>  \prod_{j=2}^{k-1}\|E_j\|_{\mathrm{HS}}.
> ```
>
> An empty product, in particular at $`k=2`$, equals one.

**Theorem** (Mixed derivatives and Taylor remainders) · `thm:derivatives`

> Let $`A`$ be a bounded operator on a nonzero complex Hilbert space, $`k\ge2`$, and $`E_1,\ldots,E_k\in\mathcal S_2`$. If $`f`$ is holomorphic near $`\overline{W(A)}`$, then $`D^kf(A)[E_1,\ldots,E_k]`$ is trace class and
>
> ```math
> \bigl|\mathop{\mathrm{Tr}} D^kf(A)[E_1,\ldots,E_k]\bigr|
>  \le c_k\max_{\overline{W(A)}}|f^{(k)}|
>                       \prod_{j=1}^k\|E_j\|_{\mathrm{HS}}.
> ```
>
> For $`E\in\mathcal S_2`$, if $`f`$ is holomorphic near $`K=\overline{\mathop{\mathrm{conv}}(W(A)\cup W(A+E))}`$, then the remainder \[eq:remainder\] is trace class and obeys \[eq:main-bound\].

**Theorem** (All-order boundary trace measures) · `thm:measure`

> Let $`A\in\mathcal B(\mathcal H)`$, $`E\in\mathcal S_2`$, $`B=A+E`$, and $`K=\overline{\mathop{\mathrm{conv}}(W(A)\cup W(B))}`$. For every integer $`k\ge2`$ there is a finite complex Borel measure $`\mu_k`$ such that
>
> ```math
> \begin{aligned}
> \mathop{\mathrm{supp}}\mu_k&\subseteq\partial K,\\
>  \|\mu_k\|_{\mathop{\mathrm{TV}}}&\le\frac{c_k}{k!}\|E\|_{\mathrm{HS}}^k,
>                                                     \\
>  \mathop{\mathrm{Tr}}\mathcal R_k(f;A,E)&=\int_{\partial K}f^{(k)}(z)\,\mathrm d\mu_k(z)
> \end{aligned}
> ```
>
> for every $`f`$ holomorphic near $`K`$. Its total mass is
>
> ```math
> \mu_k(\partial K)=\frac{\mathop{\mathrm{Tr}}(E^k)}{k!}.
> ```
>
> The measure depends only on $`A,E,k`$ and can be chosen once for all such $`f`$.

**Theorem** (Exterior determinant bounds at every order) · `thm:determinant`

> With the hypotheses of Theorem \[thm:measure\], put
>
> ```math
> T(w)=E(wI-A)^{-1},\qquad
>  \Delta_k(w)=\det_k(I-T(w)),\qquad w\in\mathbb C\setminus K.
> ```
>
> For every $`k\ge2`$, there is a unique holomorphic logarithm $`L_k`$ of $`\Delta_k`$ on $`\mathbb C\setminus K`$ that tends to zero at infinity. Any measure from Theorem \[thm:measure\] gives the representation
>
> ```math
> \begin{aligned}
> L_k(w)&=-(k-1)!\int_{\partial K}\frac{\,\mathrm d\mu_k(z)}{(w-z)^k},
>                                                 \\
>  |L_k(w)|&\le\frac{c_k}{k}
>        \left(\frac{\|E\|_{\mathrm{HS}}}{\mathop{\mathrm{dist}}(w,K)}\right)^k.
> \end{aligned}
> ```
>
> In particular, the odd orders have constant $`4/k`$. No condition $`\|T(w)\|\lt 1`$ is imposed on $`w`$ in these conclusions.

**Corollary** (The leading exterior term) · `cor:leading`

> As $`|w|\to\infty`$,
>
> ```math
> L_k(w)=-\frac{\mathop{\mathrm{Tr}}(E^k)}{k\,w^k}+O(|w|^{-k-1}).
> ```

**Proposition** (A $`2\times2`$ third derivative) · `prop:lower`

> Any universal constant in \[eq:mixed\] at $`k=3`$ must be at least $`2/\sqrt3`$.

<sub>Also in `papers/odd_trace_bounds/paper.tex`, not listed: 1 lemma, 3 remarks.</sub>

#### `papers/rank_fluctuations/paper.tex`

**Theorem** (Two arithmetic laws with identical moments) · `thm:arith`

> Assume the accepted arithmetic input. For each integer $`n\ge1`$ there is a minimal pair $`(E_n,K_n)`$ with
>
> ```math
> [K_n:\mathbb Q]=2^{2n^2},\qquad
>  q_n(x)=\sum_{i=1}^{n^2}x_{2i-1}x_{2i}.
> ```
>
> Choose $`F_n`$ uniformly among its degree-$`2^n`$ intermediate fields and set
>
> ```math
> X_n=\frac{2^n-2\mathop{\mathrm{rank}} E_n(F_n)}{2^{n/2}}.
> ```
>
> Then:
>
> **1\.** The even subsequence converges in total variation to $`\mu_0`$, and the odd subsequence to $`\mu_1`$.
>
> **2\.** For every integer $`m\ge1`$,
>
> ```math
> \lim_{n\to\infty}\mathbb E X_n^{2m}
>    =\prod_{i=1}^{m-1}(1+2^i),\qquad
>  \lim_{n\to\infty}\mathbb E X_n^{2m-1}=0.
> ```
>
> Both $`\mu_0`$ and $`\mu_1`$ have exactly these moments.
>
> **3\.** Writing $`\Delta=CP_\infty\approx0.1211242080`$, the limiting probabilities of rank exactly $`2^{n-1}`$ are
>
> ```math
> \mu_0\lbrace 0\rbrace =\frac{1-\Delta}{2}\approx0.4394378960,
>  \qquad
>  \mu_1\lbrace 0\rbrace =\frac{1+\Delta}{2}\approx0.5605621040.
> ```
>
> In fact $`\|\mu_0-\mu_1\|_\mathrm{TV}=(1+\Delta)/2`$.
>
> **4\.** The full BSD formula holds for $`E_n`$ over all intermediate fields of $`K_n`$, as supplied by the accepted input.
>
> For each $`n`$, infinitely many realizing extensions are available. No assertion is made that one fixed elliptic curve works for all $`n`$.

**Theorem** (Uniform flag approximation) · `thm:coupling`

> Let $`(E,K)`$ be a minimal pair whose pattern $`q=c+Q`$ has nondegenerate polar form on $`\mathbb F_2^r`$. For $`0\le m\le r`$, the joint distribution of the actual states $`(S_j,\Sigma_j)_{0\le j\le m}`$ along a uniform field flag is within total variation
>
> ```math
> \delta(r,m)=(2^m-1)\bigl(2^{-r/2-1}+2^{-r}\bigr)
> ```
>
> of the Markov chain in Table \[tab:chain\]. The same bound applies to the entire rank path, after the deterministic conversion in \[eq:state\]. The estimate is uniform in the quadratic form's isometry type and in its linear terms.

**Corollary** (Universal bulk windows) · `cor:windows`

> Suppose $`k\to\infty`$, $`r`$ is even, and $`r/2-k\to\infty`$. Fix $`L\ge0`$. For any sequence of minimal nondegenerate quadratic-pattern pairs, the states at levels $`k,k+1,\ldots,k+L`$ converge in total variation, along each parity of $`k`$, to the chain in Table \[tab:chain\] initialized at
>
> ```math
> \begin{aligned}
> \nu_\varepsilon(s,0)&=\pi_s(1-2^{-s}),\\
>  \nu_\varepsilon(s,\pm1)&=\pi_s2^{-s-1},
>  \qquad s\equiv\varepsilon\pmod2.
> \end{aligned}
> ```
>
> These measures satisfy $`\nu_0P=\nu_1`$ and $`\nu_1P=\nu_0`$, where $`P`$ is the transition kernel. In particular every one-dimensional normalized rank-deficit law converges to the corresponding $`\mu_\varepsilon`$.
>
> If additionally $`k=o(r)`$, every fixed polynomial moment converges to \[eq:moments\]. More generally convergence of a moment of degree $`p`$ follows whenever $`(1+p/2)k-r/2\to-\infty`$.

**Corollary** (A parity-blind correlation law) · `cor:correlation`

> For the universal chain let $`Y_j=\Sigma_j2^{S_j/2}`$. In the chain started from $`(0,(-1)^c)`$,
>
> ```math
> \mathbb E(Y_{j+h}\mid S_j,\Sigma_j)=2^{-h/2}Y_j,
>  \qquad
>  \mathop{\mathrm{Cov}}(Y_j,Y_{j+h})=2^{-h/2}(1-2^{-j}).
> ```
>
> In the limiting process initialized at either $`\nu_0`$ or $`\nu_1`$, its means are zero, its variances are one, and
>
> ```math
> \mathbb E(Y_jY_{j+h})=2^{-h/2}\qquad(h\ge0).
> ```
>
> Thus the parity change is invisible both to every one-variable polynomial moment and to this entire autocorrelation function. For the arithmetic bulk windows in Corollary \[cor:windows\], these covariance limits also hold when $`k=o(r)`$.

**Proposition** (Exact finite distribution) · `prop:finite`

> For the random quadratic $`c+Q_k`$, let $`S_k`$ be its polar nullity and let $`\Sigma_k`$ be its normalized signed-sum sign. Then for $`0\le s\le k`$ with $`s\equiv k\pmod2`$,
>
> ```math
> p_{k,s}:=\mathbb P(S_k=s)
>   =2^{-s(s-1)/2}\frac{P_k}{P_sE_{(k-s)/2}}.
> ```
>
> All other nullities have probability zero. Given $`S_k=s`$,
>
> ```math
> \begin{aligned}
> \mathbb P(\Sigma_k=0\mid S_k=s)&=1-2^{-s},\\
>  \mathbb P(\Sigma_k=\sigma\mid S_k=s)
>  &=2^{-s-1}\bigl(1+\sigma(-1)^c2^{-(k-s)/2}\bigr),
>  \quad \sigma=\pm1.
> \end{aligned}
> ```
>
> In particular the two nonzero signs are not exactly equiprobable at finite dimension.

**Proposition** (Periodic equilibrium) · `prop:limit`

> Along $`k\equiv\varepsilon\pmod2`$, the law of $`(S_k,\Sigma_k)`$ converges in total variation to $`\nu_\varepsilon`$ in \[eq:nustationary\], and the law of $`2^{-k/2}\sum_x(-1)^{c+Q_k(x)}`$ converges in total variation to $`\mu_\varepsilon`$.

**Proposition** (Exact separation of the two laws) · `prop:separation`

> The zero masses and the total-variation distance of the two limiting laws are given by \[eq:zeromass\] and Theorem \[thm:arith\]\(3). Their nonzero supports are, respectively,
>
> ```math
> \lbrace \pm1,\pm2,\pm4,\ldots\rbrace ,\qquad
>  \lbrace \pm\sqrt2,\pm2\sqrt2,\pm4\sqrt2,\ldots\rbrace .
> ```

**Corollary** (A tail scale for the common moment phenomenon) · `cor:tail`

> For either limiting law,
>
> ```math
> \lim_{x\to\infty}\frac{\log\mathbb P(|Y|\ge x)}{(\log x)^2}
>        =-\frac{2}{\log2}.
> ```
>
> In particular every polynomial moment is finite, while $`\mathbb E e^{t|Y|}=\infty`$ for every $`t\gt 0`$.

<sub>Also in `papers/rank_fluctuations/paper.tex`, not listed: 3 lemmas.</sub>

### proveit_fluctuation_theorems_2026-12-01

**Two fluctuation theorems from the ProveIt collection — Critical collision records and ranks along entire field flags** — [`overview.tex`](packages/number-theory/proveit_fluctuation_theorems_2026-12-01/overview.tex)

**Universal rank fluctuations along multiquadratic field flags — A signed restriction process and a central limit theorem for an entire tower** — [`papers/arithmetic_rank_flags.tex`](packages/number-theory/proveit_fluctuation_theorems_2026-12-01/papers/arithmetic_rank_flags.tex)

**A Brownian record law at the collision threshold — Exact-scale renewal envelopes and an exponential law for exploding density energy** — [`papers/critical_collision_laws.tex`](packages/number-theory/proveit_fluctuation_theorems_2026-12-01/papers/critical_collision_laws.tex)

Package notes: [`README.md`](packages/number-theory/proveit_fluctuation_theorems_2026-12-01/README.md).

#### `papers/arithmetic_rank_flags.tex`

**Theorem** (Whole-flag central limit theorem) · `thm:main`

> For every sequence of even dimensions $`r\to\infty`$, choose any nonsingular Boolean quadratic form $`Q_r`$ and any arithmetic realization \[eq:input\]. Then
>
> ```math
> \frac1{\sqrt r}\sum_{j=1}^r
>  \frac{\mathop{\mathrm{rank}} E_r(K_j)-2^{j-1}}{2^{j/2-1}}
>  \ \Longrightarrow\ \mathcal N(0,3+2\sqrt2).
> ```
>
> The limit is uniform with respect to the choice of the ambient quadratic form in the sense that the proof's bounds depend only on $`r`$. Both possible signs of its full Gauss sum are allowed.

**Theorem** (Quantitative process universality) · `thm:path`

> There is an explicit Markov chain $`(D_j,\Sigma_j)`$, starting at $`(0,+1)`$, with states
>
> ```math
> \mathcal S=\lbrace (d,+1),(d,-1):d\ge0\rbrace
>  \ \cup\ \lbrace (d,0):d\ge1\rbrace ,
> ```
>
> whose transitions are listed in Table \[tab:chain\]. Put
>
> ```math
> W_j=\Sigma_j2^{D_j/2}.
> ```
>
> For every $`0\le k\le r`$,
>
> ```math
> d_{\mathop{\mathrm{TV}}}\bigl(\mathcal L(X_{r,0},\ldots,X_{r,k}),
>                  \mathcal L(-W_0,\ldots,-W_k)\bigr)
>  \le \Delta(r,k),
> ```
>
> where bounds larger than one may be replaced by one and
>
> ```math
> \begin{aligned}
> \Delta(r,k)
>  &=\frac{2^{-r/2}(2^{k/2}-1)}{2(\sqrt2-1)}
>       +2^{-r}(2^k-1)\\
>  &\lt \frac{1+\sqrt2}{2}\,2^{-(r-k)/2}+2^{-(r-k)}.
> \end{aligned}
> ```
>
> The same bound holds for the full state process obtained from the restrictions of $`Q_r`$, including the radical dimensions and Gauss-sum signs. Thus even a growing prefix becomes universal whenever its distance from the top dimension tends to infinity.

**Theorem** (Marginal limits, all moments, and correlations) · `thm:marginal`

> If $`k=k(r)`$ satisfies $`k\to\infty`$ and $`r-k\to\infty`$, then
>
> ```math
> d_{\mathop{\mathrm{TV}}}\bigl(\mathcal L(X_{r,k}),\mu_{k\bmod2}\bigr)\longrightarrow0.
> ```
>
> Every fixed absolute moment is uniformly integrable, so along a fixed parity subsequence all moments converge to those of the indicated law. The two limiting laws are different, but for every integer $`m\ge1`$,
>
> ```math
> \int x^{2m}\,d\mu_0(x)
>  =\int x^{2m}\,d\mu_1(x)
>  =\prod_{i=1}^{m-1}(1+2^i),\qquad
>  \int x^{2m-1}\,d\mu_\epsilon(x)=0.
> ```
>
> In particular their second, fourth, sixth, and eighth moments are $`1,3,15,135`$. The first three agree with the standard normal moments; the eighth does not. For every fixed $`\ell\ge0`$,
>
> ```math
> \mathbb E[X_{r,k}X_{r,k+\ell}]\longrightarrow2^{-\ell/2}
> ```
>
> whenever $`k\to\infty`$ and $`r-k-\ell\to\infty`$.

**Corollary** (Long-window comparison) · `cor:window`

> Let a chain start at dimension $`k`$ with law $`\pi_{k\bmod2}`$ and then use Table \[tab:chain\]. The joint rank-fluctuation process for dimensions $`k,\ldots,k+N`$ is within
>
> ```math
> \Delta(r,k+N)+M_k
> ```
>
> in total variation of the negative Gauss-sum observable of this chain. The bound has no extra factor depending on the window length $`N`$.

**Proposition** (Central limit theorem for the coefficient process) · `prop:idealCLT`

> As $`N\to\infty`$,
>
> ```math
> \frac1{\sqrt N}\sum_{j=1}^N W_j
>  \ \Longrightarrow\ \mathcal N(0,3+2\sqrt2).
> ```

**Theorem** (Whole-flag invariance principle) · `thm:functional`

> Under the hypotheses of Theorem \[thm:main\],
>
> ```math
> \mathcal A_r\Longrightarrow\sqrt{3+2\sqrt2}\,\mathcal B
>  \qquad\text{in }C[0,1],
> ```
>
> where $`\mathcal B`$ is standard Brownian motion. This convergence holds for every sequence of nonsingular ambient quadratic forms and accepted arithmetic realizations.

<sub>Also in `papers/arithmetic_rank_flags.tex`, not listed: 7 lemmas, 2 remarks.</sub>

#### `papers/critical_collision_laws.tex`

**Theorem** (Pathwise record envelope) · `thm:envelope`

> Assume \[eq:bounded-density\] and fix a finite digit law as above. Almost surely there is a finite random constant $`C_U`$ such that, simultaneously for every real $`t\ge0`$,
>
> ```math
> -h-\log2\ \le\ \log F_{w,U}(t)+t-M_h(t)
>        \ \le\ C_U+5\log(2+t).
> ```
>
> The same conclusion holds simultaneously for any prescribed countable collection of finite digit laws, with constants allowed to depend on the law. The constants are not asserted uniform over arbitrary uncountable families.

**Theorem** (Brownian records at the threshold) · `thm:critical`

> Under the assumptions of Theorem \[thm:envelope\], suppose $`h=\mu`$. Then
>
> ```math
> \left(\frac{\log F_{w,U}(Tu)+Tu}{\sqrt T}\right)_{0\le u\le K}
>  \ \Longrightarrow\
>  \left(\frac{\sigma}{\sqrt\mu}\sup_{0\le v\le u}B(v)\right)_{0\le u\le K}.
> ```
>
> For $`u\gt 0`$ the right side at time $`u`$ has the law $`\frac{\sigma}{\sqrt\mu}\sqrt u\,|G|`$, where $`G`$ is standard normal. In addition, almost surely,
>
> ```math
> e^tF_{w,U}(t)\longrightarrow\infty,
>  \qquad \frac{\log F_{w,U}(t)}t\longrightarrow-1,
> ```
>
> and
>
> ```math
> \limsup_{t\to\infty}
>  \frac{\log F_{w,U}(t)+t}{\sqrt{2t\log\log t}}
>        =\frac{\sigma}{\sqrt\mu}.
> ```
>
> The measure has correlation dimension one and Hausdorff dimension one, and it has no $`L^2`$ density.

**Theorem** (The full critical window) · `thm:window`

> Keep one finite alphabet $`A\subset[0,1]`$ and the contraction law fixed. Let $`w^{(n)}`$ be any deterministic sequence of nondegenerate probability vectors on $`A`$, and write $`h_n=-\log\sum_b(w_b^{(n)})^2`$. Suppose
>
> ```math
> \sqrt n\,(h_n-\mu)\longrightarrow\theta\in\mathbb R.
> ```
>
> No convergence or smooth dependence of the vectors themselves is needed. Put $`F_n(t)=F_{w^{(n)},U}(t)`$. Then
>
> ```math
> \left(\frac{\log F_n(nu)+nu}{\sqrt n}\right)_{0\le u\le K}
>  \ \Longrightarrow\
>  \left(\sup_{0\le v\le u}
>        \left\lbrace \frac{\sigma}{\sqrt\mu}B(v)-\frac\theta\mu v\right\rbrace
>        \right)_{0\le u\le K}.
> ```
>
> For $`u\gt 0`$, set $`\nu=\sigma/\sqrt\mu`$ and $`d=\theta/\mu`$. The distribution function at time $`u`$, for $`x\ge0`$, is
>
> ```math
> \Phi\left(\frac{x+du}{\nu\sqrt u}\right)
>  -\exp\left(-\frac{2dx}{\nu^2}\right)
>   \Phi\left(\frac{du-x}{\nu\sqrt u}\right),
> ```
>
> where $`\Phi`$ is the standard normal distribution function.

**Theorem** (Exponential blowup law) · `thm:energy`

> Under uniform contractions and \[eq:energy-param\],
>
> ```math
> \varepsilon\log Z_\varepsilon
>        \ \Longrightarrow\ \mathop{\mathrm{Exp}}(2).
> ```
>
> Equivalently, for every $`x\gt 0`$,
>
> ```math
> \lim_{\varepsilon\downarrow0}
>        \mathbb P\lbrace Z_\varepsilon\gt \exp(x/\varepsilon)\rbrace =e^{-2x}.
> ```
>
> If $`q_\alpha(\varepsilon)`$ is any standard lower $`\alpha`$\-quantile of $`Z_\varepsilon`$, $`0\lt \alpha\lt 1`$, then
>
> ```math
> \varepsilon\log q_\alpha(\varepsilon)
>        \longrightarrow-\tfrac12\log(1-\alpha).
> ```
>
> In particular the median density energy has logarithm asymptotic to $`(\log2)/(2\varepsilon)`$. The convergence is uniform over weights on the fixed alphabet. More precisely, if $`\delta`$ is its least separation and $`0\lt \varepsilon\le1/8`$, then
>
> ```math
> \sup_{x\in\mathbb R}\left|\mathbb P\lbrace \varepsilon\log Z_\varepsilon\le x\rbrace
>                    -\mathbb P\lbrace \mathop{\mathrm{Exp}}(2)\le x\rbrace \right|
>  \le 2\varepsilon\log(16\varepsilon^{-7})
>              +\left(8+\frac{\pi^2}{12\delta}\right)\varepsilon.
> ```
>
> In particular the Kolmogorov distance is $`O_\delta(\varepsilon\log(1/\varepsilon))`$.

**Corollary** (Uniform triangular error) · `cor:triangular`

> For the laws of Theorem \[thm:window\], almost surely there is $`C_U\lt \infty`$ such that, for every $`n\ge1`$ and $`t\ge0`$,
>
> ```math
> -h_n-\log2\le\log F_n(t)+t-M_{h_n}(t)
>  \le C_U+2\log(n+1)+5\log(2+t).
> ```

**Corollary** (Observable smoothed energy) · `cor:smoothing`

> Let $`g_t=\mu_{w,U}*\bigl(e^t\mathbf1_{[0,e^{-t}]}\bigr)`$. At $`h=\mu`$,
>
> ```math
> \left(\frac{\log\left\lVert g_{Tu}\right\rVert_2^2}{\sqrt T}\right)_{0\le u\le K}
>        \Longrightarrow
>  \left(\frac\sigma{\sqrt\mu}\sup_{v\le u}B(v)\right)_{0\le u\le K},
> ```
>
> and $`\left\lVert g_t\right\rVert_2^2\to\infty`$ almost surely. The analogous drifted limit holds for the triangular laws of Theorem \[thm:window\].

**Proposition** (Renewal-mean regularity criterion) · `prop:Lq`

> Assume \[eq:bounded-density\]. For each fixed finite digit law and every $`1\lt q\le2`$, almost surely
>
> ```math
> \mu_{w,U}\text{ has an }L^q\text{ density}
>         \quad\Longleftrightarrow\quad H_q(w)\gt \mu.
> ```
>
> For every finite $`q\gt 1`$, including $`q\gt 2`$, the inequality $`H_q(w)\le\mu`$ excludes an $`L^q`$ density almost surely.

**Corollary** (A critical density in every $`L^p`$ below two) · `cor:critical-density`

> For uniform contractions and a finite digit law with $`\sum_bw_b^2=e^{-1}`$, almost surely $`\mu_{w,U}=f_U\,\mathrm d x`$ with
>
> ```math
> f_U\in\bigcap_{1\le p\lt 2}L^p(\mathbb R),\qquad f_U\notin L^2(\mathbb R).
> ```
>
> Its mollified energy has the critical Brownian record law in Corollary \[cor:smoothing\].

**Theorem** (Critical weighted-divisor process) · `thm:arithmetic-critical`

> Assume the prime-predecessor Poisson–Dirichlet theorem. For every bounded continuous functional $`\Psi`$ on $`D([0,1])`$ with the Skorokhod $`J_1`$ topology,
>
> ```math
> \lim_{T\to\infty}\lim_{X\to\infty}
>  \frac{1}{\pi(X)-1}\sum_{\substack{3\le p\le X\\p\ \mathrm{prime}}}
>  \Psi\!\left(u\mapsto\frac{\log F_p(Tu)+Tu}{\sqrt T}\right)
>  =\mathbb E\Psi\!\left(u\mapsto\sup_{0\le s\le u}B(s)\right),
> ```
>
> where $`B`$ is a standard Brownian motion. In particular, for every real $`z`$, the upper and lower iterated prime-density limits of
>
> ```math
> F_p(T)\le\exp(-T+z\sqrt T)
> ```
>
> both equal $`0`$ if $`z\lt 0`$, and $`2\Phi(z)-1`$ if $`z\ge0`$. More explicitly, if $`P_X(T,z)`$ denotes the proportion of these primes satisfying the inequality, then
>
> ```math
> \lim_{T\to\infty}\limsup_{X\to\infty}P_X(T,z)
>  =\lim_{T\to\infty}\liminf_{X\to\infty}P_X(T,z)
>  =\begin{cases}0,&z\lt 0,\\2\Phi(z)-1,&z\ge0.\end{cases}
> ```

**Corollary** (Arithmetic critical window) · `cor:arithmetic-window`

> Fix $`\theta\in\mathbb R`$. For all sufficiently large integers $`n`$, replace $`x_*`$ in \[eq:critical-weights\] by
>
> ```math
> x_{n,\theta}=\frac{1+\sqrt{6\exp(-1-\theta/\sqrt n)-2}}{3}.
> ```
>
> Define $`F_{p,n,\theta}`$ by \[eq:prime-collision\] with these weights. Then the iterated law, first $`X\to\infty`$ and then $`n\to\infty`$, of
>
> ```math
> u\longmapsto\frac{\log F_{p,n,\theta}(nu)+nu}{\sqrt n}
> ```
>
> is the law of $`\sup_{0\le s\le u}(B(s)-\theta s)`$. At $`u=1`$ its distribution function is, for $`z\ge0`$,
>
> ```math
> G_\theta(z)=\Phi(z+\theta)-e^{-2\theta z}\Phi(\theta-z),
> ```
>
> and is zero for $`z\lt 0`$. For indicator events, the assertion has the same upper/lower-envelope interpretation as the theorem.

<sub>Also in `papers/critical_collision_laws.tex`, not listed: 1 example, 8 lemmas.</sub>

### proveit_rank_and_enclosure_2026-12-01

**Exact rank spectra and growth slopes in real multiquadratic extensions — Sparse total ranks, five subfield ranks, and a dyadic local test** — [`papers/rank_spectrum.tex`](packages/number-theory/proveit_rank_and_enclosure_2026-12-01/papers/rank_spectrum.tex)

**The sharp regularity threshold for Hilbert–Schmidt ellipsoid enclosure — A weighted Dini criterion, its exact logarithmic boundary, and flat counterexamples in every critical even dimension** — [`papers/sharp_modulus.tex`](packages/number-theory/proveit_rank_and_enclosure_2026-12-01/papers/sharp_modulus.tex)

Package notes: [`README.md`](packages/number-theory/proveit_rank_and_enclosure_2026-12-01/README.md).

#### `papers/rank_spectrum.tex`

**Theorem** (Complete total-rank classification) · `thm:rank`

> Accept the repository rank-pattern theorem stated as Input \[inp:R\]. Then the following hold for every $`r\ge3`$.
>
> **1\.** Every minimal pair $`(E,K)`$ with $`[K:\mathbb Q]=D_r`$ satisfies
>
> ```math
> \mathop{\mathrm{rank}} E(K)=\mathop{\mathrm{ord}}_{s=1}L(E/K,s)\in\mathcal S_r.
> ```
>
> **2\.** Every element of $`\mathcal S_r`$ occurs. Each can occur in infinitely many collectively linearly disjoint degree-$`D_r`$ extensions for a fixed curve, with full BSD over every intermediate field of each extension.
>
> **3\.** For either $`c\in\lbrace 0,1\rbrace`$, the source's single universal curve $`E_{r,c}/\mathbb Q`$, of base rank $`c`$, realizes exactly
>
> ```math
> \mathcal S_{r,c}:=(\mathcal S_r\setminus\lbrace 0,D_r\rbrace )\cup\lbrace cD_r\rbrace
> ```
>
> as its possible total ranks in this regime. Thus $`|\mathcal S_r|=4h_r+1`$ and $`|\mathcal S_{r,c}|=4h_r`$.

**Theorem** (Bias spectrum of a quadratic plus one decomposable cubic) · `thm:boolean`

> For $`r\ge3`$,
>
> ```math
> \lbrace \mathop{\mathrm{bias}}(q):q\in\mathcal C_r\rbrace =\mathcal B_r.
> ```

**Corollary** (Optimal divisibility and central gap) · `cor:divisor`

> For $`r\ge3`$ put $`g_r=2^{\lfloor r/2\rfloor-1}`$. Every total rank in Theorem \[thm:rank\] is divisible by $`g_r`$. This is the greatest common divisor of all possible total ranks, even with either prescribed base rank $`c`$. Moreover either $`R=D_r/2`$ or
>
> ```math
> |R-D_r/2|\ge g_r,
> ```
>
> and equality occurs on both sides for either base rank.

**Corollary** (An isolated first nonzero rank) · `cor:first`

> If $`0\lt R\lt D_r/4`$ in the same setting, then $`R=D_r/8`$. If $`3D_r/4\lt R\lt D_r`$, then $`R=7D_r/8`$.

**Proposition** (Ranks forcing a cubic term) · `prop:cubic`

> Define the quadratic-only bias spectrum
>
> ```math
> \mathcal B_r^{(2)}
>    =\lbrace 0\rbrace \cup\lbrace \pm2^{-k}:0\le k\le\lfloor r/2\rfloor\rbrace .
> ```
>
> These are exactly the biases of quadratic Boolean functions. Consequently an attainable total rank forces its root-sign pattern to have degree three exactly when its bias lies in
>
> ```math
> \lbrace \pm3\cdot2^{-k}:2\le k\le h_r\rbrace
>  \quad\cup\quad
>  \begin{cases}
>    \lbrace \pm2^{-h_r}\rbrace ,&r\text{ odd},\\
>    \varnothing,&r\text{ even}.
>  \end{cases}
> ```
>
> Here *forces* means that no quadratic pattern has that rank.

**Theorem** (A global-rank test for the dyadic completion) · `thm:dyadic`

> Let $`(E,K)`$ satisfy the minimal-constituent hypothesis. If the bias $`1-2\mathop{\mathrm{rank}} E(K)/[K:\mathbb Q]`$ belongs to \[eq:cubicdetect\], then for every place $`w`$ of $`K`$ above $`2`$,
>
> ```math
> [K_w:\mathbb Q_2]=8.
> ```
>
> Equivalently, $`K_w`$ is the compositum of all quadratic extensions of $`\mathbb Q_2`$. Every detecting rank in \[eq:cubicdetect\] is attained.

**Theorem** (Five ranks in all largest proper subfields) · `walsh:five-subfields`

> Let $`K/\mathbb Q`$ be a totally real multiquadratic extension of degree $`D=2^r`$, with $`r\ge1`$, and let $`E/\mathbb Q`$ be in the minimal-constituent regime of the imported classification theorem. Write
>
> ```math
> R=\mathop{\mathrm{rank}} E(K).
> ```
>
> Then
>
> ```math
> \#\lbrace \mathop{\mathrm{rank}} E(F):\mathbb Q\subseteq F\subset K,\ [K:F]=2\rbrace \le5.
> ```
>
> In fact the ranks are contained in a translate of one of the sets $`\lbrace 0,\pm h,\pm3h\rbrace`$, $`\lbrace 0,\pm h,\pm2h\rbrace`$ or $`\lbrace 0,\pm h\rbrace`$, centered at $`R/2`$. Here $`h=2^j`$ for an integer $`j\ge-1`$; only the integer-valued levels that actually occur are included.
>
> For every $`r\ge4`$ and every prescribed base rank $`c\in\lbrace 0,1\rbrace`$, the bound five is attained. More explicitly, put $`m=2^{r-4}`$. For the fixed curve $`E_{r,c}`$ supplied by the imported realization theorem, infinitely many collectively linearly disjoint extensions $`K/\mathbb Q`$ of degree $`D`$ have
>
> ```math
> \mathop{\mathrm{rank}} E_{r,c}(K)=D/2
> ```
>
> and the following exact distribution among their $`D-1`$ index-two subfields:
>
> ```math
> \begin{array}{c|ccccc}
>  \text{rank}&2m&3m&4m&5m&6m\\ \hline
>  c=0&1&6&D-11&2&1\\
>  c=1&1&2&D-11&6&1.
> \end{array}
> ```
>
> Every constituent twist has analytic and algebraic rank zero or one, and full BSD holds over every intermediate field in these realizations.

**Theorem** (Complete eventual slope law) · `thm:towernecessity`

> Fix $`E/\mathbb Q`$. Suppose all but finitely many squareclasses $`d\in V_\infty`$ have
>
> ```math
> \mathop{\mathrm{rank}} E^{(d)}(\mathbb Q)=\mathop{\mathrm{ord}}_{s=1}L(E^{(d)},s)\in\lbrace 0,1\rbrace .
> ```
>
> There are a finite subfield $`K_0\subset K_\infty`$, a slope $`\beta\in\mathcal S_\infty`$, and integers $`C_{\rm alg},C_{\rm an}`$ such that for *every* finite $`K_0\subseteq L\subset K_\infty`$,
>
> ```math
> \begin{aligned}
> \mathop{\mathrm{rank}} E(L)&=\beta[L:\mathbb Q]+C_{\rm alg},\\
>  \mathop{\mathrm{ord}}_{s=1}L(E/L,s)&=\beta[L:\mathbb Q]+C_{\rm an}.
> \end{aligned}
> ```
>
> If every constituent is minimal, then both constants are zero. The slope is uniquely determined. In particular, along any increasing exhaustion of $`K_\infty`$ by finite subfields, normalized rank is eventually $`\beta+C_{\rm alg}/[L:\mathbb Q]`$.

**Theorem** (Every slope occurs in a full-BSD tower) · `thm:towersufficient`

> Assume Inputs \[inp:R\] and \[inp:GB\]. For every $`\beta\in\mathcal S_\infty`$ there are an elliptic curve $`E/\mathbb Q`$ and a nested infinite totally real multiquadratic extension $`K_\infty/\mathbb Q`$ with:
>
> **1\.** every rational quadratic constituent minimal and satisfying full BSD;
>
> **2\.** full BSD for $`E`$ over every finite subfield of $`K_\infty`$;
>
> **3\.** a finite $`K_0\subset K_\infty`$ such that for every finite $`K_0\subseteq L\subset K_\infty`$,
>
> ```math
> \mathop{\mathrm{rank}} E(L)=\mathop{\mathrm{ord}}_{s=1}L(E/L,s)=\beta[L:\mathbb Q].
> ```
>
> If $`0\lt \beta\lt 1`$, either base rank $`c=0`$ or $`c=1`$ can be prescribed. For $`\beta=0`$ and $`\beta=1`$ the construction has respectively base rank zero and one.

**Theorem** (Succinct exact histogram) · `histogram:algorithm`

> Let $`r\ge1`$. Given the coefficients over $`\mathbb F_2`$ of a quadratic polynomial $`Q`$ and three homogeneous linear forms $`A,B,C`$ on $`\mathbb F_2^r`$, there is a deterministic algorithm, polynomial in $`r`$, that computes
>
> ```math
> \bigl\lbrace (h,N_h):
>    N_h=\#\lbrace U\le\mathbb F_2^r:\dim U=r-1,\ \sum_{x\in U}q(x)=h\rbrace \gt 0\bigr\rbrace ,
>  \qquad q=Q+ABC.
> ```
>
> The output has at most five entries. Its counts sum to $`2^r-1`$. The algorithm also computes $`\mathop{\mathrm{wt}}(q)`$ and the complete Walsh-value histogram. It evaluates at most $`584`$ quadratic Gauss sums, in at most $`3r`$ variables each, together with polynomial-time linear algebra over $`\mathbb F_2`$ and rational linear algebra of order at most five. Its working space is polynomial in $`r`$.
>
> Under the imported arithmetic classification, this gives the complete rank distribution among all index-two subfields from the succinct constituent-pattern coefficients. The input is this Boolean description; the algorithm does not decide whether an arbitrary elliptic curve and number field satisfy the minimal-constituent hypothesis.

**Proposition** (Exact weight evaluation) · `prop:algorithm`

> Given the coefficients of $`Q`$ and the linear forms $`A,B,C`$ for $`q=Q+ABC`$ on $`\mathbb F_2^r`$, its integer weight can be computed using $`O(r^3)`$ field operations over $`\mathbb F_2`$, followed by a constant number of operations on integers of $`O(r)`$ bits.

<sub>Also in `papers/rank_spectrum.tex`, not listed: 3 accepted inputs, 1 definition, 4 lemmas, 5 remarks.</sub>

#### `papers/sharp_modulus.tex`

**Theorem** (Sharp criterion and uniform cost) · `thm:main`

> For each $`m\ge1`$ and $`1\lt D\lt 2`$ there are constants $`0\lt c_{m,D}\le C_{m,D}\lt \infty`$ such that every modulus in Definition \[def:modulus\] satisfies, in the extended nonnegative reals,
>
> ```math
> c_{m,D}\bigl(1+\mathcal J(\omega)\bigr)
>  \le \mathfrak E_m(\omega)
>  \le C_{m,D}\bigl(1+\mathcal J(\omega)\bigr).
> ```
>
> If $`\mathcal J(\omega)\lt \infty`$, every $`f`$ with $`M=M_m(f)\lt \infty`$ and $`K=[D^m f]_{\omega}\lt \infty`$ obeys
>
> ```math
> \mathcal E_2(f(Q_d))\le C_{m,D}\bigl(M+K\mathcal J(\omega)\bigr).
> ```
>
> Consequently the following are equivalent:
>
> **(i)** $`\mathcal J(\omega)\lt \infty`$;
>
> **(ii)** $`\mathfrak E_m(\omega)\lt \infty`$;
>
> **(iii)** every $`C^m`$ map with $`[D^m f]_{\omega}\lt \infty`$ has image in some Hilbert–Schmidt ellipsoid.

**Theorem** (Flat null-intersection obstruction) · `thm:flat`

> Suppose $`\mathcal J(\omega)=\infty`$. For every $`\varepsilon\gt 0`$ there is a $`C^m`$ embedding
>
> ```math
> G:Q_d\longrightarrow\mathbb R^d\oplus\ell^2
> ```
>
> such that, with $`\iota(x)=(x,0)`$,
>
> ```math
> \begin{aligned}
> \left\lVert G-\iota\right\rVert_{C^m}&\lt \varepsilon,\\
>  \left\langle DG(x)v,DG(x)w\right\rangle&=\left\langle v,w\right\rangle
>        \quad(x\in Q_d,\ v,w\in\mathbb R^d),\\
>  [D^mG]_{\omega}&\lt \varepsilon,\\
>  |G^{-1}(E)|&=0
>        \quad\text{for every translated Hilbert--Schmidt ellipsoid }E.
> \end{aligned}
> ```
>
> Here $`|\cdot|`$ is $`d`$\-dimensional Lebesgue measure. By \[eq:flat\], it is also the intrinsic volume measure on the embedded cube. In particular, no countable union of Hilbert–Schmidt ellipsoids covers the image up to positive intrinsic volume.

**Proposition** (Exact cost and null intersections) · `prop:exact`

> For every $`d\ge1`$,
>
> ```math
> \mathcal E_2(F_c(Q_d))=\sqrt2\sum_{k\in I}c_k.
> ```
>
> If the sum diverges, then $`|F_c^{-1}(E)|=0`$ for every translated Hilbert–Schmidt ellipsoid $`E`$.

**Corollary** (Complete logarithmic phase line) · `cor:logs`

> In every critical dimension $`d=2m`$, all $`C^m`$ maps with $`m`$th derivative modulus $`O(\omega_{\alpha,\beta})`$ admit Hilbert–Schmidt ellipsoid enclosure exactly in the parameter region
>
> ```math
> \boxed{\quad\alpha\gt \tfrac12
>       \quad\text{or}\quad
>        \alpha=\tfrac12\ \text{and}\ \beta\gt 1.\quad}
> ```
>
> For every parameter pair outside this region, Theorem \[thm:flat\] supplies arbitrarily small flat $`C^m`$ perturbations of the inclusion with that derivative-modulus bound and null intersection with every Hilbert–Schmidt ellipsoid.

**Corollary** (Blowup at the critical exponent) · `cor:blowup`

> For each fixed $`m\ge1`$, uniformly for $`1/2\lt \alpha\le1`$,
>
> ```math
> \mathfrak E_m(\omega_\alpha)
>        \asymp_m\frac{1}{\alpha-1/2}.
> ```

<sub>Also in `papers/sharp_modulus.tex`, not listed: 1 definition, 6 lemmas, 2 remarks.</sub>

### quadratic_preimage_trees

**How often does a prime see a prescribed quadratic preimage tree?** — [`arboreal.tex`](packages/number-theory/quadratic_preimage_trees/arboreal.tex)

Package notes: [`README.txt`](packages/number-theory/quadratic_preimage_trees/README.txt).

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
> Both conclusions concern the entire tree, with no cutoff in its height. The upper estimate for orbit primes in Theorem \[thm:primes\], including its two consequences, holds for every such $`c`$, with constants also depending on $`c`$.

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

> If $`n=n(X)\to\infty`$ and $`n=o(\sqrt{\log X})`$, then, under the assumptions of Theorem \[thm:main\],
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

### quartic_integral_points

**Universal integral-point complexity on smooth quartics with weak approximation — Finite fibers, noncomputable bounds, and $`\Sigma^0_2`$\-complete finiteness** — [`paper.tex`](packages/number-theory/quartic_integral_points/paper.tex)

Package notes: [`README.md`](packages/number-theory/quartic_integral_points/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Single-fold representation, assumed) `thm:input`.

**Theorem** (Finite-fiber transfer) · `thm:main`

> Assume the single-fold representation theorem (Theorem \[thm:input\]). For every r.e. relation $`S\subseteq\mathbb N^d\times\mathbb N^k`$, $`d,k\ge1`$, there is an integer $`N`$ and a total computable map $`a\mapsto F_a\in\mathbb Z[z_1,\ldots,z_N]`$ of total degree exactly four, such that, writing $`\mathcal X_a=V(F_a)`$ over $`\mathbb Z`$ and $`X_a=(\mathcal X_a)_{\mathbb Q}`$:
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

> Under the same assumption there is a fixed ambient dimension and a computable family of quartics satisfying (i)–(iii) of Theorem \[thm:main\], in which:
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

### rank_flag_census

**An exact rank census of multiquadratic fields and their twists — All intermediate degrees, rank-constrained flags, and fixed-parameter counting of marked quadratic restrictions** — [`paper.tex`](packages/number-theory/rank_flag_census/paper.tex)

Package notes: [`README.md`](packages/number-theory/rank_flag_census/README.md).

**Theorem** (All-degree arithmetic census) · `thm:arith`

> Assume the rank-pattern theorem above. Given the succinct coefficients of $`q=Q+ABC`$ for a minimal pair of degree $`2^r`$, there is a deterministic algorithm, polynomial in $`r`$, which computes all the following exact quantities.
>
> **1\.** For every $`0\le k\le r`$ and every attained integer rank $`h`$, the number
>
> ```math
> N_{k,h}=\#\lbrace U\le V:\dim U=k,\ R(U)=h\rbrace .
> ```
>
> **2\.** For every $`k,h`$, the number of pairs consisting of a degree-$`2^k`$ intermediate field and an inherited quadratic twist class of rank $`h`$:
>
> ```math
> \widetilde N_{k,h}=\#\lbrace a+U:\dim U=k,\ R(a+U)=h\rbrace .
> ```
>
> **3\.** The number of complete nested field flags with prescribed ranks, rank intervals, or any polynomial-time decidable conditions on ranks at individual degrees and consecutive pairs of degrees. The same holds for nested affine flags (compatible twist classes). Counts for flags with only specified degrees and rank constraints at those degrees also take polynomial time.
>
> **4\.** If the corresponding count is positive, exactly uniform sampling of a constrained flag, using an expected polynomial number of random bits and bit operations. In linear mode it returns subspace bases and hence defining squareclasses for the fields; in affine mode it also returns the coset representatives.
>
> The number of distinct attained ranks over all degrees together is counted with multiplicities of the degrees by $`O((r+1)^2)`$ nonzero histogram entries. Each Boolean instance, and therefore its entire census and flag law, is simultaneously realized by the accepted universality theorem, with the stated full BSD conclusion for the original curve over all subfields. The algorithm is in the succinct-pattern model, not a general algorithm for computing ranks of arbitrary elliptic curves.

*Proof uses an imported input. Algorithm follows from the fixed-parameter theorem; arithmetic realization assumes the accepted rank-pattern theorem (Goldfeld density, full BSD inputs), stated as "Assume".*

**Theorem** (Fixed-parameter restriction and flag census) · `thm:fpt`

> For the function \[eq:general\] on $`\mathbb F_2^r`$, the linear and affine weight histograms at all dimensions, and the constrained flag counts and conditional sampling of Theorem \[thm:arith\], are computable in $`2^{O(t^2+t)}(r+1)^{O(1)}`$ bit operations (expected for sampling), with the time to evaluate any specified predicates included. The algorithm constructs at most $`2^{O(t^2+t)}(r+1)^2`$ states with at most $`12\,2^{3t+1}`$ weighted outgoing alternatives per state. Thus there are at most $`2^{O(t^2+t)}(r+1)^2`$ histogram entries across all dimensions. No arithmetic assumptions enter this theorem.

<sub>Also in `paper.tex`, not listed: 1 definition, 2 lemmas.</sub>

### rank_fluctuations_2026-12-01

**Rank fluctuations invisible to every moment — An exact census of ranks over intermediate fields, two different arithmetic limit laws, and rigidity for a fixed curve** — [`rank_fluctuations.tex`](packages/number-theory/rank_fluctuations_2026-12-01/rank_fluctuations.tex)

Package notes: [`README.md`](packages/number-theory/rank_fluctuations_2026-12-01/README.md).

**Theorem** (Actual ranks with moment-indeterminate fluctuations) · `thm:main`

> Assume the rank-pattern realization theorem stated in \[input:realization\]. For every $`m\ge1`$ there are an elliptic curve $`E_m/\mathbb Q`$, of base rank zero, and infinitely many collectively linearly disjoint totally real multiquadratic extensions $`K_m/\mathbb Q`$ of degree $`2^{2m}`$ such that the following assertions hold for each chosen $`K_m`$.
>
> **(i)** The intermediate fields are indexed by subspaces $`U\le V_m`$, with
>
> ```math
> [F_U:\mathbb Q]=2^{\dim U},\qquad
>  R(U):=\mathop{\mathrm{rank}} E_m(F_U)
>        =\mathop{\mathrm{ord}}_{s=1}L(E_m/F_U,s)
>        =\sum_{u\in U}q_m(u).
> ```
>
> Full BSD, including finiteness of the Tate–Shafarevich group, holds over every $`F_U`$.
>
> **(ii)** Choose $`F_U`$ uniformly from *all* degree-$`2^k`$ intermediate fields. Put $`c=2m-k`$ and
>
> ```math
> Z_{m,k}=2^{1-k/2}\bigl(R(U)-2^{k-1}\bigr).
> ```
>
> Its exact finite distribution is given by \[thm:census\]. If $`\min(k,c)\to\infty`$ and $`k\equiv\varepsilon\pmod2`$, then
>
> ```math
> \mathcal L(Z_{m,k})\longrightarrow\mu_\varepsilon
>  \quad\hbox{in total variation}.
> ```
>
> Every fixed absolute moment converges as well.
>
> **(iii)** Both limiting distributions have the same entire moment sequence:
>
> ```math
> \int z^{2h}\,d\mu_\varepsilon(z)=\prod_{j=1}^{h-1}(1+2^j)\quad(h\ge1),
>  \qquad
>  \int z^{2h+1}\,d\mu_\varepsilon(z)=0\quad(h\ge0).
> ```
>
> They are different distributions. With $`\kappa=C P_\infty\gt 0`$,
>
> ```math
> \mu_0(\lbrace 0\rbrace )=\frac{1-\kappa}{2}
>      =0.4394378959987\ldots,\qquad
>  \mu_1(\lbrace 0\rbrace )=\frac{1+\kappa}{2}
>      =0.5605621040013\ldots.
> ```
>
> In particular the sequence $`Z_{m,m}`$, for $`m=1,2,\ldots`$, has convergent moments of every order but has no weak limit.
>
> **(iv)** Orthogonally paired subfields obey the exact identity
>
> ```math
> Z(U)=Z(U^\perp),\qquad
>  R(U)=2^{k-1}-2^{m-1}+2^{k-m}R(U^\perp).
> ```
>
> Here $`Z(W)`$ uses the normalization appropriate to $`\dim W`$.

**Theorem** (A uniform finite model for every subfield degree) · `thm:quant`

> For the fields in \[thm:main\], set
>
> ```math
> \ell=\min(k,2m-k),\qquad b=\max(k,2m-k).
> ```
>
> For $`m\ge1`$ and $`0\le k\le2m`$,
>
> ```math
> d_{\mathrm{TV}}\bigl(\mathcal L(Z_{m,k}),\nu_\ell\bigr)
>  \le \min\lbrace 1,\sqrt2\,2^{-b/2}+2^{-b}\rbrace .
> ```
>
> For $`\ell=0`$ the distributions are exactly equal. Thus, if $`\ell`$ is fixed and $`m\to\infty`$, the limiting law is the finite quadratic law $`\nu_\ell`$. If $`\ell\to\infty`$ with fixed parity, the limit is the corresponding law in \[thm:main\].

**Proposition** (Exact complement duality) · `prop:duality`

> If $`\dim U=k`$, then
>
> ```math
> S(U)=2^{k-m}S(U^\perp).
> ```
>
> Consequently \[eq:duality-main\] holds, and the distributions of $`Z_{m,k}`$ and $`Z_{m,2m-k}`$ are identical.

**Proposition** (Exact mean for the full subfield ensemble) · `prop:mean`

> With $`c=2m-k`$,
>
> ```math
> \mathbb E Z_{m,k}=-\frac{2^{k/2}+2^{c/2}}{2^m+1}.
> ```

**Theorem** (Uniform quadratic coefficients) · `thm:restriction`

> Choose a uniformly random injective linear map $`T:\mathbb F_2^k\to V_m`$, where $`c=2m-k\ge1`$. The law of $`q_m\circ T`$ on $`\mathcal Q_k`$ satisfies
>
> ```math
> d_{\mathrm{TV}}\bigl(\mathcal L(q_m\circ T),\mathop{\mathrm{Unif}}(\mathcal Q_k)\bigr)
>  \le\sqrt2\,2^{-c/2}+2^{-c}.
> ```

**Theorem** (Exact census) · `thm:census`

> Let $`m\ge0`$, $`0\le k\le2m`$, and $`c=2m-k`$. For every integer
>
> ```math
> d\equiv k\pmod2,\qquad 0\le d\le\min(k,c),
> ```
>
> set $`s=(k-d)/2`$, $`t=(c-d)/2`$, and define
>
> ```math
> \begin{aligned}
> I(m,d)&=\prod_{i=0}^{d-1}
>        \frac{2^{2(m-i)}-1}{2^{d-i}-1},
>        \\
>  T_d&=I(m,d)\frac{\mathsf S(m-d)}{\mathsf S(s)\mathsf S(t)},
>        \\
>  a_d&=\frac{2^{m-d}+1}{2^m+1},
>        \\
>  b_{d,\varepsilon}
>     &=\frac{(2^s+\varepsilon)(2^t+\varepsilon)}
>             {2(2^{s+t}+1)}
>        \qquad(\varepsilon\in\lbrace +1,-1\rbrace ).
> \end{aligned}
> ```
>
> Then $`T_d`$ is the number of $`k`$\-subspaces $`U\le V`$ with $`\dim\mathop{\mathrm{rad}}(B|_U)=d`$. For each admissible $`d`$ and each sign $`\varepsilon`$, the number of such subspaces with rank
>
> ```math
> R(U)=\frac{2^k-\varepsilon2^{d+s}}2
> ```
>
> is exactly
>
> ```math
> \#\left\lbrace U\in\mathop{\mathrm{Gr}}_k(V):
>        R(U)=\frac{2^k-\varepsilon2^{d+s}}2\right\rbrace
>        =T_d a_d b_{d,\varepsilon}.
> ```
>
> When $`k\ge1`$, the number with $`R(U)=2^{k-1}`$ is
>
> ```math
> \#\lbrace U\in\mathop{\mathrm{Gr}}_k(V):R(U)=2^{k-1}\rbrace
>        =\sum_{\substack{0\le d\le\min(k,c)\\d\equiv k\ (2)}}
>                        T_d(1-a_d).
> ```
>
> These are all possibilities, and their counts sum to $`\genfrac{[}{]}{0pt}{}{2m}{k}_{\!2}`$.
>
> The formulas include $`s=0`$ and $`t=0`$: in either case $`b_{d,+1}=1`$ and $`b_{d,-1}=0`$. For $`k=0`$, the unique subspace has $`S(U)=1`$ and $`R(U)=0`$; the right side of \[eq:zero-count\] is zero. For $`k=2m`$, the unique subspace has $`S(U)=2^m`$ and $`R(U)=(2^{2m}-2^m)/2`$.

**Corollary** (Exact histogram and sampling) · `cor:census-algorithm`

> Given $`m,k`$, the entire census in Theorem \[thm:census\] can be computed in time polynomial in $`m+1`$, using arbitrary-precision integer arithmetic. The histogram has $`O(m+1)`$ entries and can be sampled exactly in polynomial expected bit time using $`O(m^2+1)`$ expected fair random bits.

**Theorem** (Exact transverse-field model) · `thm:transverse`

> Assume Input \[input:realization\]. For every integer $`k\ge1`$, there are an elliptic curve $`E_k/\mathbb Q`$ and a totally real multiquadratic extension $`K_k/\mathbb Q`$ of degree $`2^{2k}`$ with the following properties. Its character space admits coordinates
>
> ```math
> V=\mathbb F_2^k\oplus\mathbb F_2^k,\qquad q(x,y)=x\cdot y,
> ```
>
> in which $`q`$ gives the analytic and algebraic ranks of all the quadratic-character constituents. For $`M\in M_k(\mathbb F_2)`$, put
>
> ```math
> U_M=\lbrace (x,Mx):x\in\mathbb F_2^k\rbrace ,\qquad F_M=F_{U_M}.
> ```
>
> The $`2^{k^2}`$ fields $`F_M`$ are distinct, each has degree $`2^k`$, and full BSD holds over each of them. Moreover,
>
> ```math
> \mathop{\mathrm{rank}} E_k(F_M)=\#\lbrace x\in\mathbb F_2^k:x^{\mathsf T}Mx=1\rbrace .
> ```
>
> For uniform $`M`$, the polynomial $`x^{\mathsf T}Mx`$ is uniform among all Boolean polynomials of degree at most two with zero constant term.

**Proposition** (Exact finite quadratic distribution) · `prop:finite-quadratic`

> For $`0\le d\le k`$ with $`d\equiv k\pmod2`$, put
>
> ```math
> p_{k,d}
>  =2^{-d(d-1)/2}
>    \frac{\displaystyle\prod_{i=d+1}^{k}(1-2^{-i})}
>         {\displaystyle\prod_{j=1}^{(k-d)/2}(1-2^{-2j})}
>  =2^{-d(d-1)/2}\frac{P_k}{P_dH_{(k-d)/2}}.
> ```
>
> For other $`d`$, put $`p_{k,d}=0`$. These numbers sum to one, and for $`\eta\in\lbrace -1,1\rbrace`$,
>
> ```math
> \begin{aligned}
> \mathbb P(W_k=\eta 2^{d/2})
>    &=p_{k,d}\,2^{-d-1}
>        \bigl(1-\eta\,2^{-(k-d)/2}\bigr),
>        \\
>  \mathbb P(W_k=0)
>    &=\sum_d p_{k,d}(1-2^{-d}).
> \end{aligned}
> ```
>
> In particular, $`\mathbb E W_k=-2^{-k/2}`$.

**Proposition** (The two limit distributions) · `prop:parity-limits`

> As $`\ell\to\infty`$ with $`k\equiv\varepsilon\pmod2`$,
>
> ```math
> \mathcal L(Z(U))\longrightarrow\mu_\varepsilon
>  \quad\hbox{in total variation}.
> ```
>
> Also $`\mathcal L(W_k)\to\mu_\varepsilon`$ in total variation along $`k\equiv\varepsilon\pmod2`$. Here $`\mu_\varepsilon`$ is exactly the law in \[eq:limit-atoms\]–\[eq:limit-zero\]. Every fixed polynomial moment converges in both assertions.

**Proposition** (Moment rates in the full Grassmannian) · `prop:moment-rates`

> Let $`\ell=\min(k,2m-k)`$. For every fixed integer $`h\ge1`$,
>
> ```math
> \mathbb E Z(U)^{2h}
>  =\prod_{j=1}^{h-1}(1+2^j)+O_h(2^{-\ell}).
> ```
>
> For every fixed integer $`h\ge0`$,
>
> ```math
> \mathbb E Z(U)^{2h+1}=O_h(2^{-\ell/2}).
> ```
>
> The implied constants depend only on $`h`$. In addition,
>
> ```math
> d_{\mathrm{TV}}\bigl(\mathcal L(Z(U)),\mu_{k\bmod2}\bigr)
>  =O(2^{-\ell/2})
> ```
>
> with an absolute implied constant.

**Theorem** (A finite-quotient concentration theorem) · `thm:finite-quotient`

> Let $`V`$ and $`H`$ be vector spaces over $`\mathbb F_2`$, of dimensions $`n`$ and $`d`$, and let $`\pi:V\to H`$ be surjective. Let $`h:H\to\lbrace 0,1\rbrace`$, put $`q=h\circ\pi`$, and define the integer sums
>
> ```math
> R(W)=\sum_{x\in W}q(x)\qquad(W\le V).
> ```
>
> Choose $`U`$ uniformly among the $`k`$\-dimensional subspaces of $`V`$, where $`0\le k\le n`$.
>
> If $`k\ge d`$, then
>
> ```math
> \mathbb P\bigl(\pi(U)=H\bigr)
>  =
>  \frac{2^{d(n-k)}\genfrac{[}{]}{0pt}{}{n-d}{k-d}_{\!2}}{\genfrac{[}{]}{0pt}{}{n}{k}_{\!2}}
>  =
>  \prod_{i=0}^{d-1}
>  \frac{1-2^{i-k}}{1-2^{i-n}}.
> ```
>
> If $`k\lt d`$, this probability is zero. For $`d=0`$, the empty product in \[eq:quotient-surjectivity\] is one, including $`n=k=0`$.
>
> Whenever $`\pi(U)=H`$, one has
>
> ```math
> R(U)=2^{k-d}\sum_{a\in H}h(a)=2^{k-n}R(V).
> ```
>
> For $`n\ge1`$ and every $`0\le k\le n`$,
>
> ```math
> \mathbb P\bigl(R(U)\ne 2^{k-n}R(V)\bigr)
>  \le
>  (2^d-1)\frac{2^{n-k}-1}{2^n-1}
>  \le (2^d-1)2^{-k}.
> ```
>
> For $`n=0`$, the exceptional probability is zero.

**Corollary** (Fixed-curve exact proportionality) · `cor:fixed-curve`

> Fix an elliptic curve $`E/\mathbb Q`$. Let $`S_E`$ be its set of odd primes of bad reduction and put
>
> ```math
> M_E=3+2|S_E|.
> ```
>
> Let $`K/\mathbb Q`$ be a totally real multiquadratic extension of degree $`2^n`$ such that every quadratic-character constituent has matching analytic and Mordell–Weil rank in $`\lbrace 0,1\rbrace`$. Choose $`F`$ uniformly among *all* degree-$`2^k`$ intermediate fields, $`0\le k\le n`$. Under Input \[input:local\],
>
> ```math
> \mathbb P\bigl(\mathop{\mathrm{rank}} E(F)\ne 2^{k-n}\mathop{\mathrm{rank}} E(K)\bigr)
>  \le (2^{M_E}-1)2^{-k}.
> ```
>
> For $`n=0`$, the exceptional probability is zero. The estimate is uniform in $`K`$ and $`n`$.

**Proposition** (Necessary growth of bad reduction) · `prop:bad-prime-growth`

> Suppose that an elliptic curve $`E/\mathbb Q`$ realizes the constituent-rank pattern
>
> ```math
> q(x,y)=\sum_{i=1}^{m}x_i y_i
>  \qquad\text{on }\mathbb F_2^m\oplus\mathbb F_2^m
> ```
>
> in the preceding minimal-constituent regime. Then
>
> ```math
> 2m\le 3+2|S_E|,
>  \qquad\text{and hence}\qquad |S_E|\ge m-1.
> ```

<sub>Also in `rank_fluctuations.tex`, not listed: 2 accepted inputs, 3 lemmas.</sub>

### rank_spectra_and_operator_bounds_2026-12-01

**A single numerical-range constant for operator divided differences** — [`papers/divided_differences.tex`](packages/number-theory/rank_spectra_and_operator_bounds_2026-12-01/papers/divided_differences.tex)

**Exact rank spectra and optimal rank-query reconstruction — Elliptic curves over real multiquadratic fields, decomposable cubic patterns, and all intermediate fields** — [`papers/rank_spectra.tex`](packages/number-theory/rank_spectra_and_operator_bounds_2026-12-01/papers/rank_spectra.tex)

Package notes: [`README.md`](packages/number-theory/rank_spectra_and_operator_bounds_2026-12-01/README.md).

#### `papers/divided_differences.tex`

**Theorem** (A single constant at every order) · `thm:main`

> Let $`k\ge0`$, let $`T_0,\ldots,T_k\in M_n(\mathbb C)`$ be pairwise commuting, and set
>
> ```math
> K=\mathop{\mathrm{conv}}\left(\bigcup_{j=0}^kW(T_j)\right).
> ```
>
> Let $`F`$ take values in $`M_r(\mathbb C)`$ and be holomorphic on an open neighborhood of $`K`$. Under \[eq:cc\], its jointly evaluated divided difference satisfies
>
> ```math
> \bigl\|F^{[k]}(T_0,\ldots,T_k)\bigr\|
>  \le \frac{2}{k!}\max_{z\in K}\|F^{(k)}(z)\|.
> ```
>
> The constant $`2`$ is optimal for each fixed $`k`$, already for scalar-valued polynomials and $`2\times2`$ base matrices.

**Proposition** (Operator Hermite–Genocchi formula) · `prop:genocchi`

> Under the hypotheses of Theorem \[thm:main\],
>
> ```math
> \mathfrak D_k(F;T_0,\ldots,T_k)
>  =\int_{\Delta_k}F^{(k)}[S_t]\,\mathrm d t.
> ```

**Corollary** (Independent tensor factors) · `cor:tensor`

> Let $`A_j`$ act on $`H_j=\mathbb C^{n_j}`$, without any commutation assumption between the different matrices. Define the tensorized divided difference by
>
> ```math
> Q_k(F;A_0,\ldots,A_k)
>  =\frac{1}{2\pi i}\int_\Gamma
>  \bigotimes_{j=0}^k(zI-A_j)^{-1}\otimes F(z)\,\mathrm d z.
> ```
>
> For $`K=\mathop{\mathrm{conv}}(\bigcup_jW(A_j))`$ and $`F`$ holomorphic near $`K`$,
>
> ```math
> \|Q_k(F;A_0,\ldots,A_k)\|
>  \le\frac{2}{k!}\max_K\|F^{(k)}\|.
> ```

**Theorem** (Quasicommutators and differences) · `thm:quasi`

> Put $`K=\mathop{\mathrm{conv}}(W(A)\cup W(B))`$. If scalar-valued $`f`$ is holomorphic near $`K`$, then for every $`X\in M_{n,m}(\mathbb C)`$,
>
> ```math
> \|f(A)X-Xf(B)\|_{\mathrm F}
>  \le2\max_K|f'|\,\|AX-XB\|_{\mathrm F}.
> ```
>
> In particular, for square matrices of the same size,
>
> ```math
> \|f(A)-f(B)\|_{\mathrm F}
>  \le2\max_K|f'|\,\|A-B\|_{\mathrm F}.
> ```
>
> For $`A=B`$, \[eq:quasi\] bounds the commutator with $`f(A)`$ by the commutator with $`A`$.

**Theorem** (Fréchet derivatives) · `thm:frechet`

> For scalar-valued $`f`$ holomorphic near $`W(A)`$,
>
> ```math
> \|Df(A)\|_{\mathrm F\to\mathrm F}\le2\max_{W(A)}|f'|.
> ```
>
> Moreover,
>
> ```math
> Df(A)=\int_0^1 f'[(1-t)L_A+tR_A]\,\mathrm d t
> ```
>
> as operators on the Frobenius Hilbert space.

**Proposition** (A strict obstruction to constant one) · `prop:sqrt2`

> The best dimension-independent constant in \[eq:frechet\], and also in \[eq:lipschitz\], is at least $`\sqrt2`$.

**Theorem** (All-order derivatives in nuclear-norm directions) · `thm:higher`

> Let $`f`$ be scalar-valued and holomorphic near $`W(A)`$. For $`k\ge1`$ and arbitrary square directions $`E_1,\ldots,E_k`$,
>
> ```math
> \|D^kf(A)[E_1,\ldots,E_k]\|
>  \le2\max_{W(A)}|f^{(k)}|
>           \prod_{j=1}^k\|E_j\|_{\mathrm{tr}}.
> ```
>
> If every direction has rank at most one, its nuclear norm in this formula equals its operator norm.

**Corollary** (Taylor remainder, including rank one) · `cor:taylor`

> Let $`q\ge0`$ and let $`f`$ be holomorphic near $`K=\mathop{\mathrm{conv}}(W(A)\cup W(A+E))`$. Then
>
> ```math
> \left\|f(A+E)-\sum_{j=0}^q\frac{D^jf(A)[E,\ldots,E]}{j!}\right\|
>  \le\frac{2}{(q+1)!}\max_K|f^{(q+1)}|
>                   \|E\|_{\mathrm{tr}}^{q+1}.
> ```
>
> The term $`j=0`$ means $`f(A)`$. If $`\mathop{\mathrm{rank}}(E)\le1`$, replace $`\|E\|_{\mathrm{tr}}`$ by $`\|E\|`$ without any loss. For rank $`r`$, the inequality $`\|E\|_{\mathrm{tr}}\le r\|E\|`$ gives an explicit rank-dependent estimate.

<sub>Also in `papers/divided_differences.tex`, not listed: 1 definition, 3 lemmas.</sub>

#### `papers/rank_spectra.tex`

**Theorem** (Complete arithmetic spectrum) · `thm:spectrum`

> Accept P1 and P2 in Section \[sec:inputs\]. Let $`r\ge3`$, $`h=\lceil r/2\rceil`$, and define
>
> ```math
> \begin{aligned}
> \mathcal B_r={}&\lbrace 0\rbrace \cup\lbrace \pm2^{-k}:0\le k\le h\rbrace
>             \cup\lbrace \pm3\cdot2^{-k}:2\le k\le h\rbrace ,\\
>  \mathcal W_r={}&\lbrace 2^{r-1}(1-b):b\in\mathcal B_r\rbrace .
> \end{aligned}
> ```
>
> Under \[eq:minimal\], the possible values of $`\mathop{\mathrm{rank}} E(K)`$ are precisely the integers in $`\mathcal W_r`$. In particular,
>
> ```math
> |\mathcal W_r|=4\lceil r/2\rceil+1.
> ```
>
> Here necessity uses the source's root-number rigidity and the minimal-constituent hypothesis. Sufficiency uses its accepted realization theorem. More specifically, for each $`c\in\lbrace 0,1\rbrace`$ the same curve $`E_{r,c}/\mathbb Q`$ supplied by that theorem realizes every value in
>
> ```math
> \mathcal W_{r,c}=
>  \begin{cases}\mathcal W_r\setminus\lbrace D\rbrace ,&c=0,\\
>                \mathcal W_r\setminus\lbrace 0\rbrace ,&c=1,
>  \end{cases}
> ```
>
> in infinitely many collectively linearly disjoint degree-$`D`$ extensions. Its rank over $`\mathbb Q`$ is $`c`$. Full BSD holds over every intermediate field in each realization. Thus $`|\mathcal W_{r,c}|=4\lceil r/2\rceil`$.

**Theorem** (Optimal leading query count) · `thm:queries`

> Suppose \[eq:minimal\] holds, $`c=q(0)`$ is known, and a query at a nonzero $`x\in V`$ returns the rank over the quadratic subfield $`\mathbb Q(\sqrt{d_x})`$. For any $`0\lt \delta\lt 1`$, put
>
> ```math
> t=\left\lceil\frac{\log(1/\delta)}{\log(64/43)}\right\rceil,
>  \qquad N_r=r+\binom r2=\frac{r(r+1)}2.
> ```
>
> There is a randomized algorithm that reconstructs all of $`q`$, and hence all the ranks $`R(U)`$, using at most
>
> ```math
> N_r+21r+7t
> ```
>
> queries and with failure probability at most $`\delta`$. Given the recovered pattern and a basis of $`U`$, the value $`R(U)`$ is evaluated using two quadratic Gauss sums, $`O(r^3)`$ operations over $`\mathbb F_2`$, and a bounded number of operations on integers of $`O(r)`$ bits.
>
> Conversely, in the black-box model of evaluations of a promised pattern $`q\in\mathcal C_r`$ with fixed $`q(0)=c`$, any algorithm with worst-case bounded query count and success probability at least $`2/3`$ on every input needs at least $`N_r`$ queries to recover the whole pattern. The same lower bound holds for recovery of all intermediate-field ranks. For fixed $`\delta\lt 1/3`$ the optimal leading term is therefore $`r^2/2`$.

*Proof uses an imported input. Section "Rank queries and polarization" proves the evaluation claim and the lower bound; the lower bound uses the accepted realization premise P2 (OpenAI Goldfeld family 006).*

**Theorem** (Rigidity at the first nonzero rank) · `thm:rigidity`

> Under \[eq:minimal\], if $`0\lt R(V)\lt D/4`$, then $`R(V)=D/8`$. In that case there are a surjection $`L:V\to\mathbb F_2^3`$ and $`b\in\mathbb F_2^3`$ such that
>
> ```math
> q(x)=\mathbf1_{\lbrace Lx=b\rbrace }.
> ```
>
> Consequently, for every $`U\le V`$,
>
> ```math
> R(U)=
>  \begin{cases}
>  0,&b\notin L(U),\\
>  2^{\dim U-\mathop{\mathrm{rank}}(L|_U)},&b\in L(U).
>  \end{cases}
> ```
>
> If $`3D/4\lt R(V)\lt D`$, the analogous statement holds for $`1-q`$ and $`D-R(V)=D/8`$; the subfield rank is $`2^{\dim U}`$ minus the quantity in \[eq:rigid-subfields\]. Every pattern described here is realized under the accepted source theorem, with its stated full-BSD properties.

**Theorem** (Finite spectrum) · `thm:finite`

> For $`r\ge3`$,
>
> ```math
> \lbrace \beta(q):q\in\mathcal C_r\rbrace =\mathcal B_r.
> ```

**Corollary** (Only one accumulation point) · `cor:accumulation`

> Allow $`r\ge3`$ and all the realizations in Theorem \[thm:spectrum\]. The set of normalized total ranks is exactly
>
> ```math
> \begin{aligned}
> \mathcal S={}&\lbrace 1/2\rbrace
>  \cup\lbrace 1/2\pm2^{-k-1}:k\ge0\rbrace \\
>  &\cup\lbrace 1/2\pm3\cdot2^{-k-1}:k\ge2\rbrace .
> \end{aligned}
> ```
>
> Its only accumulation point is $`1/2`$. In particular, any convergent sequence of such normalized ranks with limit different from $`1/2`$ is eventually exactly constant.

**Proposition** (Forced excess above parity) · `prop:excess`

> For any $`E/\mathbb Q`$ and real multiquadratic $`K/\mathbb Q`$ of degree $`D=2^r`$, $`r\ge3`$, let $`a_x`$ be the analytic rank of $`E^{(d_x)}`$ and write
>
> ```math
> w(E^{(d_x)})=(-1)^{q_w(x)},\quad
>  a_x=q_w(x)+2m_x,\quad M=\sum_{x\in V}m_x.
> ```
>
> Here $`m_x`$ is a nonnegative integer. Put $`R_{\rm an}=\sum_x a_x`$ and
>
> ```math
> p_r(R)=\max\lbrace w\in\mathcal W_r:w\le R\rbrace .
> ```
>
> Then
>
> ```math
> 2M\ge R_{\rm an}-p_r(R_{\rm an}).
> ```
>
> If, in addition, $`a_x\le B`$ for all $`x`$, with an integer $`B\ge2`$, then
>
> ```math
> \#\lbrace x:a_x\ge2\rbrace \ \ge\
>  \frac{R_{\rm an}-p_r(R_{\rm an})}{2\lfloor B/2\rfloor}.
> ```
>
> The right side may be rounded up to the next integer. The same statements apply to algebraic ranks when the analytic and algebraic ranks of all constituents agree.

<sub>Also in `papers/rank_spectra.tex`, not listed: 3 lemmas.</sub>

### rational_lines_undecidability

**Locally ubiquitous lines, globally undecidable lines — Quartic graphs isomorphic to affine space and a rigid octic refinement** — [`paper.tex`](packages/number-theory/rational_lines_undecidability/paper.tex)

Package notes: [`README.md`](packages/number-theory/rational_lines_undecidability/README.md).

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
> where $`F`$ is from Theorem \[thm:graph\]. Each has the following properties:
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

### rational_point_universality

**Rational-point universality on smooth, everywhere locally soluble affine hypersurfaces — Degree eight, contractible real locus, and integral points everywhere locally** — [`paper.tex`](packages/number-theory/rational_point_universality/paper.tex)

Package notes: [`README.md`](packages/number-theory/rational_point_universality/README.md).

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

> Accept the negative solution of $`\mathrm{H10}(\mathbb Q)`$ and its Turing-degree refinement in the OpenAI manuscript \[openai\]. Then no algorithm decides whether an input hypersurface satisfying all the promises of Theorem \[main\] has a rational point. On these promised inputs the rational-point question has the same oracle strength as $`\mathrm{H10}(\mathbb Q)`$, namely $`0'`$. There is no uniform computable bound on the least height of a rational point in the nonempty cases. The analogous integral-point decision problem is undecidable without the new arithmetic input.

*Proof uses an imported input. Deduction assuming negative solution of rational Hilbert's tenth problem (OpenAI manuscript); proof is in computability section.*

**Proposition** · `scale`

> There is an effectively computable positive integer $`\lambda`$ for which $`V(H)`$ is smooth over $`\overline{\mathbb Q}`$.

**Theorem** · `quadthm`

> The conclusion of Theorem \[main\], with “hypersurface” replaced by “smooth geometrically integral affine complete intersection”, holds with all defining equations of degree at most two. Moreover the equations can be chosen to have coefficients in $`\lbrace -1,0,1\rbrace`$ and each to involve at most three variables. The finite flat projection and real-analytic diffeomorphism in the theorem are inherited via an integral polynomial-coordinate isomorphism with the hypersurface.

**Proposition** (Elimination-free variant) · `explicit`

> There is also a direct algorithm that avoids the critical-value computation altogether and produces a smooth geometrically integral affine complete intersection of quadrics, with the same rational-point *existence* predicate as $`X`$, with integral points everywhere locally and over $`K_2,K_3`$. Its rational points are in polynomial-coordinate bijection with $`X(\mathbb Q)\times\mathbb Q^\times`$ (using an inverse variable to present $`\mathbb Q^\times`$).

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

### rational_point_universality_2

**Effective universality of rational and integral points on smooth affine schemes with everywhere good reduction** — [`paper.tex`](packages/number-theory/rational_point_universality_2/paper.tex)

Package notes: [`README.md`](packages/number-theory/rational_point_universality_2/README.md).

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

> Assuming H10($`\mathbb Q`$), deciding rational-point existence on either of the promised classes in Theorems \[thm:hyp\] and \[thm:all\] is undecidable, and has Turing complexity $`0'`$ in the promise-problem sense. In particular, one cannot decide whether a member is a Hasse-principle counterexample, even with guaranteed integral local points at all finite primes and a nonempty real locus. Integral-point existence on the second class is undecidable already by the classical DPRM theorem, independently of H10($`\mathbb Q`$).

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

### repeated_prime_splitting

**A Gaussian–Gumbel transition in repeated prime splitting — Two-scale arithmetic extreme values and a strong rare-pattern reduction** — [`repeated_prime_splitting.tex`](packages/number-theory/repeated_prime_splitting/repeated_prime_splitting.tex)

Package notes: [`README.md`](packages/number-theory/repeated_prime_splitting/README.md).

**Theorem** (Strong reduction to $`r+1`$ patterns) · `th:couple`

> Suppose $`1\le k_r\le C\log r`$ for a fixed $`C\gt 0`$ and all sufficiently large $`r`$. Let $`A_r\sim\mathop{\mathrm{Gamma}}(k_r,1)`$ and $`B_r=\max_{1\le i\le r}G_{r,i}`$ where the $`G_{r,i}\sim\mathop{\mathrm{Gamma}}(k_r,3)`$ and all $`r+1`$ gamma variables are independent (shape, rate convention). There is a coupling in which
>
> ```math
> \mathbb P\lbrace J_r^{(k)}=\lceil N\max(A_r,B_r)\rceil\rbrace =1-o(1),\qquad
>  \mathbb E\left|J_r^{(k)}/N-\max(A_r,B_r)\right|^p=o(1)
> ```
>
> for every fixed real $`p\gt 0`$. With probability $`1-o(1)`$ the label completed last is either the all-$`\mathrm I`$ pattern (represented by $`A_r`$) or a pattern with precisely one $`D`$ and otherwise $`\mathrm I`$ (represented by the corresponding $`G_{r,i}`$), and the same label wins in the coupled experiment.
>
> In particular, writing $`t\ge0`$, the distribution is uniformly approximated by
>
> ```math
> \sup_{t\ge0}\left|\mathbb P\lbrace J_r^{(k)}/N\le t\rbrace
>  -(1-S_k(t))(1-S_k(3t))^r\right|=o(1).
> ```

*Proof uses an imported input. Proved in Strong rare-pattern reduction section, using imported local model estimates (accepted from source, not reproved).*

**Theorem** (Repetition phase diagram) · `th:phase`

> Let $`c_*=1/(2-\log 3)=1.1094005248\ldots`$. For $`c\gt 0`$ let $`a(c)\gt c`$ be the unique solution of
>
> ```math
> a-c-c\log(a/c)=1;
> ```
>
> set $`a(0)=1`$. If $`k/L\to c\lt \infty`$, then
>
> ```math
> m_r/L\to a(c)/3,\quad s_r\to\frac{1}{3(1-c/a(c))},\qquad
>  J_r^{(k)}/(NL)\xrightarrow{\mathbb P}\max\lbrace c,a(c)/3\rbrace .
> ```
>
> More precisely, with $`G`$ a standard Gumbel variable and $`Z`$ standard normal:
>
> **•** If $`0\le c\lt c_*`$, then $`(J_r^{(k)}/N-m_r)/s_r\Rightarrow G`$. A one-$`D`$ pattern is last with probability tending to one.
>
> **•** If $`c_*\lt c\lt \infty`$, then $`(J_r^{(k)}/N-k)/\sqrt{k}\Rightarrow Z`$. The all-$`\mathrm I`$ pattern is last with probability tending to one.
>
> **•** If $`k/L\to\infty`$ (with no upper bound on the sequence $`k_r`$), the same Gaussian conclusion and last-pattern conclusion hold.
>
> In the first two cases, convergence also holds for every fixed absolute moment and for every fixed nonnegative integer ordinary moment of the displayed normalized variables. No moment convergence is asserted in the unrestricted third case.

**Theorem** (Two-scale crossover) · `th:cross`

> Suppose $`k=c_*L+\beta\sqrt L+o(\sqrt L)`$ for a fixed $`\beta\in\mathbb R`$. Set
>
> ```math
> \kappa=1-\tfrac12\log 3,\qquad d=-\kappa\beta/\sqrt{c_*}.
> ```
>
> Then $`m_r=c_*L+\tfrac12\log 3\,\beta\sqrt L+o(\sqrt L)`$ and $`s_r\to1/2`$. On the coarse scale,
>
> ```math
> \frac{J_r^{(k)}/N-k}{\sqrt{k}}\Rightarrow \max(Z,d).
> ```
>
> All fixed absolute and ordinary moments converge as in Theorem \[th:phase\]. On the fine scale, for every fixed real $`x`$,
>
> ```math
> \mathbb P\left\lbrace \frac{J_r^{(k)}/N-m_r}{s_r}\le x\right\rbrace
>  \longrightarrow \Phi(d)\exp(-\mathrm e^{-x}),
> ```
>
> where $`\Phi`$ is the standard normal CDF. This is a subprobability CDF on the real line; the remaining mass escapes to $`+\infty`$ on this scale. The all-$`\mathrm I`$ pattern wins with limiting probability $`1-\Phi(d)`$; conditional on a one-$`D`$ pattern winning, the fine-scale completion time converges to standard Gumbel. The coarse-scale limit has an atom of mass $`\Phi(d)`$ at $`d`$ and agrees with the standard normal law above $`d`$.

**Corollary** (Fixed repetitions and prime magnitudes) · `cor:fixed`

> For every fixed positive integer $`k`$, the variable
>
> ```math
> 3J_r^{(k)}/24^r-\log r-(k-1)\log\log r+\log((k-1)!)
> ```
>
> converges to standard Gumbel, with all fixed moments. In particular the source's $`k=1`$ law is recovered. If $`k/\log r\to c\lt \infty`$, then, in the specified iterated probability limit,
>
> ```math
> \frac{M_{r,T}^{(k)}}{24^r r\log 24\,\log r}\longrightarrow\max\lbrace c,a(c)/3\rbrace .
> ```
>
> If $`k/\log r\to\infty`$, then $`M_{r,T}^{(k)}/(24^r k\log(24^r k))\to1`$ in the same sense.

<sub>Also in `repeated_prime_splitting.tex`, not listed: 3 lemmas.</sub>

### sextic-prime-densities

**How often can two sextic fields look alike? — Sharp prime-density thresholds for fixed points and splitting types** — [`paper.tex`](packages/number-theory/sextic-prime-densities/paper.tex)

Package notes: [`README.md`](packages/number-theory/sextic-prime-densities/README.md).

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

> Fix $`r\ge2`$, a finite set of rational primes $`S`$, and either of the two minimal pairs of Theorem \[thm:main\]. There are $`r`$ pairwise nonisomorphic totally real sextic fields with that same pair of densities for every two of them. Every prime in $`S`$ splits completely in every field of the family.

### simultaneous_geometric_holes

**Simultaneous holes in geometric progressions** — [`simultaneous_holes.tex`](packages/number-theory/simultaneous_geometric_holes/simultaneous_holes.tex)

Package notes: [`README.md`](packages/number-theory/simultaneous_geometric_holes/README.md).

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

> The minimum size of a family $`\Gamma`$ for which simultaneous avoidance in Theorem \[thm:drift\] fails is exactly $`\mathfrak d`$.

**Theorem** (Frequency of complete returns) · `thm:frequency`

> Let $`E\subset\mathbb R`$ be measurable and $`a_n\gt 0`$ satisfy $`a_{n+1}\le\rho a_n`$ for some $`0\lt \rho\lt 1`$. Fix a sequence of nonempty sets $`D_n\subset[-B,-b]\cup[b,B]`$ of size at most $`k`$, where $`0\lt b\le B\lt \infty`$ and $`k\lt \infty`$. For almost every $`(x,t)\in E\times[1,2]`$,
>
> ```math
> \lim_{N\to\infty}\frac1N
>        \#\lbrace 1\le n\le N:x+t a_nD_n\subset E\rbrace =1.
> ```

<sub>Also in `simultaneous_holes.tex`, not listed: 2 lemmas.</sub>

### simultaneous_primitive_rotations

**Simultaneous primitive roots on compact rational tori — Exact densities from the extended Riemann hypothesis for totally real and CM fields** — [`rotation_primes.tex`](packages/number-theory/simultaneous_primitive_rotations/rotation_primes.tex)

Package notes: [`README.md`](packages/number-theory/simultaneous_primitive_rotations/README.md).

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

### smooth_diophantine_undecidability

**Undecidability with finite integral loci on smooth rational schemes — Universal arithmetic behind everywhere soluble local projections** — [`paper.tex`](packages/number-theory/smooth_diophantine_undecidability/paper.tex)

Package notes: [`README.md`](packages/number-theory/smooth_diophantine_undecidability/README.md).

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

### smooth_integral_undecidability

**Undecidable finite integral-point sets on smooth rational quintic hypersurfaces** — [`paper.tex`](packages/number-theory/smooth_integral_undecidability/paper.tex)

Package notes: [`README.md`](packages/number-theory/smooth_integral_undecidability/README.md).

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

> For every recursively enumerable relation $`S\subseteq\mathbb N^2`$ with finite sections, the family \[eq:G\] has properties 1, 2, 3 (with $`K`$ replaced by $`\lbrace e:S_e\ne\varnothing\rbrace`$), and 6 of Theorem \[thm:main\]. In addition, if $`r_4(n)=\#\lbrace z\in\mathbb Z^4:L(z)=n\rbrace`$, then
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

### smooth_quartic_universality

**Computational universality in locally soluble, smooth geometrically rational quartics — Single-fold witnesses, finite integral fibers, and noncomputable counting** — [`paper.tex`](packages/number-theory/smooth_quartic_universality/paper.tex)

Package notes: [`README.md`](packages/number-theory/smooth_quartic_universality/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Single-fold representation, OpenAI, family 242 \[singlefold,scope,lean\]) `thm:sf`.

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

> There is a second such fixed quartic family $`H`$ with properties (1), (2), and (4) of Theorem \[thm:main\]. It has a designated projection to $`m`$ witness coordinates such that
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

> Assuming Theorem \[thm:sf\], there is a dimension $`d`$ in which no algorithm decides whether an integer quartic has an ordinary integer point, even if it is promised that its affine hypersurface is smooth, geometrically integral and geometrically rational, that two specified rational points over $`\mathbb Z[1/2]`$ and $`\mathbb Z[1/3]`$ are nonsingular local sections, and that the set of ordinary integral points is finite. The corresponding nonnegative-integer problem is undecidable even under the promise of at most one complete nonnegative point.

**Corollary** (No computable integral height bound) · `cor:height`

> For either of the two promised existence problems, there is no computable function of the equation length bounding the sup norm of one suitable integer point whenever one exists. For the nonnegative version the point is the unique complete nonnegative witness; for the ordinary version the claim concerns a smallest ordinary integer point.

**Corollary** (Every partial computable function as a projected integral fiber) · `cor:partial`

> For every partial computable $`f:\mathbb N\rightharpoonup\mathbb N`$, there is a fixed family with the properties of Theorem \[thm:finite\] such that the projection of its ordinary integral fiber to one specified coordinate is $`\lbrace f(n)\rbrace`$ when $`f(n)`$ is defined and empty otherwise. Its finite cardinality when nonempty is at least $`8(2f(n)+1)`$.

Stated in the paper but not proved there:

**Theorem** (Single-fold representation, OpenAI, family 242 \[singlefold,scope,lean\]) · `thm:sf`

> For each recursively enumerable $`T\subseteq\mathbb N^r`$ with $`r\geq1`$, there exist $`m\geq1`$ and $`F\in\mathbb Z[A_1,\ldots,A_r,Y_1,\ldots,Y_m]`$ such that, for every $`a\in\mathbb N^r`$,
>
> ```math
> \#\lbrace y\in\mathbb N^m:F(a,y)=0\rbrace =\boldsymbol{1}_{T}(a).
> ```
>
> The whole auxiliary tuple, rather than just a distinguished output coordinate, is unique when it exists.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

### sparse_rational_points

**Parsimonious smoothification of rational Diophantine problems — Undecidability for sparse quadratic complete intersections with surjective local projections** — [`paper.tex`](packages/number-theory/sparse_rational_points/paper.tex)

Package notes: [`README.md`](packages/number-theory/sparse_rational_points/README.md).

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

> Assuming Input H, no algorithm decides rational-point existence on the promised class of smooth geometrically integral affine complete intersections with the sparse presentation of Theorem \[thm:main\] and points at every completion. Indeed, restricted rational solvability has Turing degree $`0'`$ in the oracle-promise sense, and there are computable many-one reductions in both directions between unrestricted rational solvability and this restricted problem (the forward reduction always satisfies the promise).

**Corollary** (Diophantine images with completely unrestrictive local images) · `cor:images`

> Suppose $`S\subseteq\mathbb Q^r`$ is specified by $`\exists \mathbf y\in\mathbb Q^s\ f(\mathbf x,\mathbf y)=0`$. There is a smooth geometrically integral sparse affine complete intersection $`Y`$ and a smooth surjective morphism $`Y\to\mathbb A^r`$ whose rational image is $`S`$, whose image on points over each completion is the entire $`k^r`$, and whose rational fiber over each $`\mathbf x`$ is in bijection with the original set of witnesses $`\mathbf y`$.

**Corollary** (No computable height bound) · `cor:height`

> Assuming Input H, there is no total computable function of the binary description length of the sparse equation list bounding the smallest rational-point height of every soluble instance in the promised class. The same is true for a proposed bound computable directly from the full equation list.

<sub>Also in `paper.tex`, not listed: 6 lemmas.</sub>

### split_prime_cubes

**Prime-polynomial Hilbert cubes of completely split primes at quadratic logarithmic discriminant height** — [`paper.tex`](packages/number-theory/split_prime_cubes/paper.tex)

Package notes: [`README.md`](packages/number-theory/split_prime_cubes/README.md).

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
> Any fixed finite list of primes may also be forbidden as parameters $`r_i`$, on changing $`A,E`$ only. For each fixed bound $`n_0`$ on $`n`$, the second condition in \[eq:conditions\] holds at $`X=\lceil10^6L^2\rceil`$ for sufficiently large $`\Delta`$, uniformly in the field. In particular the diameter at this height is $`O_{n_0,h_1,\ldots,h_m}((\log\log\Delta)^E)`$.

**Theorem** (Quantitative cube packing) · `thm:comb`

> Let $`D_1,\ldots,D_m\subseteq\mathbb Z_{\gt 0}`$ satisfy the hypothesis of Lemma \[lem:popular\], with common $`C\ge1`$ and $`0\lt c\le1`$ (take the maximum and minimum, respectively). Let $`R_0\ge0`$ be an integer. There are constants $`K_m,E_m\ge1`$ depending only on $`C,c,m,R_0`$ such that, if $`N\ge K_m\delta^{-E_m}`$, then any $`A\subseteq[1,N]`$ of size $`\ge\delta N`$ contains a cube with $`d_i\in D_i`$, $`d_i\gt R_0+\sum_{j\lt i}d_j`$, and $`\sum_i d_i\le K_m\delta^{-E_m}`$. Its existence persists in every subset of size at least $`\delta N`$.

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

### stark-cm-class-numbers

**Stark's class number conjecture for CM fields from a zero-free half-plane, with explicit bounds** — [`main.tex`](packages/number-theory/stark-cm-class-numbers/main.tex)

Package notes: [`README.md`](packages/number-theory/stark-cm-class-numbers/README.md).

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
> **(d)** If $`h^-_K=1`$, then $`n\le91`$ and $`\log d_K`$ is at most the value listed for $`n`$ in Table \[tab:Q\].

**Corollary** · `cor:qrh`

> Granting (QRH): every CM field with relative class number one has degree at most $`182`$ and root discriminant at most the bound of Table \[tab:Q\]. This holds for all CM fields, normal or not.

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
> **(d)** If $`h^-_K=1`$, then $`n\le42`$ and $`\log d_K`$ is at most the value listed for $`n`$ in Table \[tab:R\].

**Corollary** · `cor:rh`

> Granting (RH), i.e. the three cited theorems as formalized in \[Ax\]: every CM field with relative class number one has degree at most $`84`$.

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

> Let $`k`$ be totally real of degree $`n`$, let $`\tfrac12\le\theta_0\lt 1`$, and suppose $`\zeta_k(s)\ne0`$ for $`\mathop{\mathrm{Re}} s\gt \theta_0`$. Let $`F`$ be as in \[eq:F\] with $`\theta_0-\frac12\le b_F\le\frac12`$. Then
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

> In the situation of Theorem \[thm:master\] let $`H\ge h^-_K`$. If $`C\gt 0`$, then $`n\le\bigl(B+\log(H/2)\bigr)/C`$. If $`\tau\gt 0`$, then $`\log d_K\le\frac4\tau\bigl(B-Cn+\log(H/2)\bigr)`$.

<sub>Also in `main.tex`, not listed: 2 definitions, 4 lemmas, 2 remarks.</sub>

### totally_real_cubic_splitting

**Undecidable Totally Real Cubic Splitting — Smooth sparse quadratic complete intersections with everywhere integral local splitting** — [`paper.tex`](packages/number-theory/totally_real_cubic_splitting/paper.tex)

Package notes: [`README.md`](packages/number-theory/totally_real_cubic_splitting/README.md).

**Theorem** (Totally real cubic splitting) · `thm:main`

> Assume Input H. No algorithm can decide whether $`\pi_F`$ has a split fiber over a rational base point, even on the promised class of covers with all of the following properties:
>
> **(i)** The base is smooth and geometrically integral, and the total space is a smooth geometrically integral affine variety of dimension $`n+3`$. The generic cubic has Galois group $`S_3`$ even over the algebraic closure of the constant field.
>
> **(ii)** For every real base point the cubic splits with three distinct real roots. In fact, its discriminant is at least $`37/16`$.
>
> **(iii)** Every rational fiber is either completely split or irreducible over $`\mathbb Q`$. Its splitting field is totally real and is either $`\mathbb Q`$ or an extension with Galois group $`C_3`$ or $`S_3`$.
>
> **(iv)** For each prime $`p`$ there is a base point with integral $`p`$\-adic coordinates, including both inverse coordinates $`t^{-1},d^{-1}`$, at which the cubic has three distinct roots in $`\mathbb Z_p`$.
>
> **(v)** There are explicitly constructible points over each of the two fixed totally real fields
>
> ```math
> K_2=\mathbb Q(\sqrt{15}),\qquad K_3=\mathbb Q(\alpha),\quad 4\alpha^3-4\alpha-1=0.
> ```
>
> These points have degrees exactly two and three over $`\mathbb Q`$. Thus $`X_F`$ has index one and an explicitly constructible zero-cycle of degree one.
>
> **(vi)** $`X_F`$ admits an effective presentation as a smooth affine complete intersection of polynomials of degree at most two, each with coefficients in $`\lbrace 0,\pm1\rbrace`$, at most three monomials and at most three distinct variables. Any one coordinate occurs in at most three equations. Property (iv) holds in this presentation as well.
>
> In each fixed input dimension the varieties $`X_F`$ have the same birational type, namely $`C\times\mathbb A^{n+2}`$ for a fixed geometrically integral curve $`C`$ of genus four, which has a rational point on its smooth projective completion. If Input E is also assumed, every specialized splitting field in (iii) satisfies its Dedekind-zeta and norm-twist zero-free assertions.

**Corollary** (Undecidable affine Hasse principle under strong promises)

> Assuming Input H, no algorithm decides whether a smooth geometrically integral affine complete intersection satisfies the Hasse principle, even given the promises in Theorem \[thm:main\], including integral points at every finite prime and explicit closed points of degrees two and three.

**Corollary** (No computable height bound)

> Assuming Input H, no total computable function of the length of a compiled presentation bounds the height of a smallest rational point in every soluble instance. The same holds for the height of the smallest split rational base point in the cover presentation.

**Corollary** (Failure of local approximation)

> Every $`X_F`$ with rational points fails weak approximation: its rational points are confined to the proper Zariski-closed locus $`P=0`$, while at the real place there exist points with $`P\gt 0`$.

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

### twist-ranks-and-split-forests

**The forest below a growing split level — A sharp threshold and a joint size and height law for quadratic preimages at primes** — [`split-forests.tex`](packages/number-theory/twist-ranks-and-split-forests/split-forests.tex)

**Perfect matchings as densities of Mordell–Weil ranks — An inverse theorem for simultaneous quadratic twists** — [`twist-ranks.tex`](packages/number-theory/twist-ranks-and-split-forests/twist-ranks.tex)

Package notes: [`README.md`](packages/number-theory/twist-ranks-and-split-forests/README.md).

#### `split-forests.tex`

**Theorem** (Sharp conditioning threshold) · `thm:main`

> Assume the extended Riemann hypothesis for the Dedekind zeta functions of totally real fields as stated by Axiom Math \[axiom\]. Uniformly for $`1\le r=2^h\le\sqrt{\log X}`$ and sufficiently large $`X`$, the conditioning set has cardinality
>
> ```math
> 2^{1-r}\mathop{\mathrm{Li}}(X)(1+O_c(X^{-1/4})),\qquad
>           \mathop{\mathrm{Li}}(X)=\int_2^X\frac{du}{\log u},
> ```
>
> and $`\|\nu_{X,h}-\mu^{\otimes r}\|_{\rm TV}\asymp_c r/\sqrt{\log X}`$. For all $`r`$ for which the conditioning set is nonempty, this distance is $`\gg\min(1,r/\sqrt{\log X})`$ for large $`X`$. It tends to one if $`r/\sqrt{\log X}\to\infty`$ along such a sequence.

*Proof uses an imported input. Assumes ERH for totally real Dedekind zeta (Axiom Math) and Stoll's full-image result; proved in counting sections.*

**Corollary** (Joint size and height law) · `cor:joint`

> Suppose $`r\to\infty`$ with $`r=o(\sqrt{\log X})`$. Under the hypotheses of Theorem \[thm:main\], for $`y\gt 0`$ and $`s\gt 0`$,
>
> ```math
> \mathbb E_{\nu_{X,h}}\!\left[
>  e^{-sS/r^2}\mathbf1_{\lbrace H/r\lt y\rbrace }\right]
>        \longrightarrow
>   \exp\!\left[-\sqrt{2s}\,\coth\!\left(y\sqrt{s/2}\right)\right].
> ```
>
> In particular, $`S/r^2`$ converges to the one-sided Lévy law with Laplace transform $`\exp(-\sqrt{2s})`$, and $`H/r`$ has limiting distribution function $`\exp(-2/y)`$ for $`y\gt 0`$. The probability of an infinite forest tends to zero.

*Proof uses an imported input. Derived in "joint transform" section under hypotheses of Theorem main (ERH input).*

#### `twist-ranks.tex`

**Theorem** (Classification and realization) · `thm:main`

> Let $`E_1,\ldots,E_m/\mathbb Q`$ have conductors $`N_1,\ldots,N_m`$ and global root numbers $`w_i`$. Put $`M=\prod_i N_i`$. Index columns by primes $`p\mid M`$, and set
>
> ```math
> B_{ip}=v_p(N_i)\bmod 2,\qquad (-1)^{a_i}=w_i .
> ```
>
> On $`\mathcal D_M(X)`$ the vector $`(\mathop{\mathrm{rank}} E_i^{(d)}(\mathbb Q))_{1\le i\le m}`$ converges in law to the uniform distribution on $`a+\mathop{\mathrm{im}} B`$. Its entries agree with their analytic ranks on a common set of relative density one.
>
> Conversely, for every nonempty affine code $`A\subseteq\mathbb F_2^m`$ there are pairwise nonisogenous elliptic curves over $`\overline{\mathbb Q}`$, defined over $`\mathbb Q`$, with good reduction at $`2`$ and $`3`$, for which this law is uniform on $`A`$. In this construction $`M`$ is odd and the condition $`(D(d),M)=1`$ reduces to $`(d,M)=1`$.

*Proof uses an imported input. Forward direction takes Goldfeld density theorem (OpenAI) as input; reverse construction proved here.*

**Proposition** · `prop:all`

> Let $`S`$ consist of $`2`$ and the primes of $`M`$. For each squarefree product $`h`$ of a subset of $`S`$ and each $`s=\pm1`$, form $`E_{i,h,s}=E_i^{(hs)}`$. Let $`B^{h,s}_{ip}=v_p(N(E_{i,h,s}))\bmod2`$ for $`p\in S`$ and $`(-1)^{a^{h,s}_i}=s\,w(E_{i,h,s})`$. The full limiting distribution is the mixture of the uniform laws on $`a^{h,s}+\mathop{\mathrm{im}} B^{h,s}`$ with respective masses
>
> ```math
> \lambda_{h,s}=\frac12\prod_{p\mid h}\frac{1}{p+1}
>                       \prod_{p\in S,\ p\nmid h}\frac{p}{p+1}.
> ```

**Corollary** (Approximation on all positive twists) · `cor:tv`

> For every nonempty affine code $`A\subseteq\mathbb F_2^m`$ and every $`\eta\gt 0`$, there are $`m`$ pairwise geometrically nonisogenous rational elliptic curves such that, when *all* positive squarefree $`d`$ are counted, the limiting law of their joint ranks has total variation distance less than $`\eta`$ from the uniform law on $`A`$.

**Corollary** (Ranks and BSD for products)

> Assume also the low-Selmer-corank leading-coefficient theorem in \[bsd\]. For $`A=a+\mathop{\mathrm{im}} B`$ as in Theorem \[thm:main\], and $`P=\prod_{i=1}^{m} E_i`$, the limiting probability that $`P^{(d)}(\mathbb Q)`$ has rank $`r`$ is
>
> ```math
> |A|^{-1}\#\lbrace v\in A:\mathop{\mathrm{wt}}(v)=r\rbrace .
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
> |2^h\delta_G-\#\mathrm{PM}(G)|\lt \tfrac14 .
> ```
>
> In particular, rounding recovers the integer matching count from one scalar rank density.

**Corollary** (Circuit hardness without excluding conductor primes) · `cor:allhard`

> For every sufficiently large $`n`$ there are $`n^2`$ pairwise geometrically nonisogenous curves over $`\mathbb Q`$ for which the rank-$`n`$ polynomial on *all* positive squarefree twists requires $`\exp(\Omega((\log n)^{4/3}))`$ gates, even in the border model. The same curves give this order of lower bound for their full limiting rank polynomial.

### undecidable_polynomial_inversion

**Undecidable inversion of injective birational polynomial maps — Degree-five nonnegative self-maps, degree-three signed maps, and universal scalar polynomial injections** — [`polynomial_inversion.tex`](packages/number-theory/undecidable_polynomial_inversion/polynomial_inversion.tex)

Package notes: [`README.md`](packages/number-theory/undecidable_polynomial_inversion/README.md).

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
> H(\mathbb N^{m+1})\cap\lbrace a^2:a\in\mathbb N\rbrace =\lbrace a^2:a\in S\rbrace .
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
> **(c)** An integer scalar polynomial injection on a fixed natural lattice has intersection with the squares exactly $`\lbrace a^2:a\in U\rbrace`$.

**Theorem** (Busy-Beaver-type inverse height) · `thm:growth`

> Under (SF), the fixed maps $`F,G,H`$ for the halting set $`U`$ can be chosen so that, for each map $`T`$, the function
>
> ```math
> B_T(N)=\max\bigl(\lbrace \|x\|_\infty:x\in\mathbb N^{\dim(\mathrm{source})},
>                         \ \|T(x)\|_\infty\leq N\rbrace \cup\lbrace 0\rbrace \bigr)
> ```
>
> is finite for every $`N`$, has the Turing degree of the halting problem, and eventually strictly exceeds every total computable function $`f:\mathbb N\to\mathbb N`$. For scalar outputs the norm is absolute value.

**Corollary** (No computable total inverse extension)

> For any of the fixed universal maps above, there is no total computable function on the target lattice that agrees with the inverse on the image. There is a partial computable inverse, but no total recursive uniform bound on its running time as a function of the target bit length on promised image inputs, in the standard explicit-output Turing model.

<sub>Also in `polynomial_inversion.tex`, not listed: 2 lemmas, 1 remark.</sub>

### universal_arithmetic_tower

**A universal multiquadratic tower with exact rank growth and persistent BSD defects — Simultaneous low-rank character components, effective Northcott bounds, and real/CM subfields** — [`tower.tex`](packages/number-theory/universal_arithmetic_tower/tower.tex)

Package notes: [`README.md`](packages/number-theory/universal_arithmetic_tower/README.md).

**Theorem** (Universal tower) · `thm:main`

> Let $`S`$ be a finite set of rational primes and $`\mathcal F`$ any finite list of elliptic curves over $`\mathbb Q`$. Under Inputs G and B in Section \[sec:inputs\], there is a computable sequence of pairwise coprime negative squarefree integers $`d_i\lt -1`$, all congruent to $`1\pmod 8`$, such that, for
>
> ```math
> K_0=\mathbb Q,\quad K_i=\mathbb Q(\sqrt{d_1},\ldots,\sqrt{d_i}),\quad K_\infty=\bigcup_{i\ge0}K_i,
> ```
>
> the following hold.
>
> **1\.** $`[K_i:\mathbb Q]=2^i`$. Every $`p\in S`$ splits completely in every $`K_i`$. For each rational prime $`p`$, every place above $`p`$ splits completely in $`K_i/K_{i-1}`$ whenever $`i\ge p`$. For each $`\alpha\in K_i\setminus K_{i-1}`$, $`h_2(\alpha)\gt i`$. Membership in $`K_\infty`$ for algebraic numbers is decidable, and bounded-height subsets have effective finite lists.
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

> Assume also the AxiomMath result for totally real and CM fields. Every finite $`L\subset K_\infty`$ has no zeros of its Dedekind zeta function in $`\Re s\gt 1/2`$ (with the pole at $`1`$ understood). The same zero-free conclusion holds for the norm-composed Dirichlet twists specified in that repository. Thus the fields in Corollary \[cor:initial\] simultaneously satisfy the stated extended Riemann hypothesis and exact BSD for the prescribed curves, with arbitrarily large ranks on imaginary subfields.

*Proof uses an imported input. Needs Inputs G, B plus Input Z (AxiomMath ERH); short proof in final section.*

<sub>Also in `tower.tex`, not listed: 2 lemmas.</sub>

### universal_multiquadratic_tower

**A universal multiquadratic tower with exact half-degree elliptic rank growth, Northcott property, and eventual BSD control** — [`universal_tower.tex`](packages/number-theory/universal_multiquadratic_tower/universal_tower.tex)

Package notes: [`README.md`](packages/number-theory/universal_multiquadratic_tower/README.md).

**Theorem** (Universal tower) · `thm:main`

> There are independent classes $`d_1,d_2,\ldots\in V`$, represented by signed squarefree integers, with $`d_1\lt 0`$ and $`d_i\gt 0`$ for $`i\gt 1`$. Set $`V_n=\langle d_1,\ldots,d_n\rangle`$, $`K_n=F(V_n)`$, $`V_\infty=\bigcup_n V_n`$, and $`K=\bigcup_nK_n`$. Then:
>
> **(a)** $`K`$ has the Northcott property. For every prime $`p`$, its completion at any place over $`p`$ is the compositum of all quadratic extensions of $`\mathbb Q_p`$ (degree $`4`$ for odd $`p`$, $`8`$ for $`p=2`$). More strongly, for each finite set $`S`$ of primes, the map
>
> ```math
> V_\infty\longrightarrow \lbrace \pm1\rbrace \times\prod_{p\in S}\mathbb Q_p^\times/\mathbb Q_p^{\times2}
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

## Algebraic and complex geometry

### abelian_type_chow_finite_fields

**Chow groups of varieties of abelian type over finite fields: the conjectures of Beilinson and Parshin, semisimple Chow motives, and a Kähler package** — [`paper.tex`](packages/algebraic-and-complex-geometry/abelian_type_chow_finite_fields/paper.tex)

Package notes: [`README.md`](packages/algebraic-and-complex-geometry/abelian_type_chow_finite_fields/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Jannsen \[Jan92, Theorem 1\]) `thm:jannsen`.

**Theorem** (Tate and Beilinson for varieties of abelian type) · `thm:A`

> [T] Let $`X\in\mathcal{B}(\mathbb{F}_q)`$ and $`n\ge0`$.
>
> **(i)** Rational and numerical equivalence agree on $`X`$: $`\mathop{\mathrm{CH}}^n(X)_\mathbb{Q}\to A_{\mathrm{num}}^n(X)_\mathbb{Q}`$ is an isomorphism.
>
> **(ii)** $`\mathop{\mathrm{CH}}^n(X)`$ has finite rank $`\rho_n(X)`$, and $`\rho_n(X)=-\mathop{\mathrm{ord}}_{s=n}\zeta(X,s)`$.
>
> **(iii)** For every $`\ell\ne p`$ the cycle class map $`\mathop{\mathrm{CH}}^n(X)\otimes\mathbb{Q}_\ell\to H^{2n}(X_{\bar k},\mathbb{Q}_\ell(n))^{\mathop{\mathrm{Gal}}(\bar k/k)}`$ is an isomorphism.

**Theorem** (Parshin) · `thm:B`

> [T] For $`X\in\mathcal{B}(\mathbb{F}_q)`$ the groups $`K_i(X)`$ are torsion for all $`i\gt 0`$. Equivalently, Bloch's higher Chow groups $`\mathop{\mathrm{CH}}^n(X,i)_\mathbb{Q}`$ vanish for $`i\gt 0`$, and $`K_*(X)\otimes\mathbb{Q}=K_0(X)\otimes\mathbb{Q}`$ has dimension $`\sum_n\rho_n(X)`$.

**Theorem** (Chow motives of abelian type) · `thm:C`

> [T]
>
> **(i)** For $`M,N\in\mathcal{M}^{\mathrm{ab}}(\mathbb{F}_q)`$ the map $`\mathop{\mathrm{Hom}}_{\mathrm{rat}}(M,N)\to\mathop{\mathrm{Hom}}_{\mathrm{num}}(\bar M,\bar N)`$ is bijective. Hence $`\mathcal{M}^{\mathrm{ab}}(\mathbb{F}_q)`$ is a semisimple abelian category with finite-dimensional $`\mathop{\mathrm{Hom}}`$ spaces.
>
> **(ii)** For every $`\ell\ne p`$, $`\ell`$\-adic realization induces an isomorphism
>
> ```math
> \mathop{\mathrm{Hom}}_{\mathrm{rat}}(M,N)\otimes\mathbb{Q}_\ell\cong\mathop{\mathrm{Hom}}_{\mathbb{Q}_\ell[\varphi]}(H_\ell(M),H_\ell(N)),
> ```
>
> where $`\varphi`$ is the geometric Frobenius.
>
> **(iii)** $`M\cong N`$ if and only if $`\varphi`$ has the same characteristic polynomial on $`H_\ell(M)`$ and $`H_\ell(N)`$.
>
> **(iv)** For $`X,Y\in\mathcal{B}(\mathbb{F}_q)`$ the following are equivalent: $`h(X)\cong h(Y)`$ in $`\mathcal{M}_{\mathrm{rat}}(\mathbb{F}_q)`$; $`\zeta(X,s)=\zeta(Y,s)`$; $`\#X(\mathbb{F}_{q^m})=\#Y(\mathbb{F}_{q^m})`$ for all $`m\ge1`$.

**Theorem** (Kähler package) · `thm:D`

> Let $`X\in\mathcal{B}(\mathbb{F}_q)`$ be of pure dimension $`d`$ and $`h\in\mathop{\mathrm{CH}}^1(X)_\mathbb{Q}`$ an ample class.
>
> **(i)** [T] *Poincaré duality:* the intersection pairing $`\mathop{\mathrm{CH}}^n(X)_\mathbb{Q}\times\mathop{\mathrm{CH}}^{d-n}(X)_\mathbb{Q}\to\mathbb{Q}`$ is perfect.
>
> **(ii)** [T] *Hard Lefschetz:* $`h^{d-2n}\colon\mathop{\mathrm{CH}}^n(X)_\mathbb{Q}\to\mathop{\mathrm{CH}}^{d-n}(X)_\mathbb{Q}`$ is an isomorphism for $`n\le d/2`$. Hence $`\rho_0\le\rho_1\le\dots\le\rho_{\lfloor d/2\rfloor}`$ and $`\rho_n=\rho_{d-n}`$.
>
> **(iii)** [T, H] *Hodge–Riemann:* if $`X=A`$ is an abelian variety of dimension $`g`$, then for $`0\le r\le g/2`$ the form $`(x,y)\mapsto(-1)^r\deg(x\,y\,h^{g-2r})`$ is positive definite on the primitive subspace $`P^r=\ker\bigl(h^{g-2r+1}\colon\mathop{\mathrm{CH}}^r(A)_\mathbb{Q}\to\mathop{\mathrm{CH}}^{g-r+1}(A)_\mathbb{Q}\bigr)`$.
>
> **(iv)** [T, H] *Index theorem:* for an abelian variety $`A`$ of dimension $`g`$ and $`n\le g/2`$, the symmetric form $`(x,y)\mapsto\deg(x\,y\,h^{g-2n})`$ on $`\mathop{\mathrm{CH}}^n(A)_\mathbb{R}`$ is nondegenerate of signature
>
> ```math
> \Bigl(\ \sum_{\substack{0\le r\le n\\ r\ \mathrm{even}}}(\rho_r-\rho_{r-1}),\
> \sum_{\substack{0\le r\le n\\ r\ \mathrm{odd}}}(\rho_r-\rho_{r-1})\Bigr),\qquad\rho_{-1}=0 .
> ```
>
> The same statements hold over $`\overline{\mathbb{F}}_p`$ (Corollary \[cor:closure\]).

*Proof uses an imported input. Proof given after the theorem (parts i-iv); relies on unverified Input T and Input H taken from an external paper's Corollaries 8.3, 8.4.*

**Theorem** (Ranks) · `thm:E`

> [T] Let $`A`$ be an abelian variety of dimension $`g`$ over $`\mathbb{F}_q`$ and $`\pi_1,\dots,\pi_{2g}`$ the eigenvalues of the $`q`$\-Frobenius on $`H^1(A_{\bar k},\mathbb{Q}_\ell)`$, with multiplicity. Then
>
> ```math
> \mathop{\mathrm{rank}}\mathop{\mathrm{CH}}^n(A)=\#\Bigl\lbrace S\subset\lbrace 1,\dots,2g\rbrace \ :\ |S|=2n,\ \prod_{i\in S}\pi_i=q^n\Bigr\rbrace ,
> ```
>
> and the subspace of $`\mathop{\mathrm{CH}}^n(A)_\mathbb{Q}`$ spanned by products of $`n`$ divisor classes has dimension equal to the number of such $`S`$ that are disjoint unions of pairs $`\lbrace i,j\rbrace`$ with $`\pi_i\pi_j=q`$.

**Proposition** · `prop:tate`

> [T] Let $`M,N\in\mathcal{M}^{\mathrm{ab}}(k)`$ and $`\ell\ne p`$.
>
> **(a)** $`\mathop{\mathrm{cl}}_M\colon A(\mathbf{1},M)\otimes\mathbb{Q}_\ell\to H_\ell(M)^G`$ is surjective.
>
> **(b)** A morphism $`f\in A(M,N)`$ is numerically trivial if and only if $`H_\ell(f)=0`$.
>
> **(c)** $`H_\ell`$ induces isomorphisms
>
> ```math
> \bar A(\mathbf{1},\bar M)\otimes\mathbb{Q}_\ell\cong H_\ell(M)^G,\qquad\bar A(\bar M,\bar N)\otimes\mathbb{Q}_\ell\cong\mathop{\mathrm{Hom}}_G(H_\ell(M),H_\ell(N)).
> ```
>
> **(d)** $`\dim_\mathbb{Q}\bar A(\mathbf{1},\bar M)`$ is the multiplicity of the eigenvalue $`1`$ of $`\varphi`$ on $`H_\ell(M)`$.
>
> In particular every $`X\in\mathcal{B}(k)`$ satisfies the Tate conjecture: $`\mathcal{B}_{\mathrm{tate}}(k)=\mathcal{B}(k)`$ in the notation of \[Kah03\].

**Proposition** · `prop:main`

> [T] For every $`M\in\mathcal{M}^{\mathrm{ab}}(k)`$ there is a decomposition $`M=M_0\oplus M_1`$ in $`\mathcal{M}^{\mathrm{ab}}(k)`$ with $`M_0\cong\mathbf{1}^{\oplus r}`$ and a polynomial $`P\in\mathbb{Q}[T]`$ with $`P(1)\ne0`$ and $`P(F_{\bar M_1})=0`$. Consequently $`A(\mathbf{1},M)\to\bar A(\mathbf{1},\bar M)`$ is bijective and both spaces have dimension $`r`$.

**Corollary** · `cor:powers`

> [T] Let $`E`$ be an elliptic curve over $`\mathbb{F}_q`$. If $`E`$ is ordinary, $`\mathop{\mathrm{rank}}\mathop{\mathrm{CH}}^n(E^g)=\binom gn^2`$. If $`q`$ is a square and the Frobenius of $`E`$ is multiplication by $`\pm\sqrt q`$, then $`\mathop{\mathrm{rank}}\mathop{\mathrm{CH}}^n(E^g)=\binom{2g}{2n}`$. If $`E_1,\dots,E_g`$ are ordinary and pairwise non-isogenous over $`\overline{\mathbb{F}}_q`$, then $`\mathop{\mathrm{rank}}\mathop{\mathrm{CH}}^n(E_1\times\dots\times E_g)=\binom gn`$.

**Corollary** · `cor:closure`

> [T] Let $`X`$ be of abelian type over $`\mathbb{F}=\overline{\mathbb{F}}_p`$.
>
> **(i)** $`\mathop{\mathrm{CH}}^n(X)_\mathbb{Q}\to A_{\mathrm{num}}^n(X)_\mathbb{Q}`$ is an isomorphism; the space is finite-dimensional, and for $`\ell\ne p`$ the cycle class map identifies $`\mathop{\mathrm{CH}}^n(X)\otimes\mathbb{Q}_\ell`$ with the space of Tate classes $`\bigcup_{m}H^{2n}(X,\mathbb{Q}_\ell(n))^{\mathop{\mathrm{Gal}}(\mathbb{F}/\mathbb{F}_{q^m})}`$.
>
> **(ii)** Every homologically trivial cycle on $`X`$ is torsion in $`\mathop{\mathrm{CH}}^n(X)`$. In particular the Griffiths groups $`\mathop{\mathrm{Griff}}^n(X)`$ are torsion, and algebraic, homological and numerical equivalence agree with rational equivalence after tensoring with $`\mathbb{Q}`$.
>
> **(iii)** $`K_i(X)`$ is torsion for $`i\gt 0`$.
>
> **(iv)** If $`X`$ has pure dimension, Theorem \[thm:D\](i),(ii) hold for $`\mathop{\mathrm{CH}}^*(X)_\mathbb{Q}`$; if $`X`$ is an abelian variety, so do (iii) and (iv) [T, H].
>
> **(v)** For an abelian variety $`A`$ with Frobenius eigenvalues $`\pi_i`$ over a field of definition $`\mathbb{F}_q`$, $`\mathop{\mathrm{rank}}\mathop{\mathrm{CH}}^n(A)`$ is the number of $`2n`$\-subsets $`S`$ with $`\prod_{i\in S}\pi_i/q^n`$ a root of unity.

**Corollary** (Kahn's theorems for the whole class $`\mathcal{B}`$) · `cor:kahn`

> [T] For every $`X\in\mathcal{B}(\mathbb{F}_q)`$ the following hold, by the cited results of \[Kah03\] and Proposition \[prop:tate\].
>
> **(i)** \[Kah03, Corollaire 3.8\] The Weil-étale motivic cohomology groups $`H^i_W(X,\mathbb{Z}(n))`$ are finitely generated, and finite for $`i\ne2n,2n+1`$.
>
> **(ii)** \[Kah03, Théorème 3.6\] The $`\ell`$\-adic cycle class maps \[Kah03, (3.5)\] for $`\ell\ne p`$ and the $`p`$\-adic one \[Kah03, (3.8)\], out of Weil-étale motivic cohomology, are isomorphisms in all degrees and weights.
>
> **(iii)** \[Kah03, Corollaire 3.10\] Lichtenbaum's conjectures \[Lic84, §7\] hold for $`X`$. In particular, with $`\rho_n=\rho_n(X)`$,
>
> ```math
> \lim_{s\to n}\bigl(1-q^{n-s}\bigr)^{\rho_n}\zeta(X,s)=\pm\,q^{\chi(X,\mathcal O_X,n)}\cdot\chi\bigl(X,\mathbb{Z}(n)\bigr),
> ```
>
> where $`\chi(X,\mathbb{Z}(n))`$ is Lichtenbaum's Euler characteristic of the étale motivic cohomology of $`X`$, built from the orders of its finite parts and the regulator of the intersection pairing between $`\mathop{\mathrm{CH}}^n(X)`$ and $`\mathop{\mathrm{CH}}^{d-n}(X)`$ (see \[Kah03, Corollaire 3.10\] for the definition), and $`\chi(X,\mathcal O_X,n)=\sum_{i\le n,\,j}(-1)^{i+j}(n-i)\dim H^j(X,\Omega^i)`$.
>
> **(iv)** \[Kah03, Théorème 4.5\] For every open $`U\subset X`$ the group $`\mathop{\mathrm{CH}}^2(U)`$ is finitely generated, as are $`H^0(U,\mathcal K_2)`$ and $`H^1(U,\mathcal K_2)`$.

*Proof uses an imported input. Derived by citing Kahn's published theorems plus the paper's Tate proposition; Kahn's results not re-derived, and Input T assumed.*

Stated in the paper but not proved there:

**Theorem** (Jannsen \[Jan92, Theorem 1\]) · `thm:jannsen`

> $`\mathcal{M}_{\mathrm{num}}(k)`$ is a semisimple abelian category, and the spaces $`\bar A(\bar M,\bar N)`$ are finite-dimensional over $`\mathbb{Q}`$.

*Imported input: the packet assumes it and does not prove it.*

**Theorem** (Kimura; André–Kahn) · `thm:kimura`

> There is a full subcategory $`\mathcal{M}^{\mathrm{kim}}(k)\subset\mathcal{M}_{\mathrm{rat}}(k)`$, closed under direct sums, direct summands, tensor products and duals and containing $`\mathcal{M}^{\mathrm{ab}}(k)`$, such that for every $`M\in\mathcal{M}^{\mathrm{kim}}(k)`$ the kernel of $`A(M,M)\to\bar A(\bar M,\bar M)`$ is a nilpotent ideal.

*Not proved in the paper. Cited literature result (Kimura; André–Kahn); stated with references only, no argument in the paper.*

<sub>Also in `paper.tex`, not listed: 1 definition, 1 example, 1 input h, 1 input t, 7 lemmas, 2 remarks.</sub>

### hurwitz_dessin_undecidability

**Undecidable Factorization Lattices of Uniform Hurwitz Dessins — A fixed genus-fourteen base, an exact monodromy lift, and halting-complete degree and genus bounds** — [`paper.tex`](packages/algebraic-and-complex-geometry/hurwitz_dessin_undecidability/paper.tex)

Package notes: [`README.md`](packages/algebraic-and-complex-geometry/hurwitz_dessin_undecidability/README.md).

**Theorem** (Uniform Hurwitz transfer) · `main`

> Let $`Q=\mathop{\mathrm{PSL}}_2(\mathbb F_{13})`$. There is a fixed regular Belyi map
>
> ```math
> f_0:C_0\longrightarrow\mathbb P^1,\qquad
> \deg f_0=1092,\quad g(C_0)=14,
> ```
>
> whose three local ramification profiles are $`2^{546},3^{364},7^{156}`$ (exponents denote multiplicities). For every finite group interval $`L\cong[H,G]`$ there is a connected finite étale cover $`h:C\to C_0`$ such that
>
> ```math
> \mathop{\mathrm{Fact}}(h)\cong L^+,\qquad
> \mathop{\mathrm{Fact}}(f_0\circ h)\cong L^+\oplus\mathop{\mathrm{Sub}}(Q).
> ```
>
> Under this second isomorphism $`C_0`$ is the common endpoint: every intermediate cover is comparable with it. Moreover all ramification indices of $`f_0\circ h`$ over $`0,1,\infty`$ are respectively $`2,3,7`$. If $`m=\deg h`$, then
>
> ```math
> \deg(f_0\circ h)=1092m,\qquad g(C)=1+13m.
> ```
>
> Given a finite permutation realization of $`[H,G]`$, a permutation-pair description of $`f_0\circ h`$ is effectively constructible. If the initial transitive action has degree $`n`$ and is generated by $`k\ge1`$ permutations, we may take $`m\lt 64nk^2`$.

**Corollary** (A fixed triangle group) · `trianglecor`

> Put $`\Delta=\langle a,b\mid a^2=b^3=(ab)^7=1\rangle`$, and fix the epimorphism $`\Delta\to Q`$ specified in Section \[sec:certificate\], with kernel $`N`$. For every full finite subgroup interval $`L`$ there is a finite-index subgroup $`J\le N`$ with
>
> ```math
> [J,N]\cong L^+,\qquad [J,\Delta]\cong L^+\oplus\mathop{\mathrm{Sub}}(Q),
> ```
>
> and every $`K`$ between $`J`$ and $`\Delta`$ is comparable to $`N`$. Both $`J`$ and $`N`$ are torsion-free surface groups. The index $`[\Delta:J]`$ is $`1092[N:J]`$.

**Theorem** (Undecidability under fixed geometric restrictions) · `undec`

> Assume (U). From a finite lattice table it is undecidable whether that lattice is the full geometric factorization lattice of any cover in each of the following classes:
>
> **(i)** connected Belyi maps with every local ramification index over $`0,1,\infty`$ equal to $`2,3,7`$, respectively;
>
> **(ii)** such maps factoring through the particular $`f_0`$ of Theorem \[main\], with every intermediate cover comparable to the displayed $`C_0`$;
>
> **(iii)** connected finite étale covers of this fixed genus-fourteen curve $`C_0`$.
>
> For (i) and (ii) the explicit many-one reduction from (U) is $`L\mapsto\Lambda(L)`$; for (iii) it is $`L\mapsto L^+`$. The same assertions apply to the corresponding subgroup intervals of $`\Delta`$ and $`N`$. In all three classes bounded-degree and bounded-genus realizability are decidable.

**Theorem** (Halting-complete witness growth) · `computability`

> Assume (T). For each of the three classes in Theorem \[undec\], the recognition set has Turing degree $`\mathbf 0'`$. Let $`D(s)`$ be the maximum, over realizable lattices of at most $`s`$ elements in the class, of their minimum covering degrees (take $`0`$ for the empty maximum), and $`\Gamma(s)`$ the analogous maximum of minimum source genera (take $`1`$ for the empty maximum). Both functions have Turing degree $`\mathbf 0'`$. Any total function dominating either one pointwise computes the halting problem. In particular no recursive degree bound or genus bound in the number of lattice elements exists.

**Proposition** (Unramified monodromy lift) · `lift`

> Let $`G=\langle g_x,g_y\rangle`$ be any finite group acting transitively on a finite nonempty set $`X`$. There is a transitive action of $`\Delta`$ on $`X\times Q`$, projecting to the regular $`Q`$\-action, whose full invariant-equivalence lattice is
>
> ```math
> \mathop{\mathrm{Eq}}_\Delta(X\times Q)\cong\mathop{\mathrm{Eq}}_G(X)\oplus\mathop{\mathrm{Sub}}(Q).
> ```
>
> All $`a,b,ab`$ cycles have lengths $`2,3,7`$, respectively; the layer equivalence is the common endpoint of the two intervals.

**Corollary** (Polynomial distortion of minimum witness degree) · `poly`

> Let $`n(L)`$ be the least index $`[G:H]`$ over finite group realizations of a realizable $`L`$. Let $`m_0(L)`$ be the least degree of an étale cover $`h`$ of $`C_0`$ with $`\mathop{\mathrm{Fact}}(h)=L^+`$ and with every factor of $`f_0\circ h`$ comparable to $`C_0`$. Then
>
> ```math
> n(L)\le m_0(L)\le 64 n(L)\max(1,\lceil\log_2(n(L)!)\rceil)^2.
> ```
>
> In particular the overhead is $`O(n^3\log^2(n+1))`$. The minimum degree of a map in class (ii) whose full lattice is $`\Lambda(L)`$ is at most $`1092`$ times this upper bound, and is at least $`n(L)`$.

<sub>Also in `paper.tex`, not listed: 3 lemmas, 1 remark.</sub>

### proveit_research_2026-12-01

**How many factors generate every algebraic cycle? — Determinant bounds, exact descent, and sharp cyclotomic laws for Chow rings of all powers of abelian varieties over finite fields** — [`arithmetic/chow_generation.tex`](packages/algebraic-and-complex-geometry/proveit_research_2026-12-01/arithmetic/chow_generation.tex)

**Uniform continuum comparison for matrix currents and a fractional-power Fermi-sea transition** — [`currents/matrix_current_continuum.tex`](packages/algebraic-and-complex-geometry/proveit_research_2026-12-01/currents/matrix_current_continuum.tex)

**Three mathematical extensions of ProveIt — Sharp cycle-generation laws, critical tensor faces, and uniform matrix-current energetics** — [`overview/research_overview.tex`](packages/algebraic-and-complex-geometry/proveit_research_2026-12-01/overview/research_overview.tex)

**Critical faces and finite-copy tensor extraction — A general half-integer loss law, periodic constants, and a weighted-path phase diagram** — [`tensor/critical_faces.tex`](packages/algebraic-and-complex-geometry/proveit_research_2026-12-01/tensor/critical_faces.tex)

Package notes: [`README.txt`](packages/algebraic-and-complex-geometry/proveit_research_2026-12-01/README.txt).

#### `arithmetic/chow_generation.tex`

**Theorem** (Exact geometric invariant and determinant bound) · `thm:geometric`

> Under Input C,
>
> ```math
> c_{\mathrm{geom}}(A)=\max_{h\in\mathop{\mathrm{Hilb}}(S_\infty)}|h|/2.
> ```
>
> For $`\delta\gt 0`$, under Input G as well,
>
> ```math
> c_{\mathrm{geom}}(A)\le\mathcal B_\delta\Delta_\Lambda(B)
>  \le K^\delta\Delta_\Lambda(B)
>  \le K^\delta\delta^{\delta/2}m^\delta.
> ```
>
> For $`\delta=0`$, one has $`c_{\mathrm{geom}}(A)=1`$. For every $`n`$, the geometric Chow ring of $`A^n`$ is generated by coordinate pullbacks of classes on powers with at most $`2c_{\mathrm{geom}}(A)`$ factors.

*Proof uses an imported input. Proved in slope, parity and exterior-algebra sections; relies on supplied Input C (Chow equals Tate) and Input G (Graver bound).*

**Theorem** (Arithmetic generation and exact descent) · `thm:descent`

> Under Input C,
>
> ```math
> \begin{aligned}
> c(A/\mathbb F_{q^k})&=\max_{h\in\mathop{\mathrm{Hilb}}(S_k)}|h|/2,\\
>  c(A/\mathbb F_{q^k})&\le d_k c_{\mathrm{geom}}(A).
> \end{aligned}
> ```
>
> Every atom of $`S_k`$ is a sum of at most $`d_k`$ atoms of $`S_\infty`$. Base change induces isomorphisms
>
> ```math
> \mathop{\mathrm{CH}}^*(A^n_{\mathbb F_{q^k}})_\mathbb Q\longrightarrow
>  \mathop{\mathrm{CH}}^*(A^n_{\overline{\mathbb F}_q})_\mathbb Q
> ```
>
> for all $`n\ge1`$ if and only if $`\tau(A)\mid k`$. For the splitting field $`L`$ of the Frobenius polynomial,
>
> ```math
> \tau(A)\mid|\mu(L)|,\qquad
>  \tau(A)\le2[L:\mathbb Q]^2\le2((2g)!)^2.
> ```
>
> Both $`S_k`$ and the exact invariant depend on $`k`$ only through $`\gcd(k,\tau(A))`$.

*Proof uses an imported input. Proved in descent period section with phase-kernel lemma; relies on supplied Input C (Chow groups equal Tate classes).*

**Theorem** (A sharp cyclotomic family) · `thm:cyclotomic`

> Assume Input C. For odd $`M\ge3`$ and a prime $`p\equiv-1\pmod M`$, there is a simple supersingular abelian variety $`A_M/\mathbb F_{p^2}`$ with Frobenius $`p\zeta_M`$ and dimension $`g_M=\varphi(M)/2`$. Its exact law is
>
> ```math
> \boxed{c(A_M/\mathbb F_{p^{2k}})=M/\gcd(M,k)\quad(k\ge1),\quad
>  c_{\mathrm{geom}}(A_M)=1,\quad\tau(A_M)=M.}
> ```
>
> The lower bound is witnessed on $`A_M^{\,2M/\gcd(M,k)}`$. Consequently $`c(A/k)/\dim A`$ is unbounded among simple abelian varieties over finite fields.

*Proof uses an imported input. Proved in cyclotomic family section ("This proves Theorem"); relies on Input C for the Chow formulation.*

**Corollary**

> The positive Hilbert basis generates $`R`$ as a group. For $`\delta\gt 0`$ its members have weight at most
>
> ```math
> 2\mathcal B_\delta\Delta_\Lambda(B)
>  \le2K^\delta\delta^{\delta/2}m^\delta.
> ```
>
> The same vectors generate the nonnegative semigroup.

*Proof uses an imported input. Corollary on positive Hilbert basis argued directly from shifting by all-ones vector; weight bound uses supplied Input G.*

**Proposition** (Exact stable degree) · `prop:exterior`

> The least integer $`c`$ such that every $`\mathcal T_S(n)`$ is generated in even degrees at most $`2c`$ is $`\max_{h\in\mathop{\mathrm{Hilb}}(S)}|h|/2`$. Generation uses factors supported on at most $`2c`$ copy coordinates.

**Proposition** (Exact computation)

> From the Frobenius polynomial and $`p`$, a terminating exact algorithm computes $`\mathop{\mathrm{Hilb}}(S_\infty)`$, $`c_{\mathrm{geom}}(A)`$, $`\tau(A)`$, and all extension-phase values $`c(A/\mathbb F_{q^k})`$. An atom of maximal weight certifies each lower bound.

**Proposition** (The first two missing classes)

> Every $`\mathop{\mathrm{CH}}^*(E^n)_\mathbb Q`$ over $`\mathbb F_{25}`$ for $`n\le5`$ is divisor-generated. On $`E^6`$ the quotient of $`\mathop{\mathrm{CH}}^3(E^6)_\mathbb Q`$ by products of positive-codimension classes of smaller codimension is two-dimensional. In particular its full dimension is $`402`$, while divisor products span dimension $`400`$. After the cubic extension every power is divisor-generated.

<sub>Also in `arithmetic/chow_generation.tex`, not listed: 1 definition, 3 lemmas.</sub>

#### `currents/matrix_current_continuum.tex`

**Theorem** (Universal lattice-to-continuum bracket) · `thm:bracket`

> For every $`d,m\ge1`$, every $`R\succ0`$, and all Hermitian currents $`J_i`$, both constrained searches are feasible and attained, and
>
> ```math
> \boxed{\quad
>  \mathcal H(R,J)-\frac d{12}\mathop{\mathrm{tr}} R
>  \ \le\ \mathcal F(R,J)\ \le\
>  \mathcal H(R,J)+\frac d4\mathop{\mathrm{tr}} R.
>  \quad}
> ```
>
> The construction of the upper bound preserves density, each matrix current, and the occupation bounds exactly. It sends every compactly supported continuum feasible field to a finite-support Fourier state. The coefficient $`d/4`$ is optimal in every dimension. The coefficient $`1/12`$ in the dimension-uniform lower bound $`d\mathop{\mathrm{tr}} R/12`$ is optimal already when $`d=1`$.

**Proposition** (Sharp constants) · `prop:sharp`

> The constant assertions in Theorem \[thm:bracket\] hold.

**Theorem** (Attained matrix duals) · `thm:dual`

> For $`R\succ0`$ and arbitrary Hermitian $`J_i`$,
>
> ```math
> \begin{aligned}
> \mathcal H(R,J)&=\max_{D,B_1,\ldots,B_d\in\mathop{\mathrm{Herm}}_m}
>  \left\lbrace \mathop{\mathrm{tr}}(DR)+\sum_i\mathop{\mathrm{tr}}(B_iJ_i)
>  -\int_{\mathbb R^d}\mathop{\mathrm{tr}}\left(D+\sum_i p_iB_i-|p|^2I_m\right)_+\,\mathrm d p\right\rbrace ,
>  \\
>  \mathcal F(R,J)&=\max_{D,B_1,\ldots,B_d\in\mathop{\mathrm{Herm}}_m}
>  \left\lbrace \mathop{\mathrm{tr}}(DR)+\sum_i\mathop{\mathrm{tr}}(B_iJ_i)
>  -\sum_{k\in\mathbb Z^d}\mathop{\mathrm{tr}}\left(D+\sum_i k_iB_i-|k|^2I_m\right)_+\right\rbrace .
> \end{aligned}
> ```
>
> The integral and sum have bounded support for every choice of dual matrices. The continuum primal minimizer is unique up to Lebesgue-null sets. For any maximizing continuum multipliers it is
>
> ```math
> M_*(p)=\1_{(0,\infty)}
>  \left(D+\sum_i p_iB_i-|p|^2I_m\right).
> ```
>
> It has compact support. The discrete search has a finite-support minimizer; nonuniqueness and partial occupation are possible on zero eigenspaces of the dual matrix at a lattice point.

**Corollary** (Uniform second-order scaled error) · `cor:scaling`

> Let $`A_1,\ldots,A_d\in\mathop{\mathrm{Herm}}_m`$ be arbitrary and $`\rho\gt 0`$. Then
>
> ```math
> \mathcal H(\rho I_m,\rho^{1+1/d}A)
>  =\rho^{1+2/d}\mathcal H(I_m,A),
> ```
>
> and
>
> ```math
> -\frac{md}{12}\rho^{-2/d}
>  \le \frac{\mathcal F(\rho I_m,\rho^{1+1/d}A)}{\rho^{1+2/d}}
>            -\mathcal H(I_m,A)
>  \le\frac{md}{4}\rho^{-2/d}.
> ```
>
> The bounds hold simultaneously for all Hermitian $`A_i`$, including $`\rho`$\-dependent unbounded choices.

**Theorem** (Exact parametric continuum formula) · `thm:radial`

> Let
>
> ```math
> K=(2\rho/\kappa_d)^{1/d}.
> ```
>
> For each $`r\ge0`$ there is a unique pair $`L\lt U`$, with $`L\ge-K/2^{1/d}`$ and $`U\gt 0`$, satisfying
>
> ```math
> \begin{aligned}
> U^d-L|L|^{d-1}&=K^d,\\
>  r&=\frac{d}{(d+1)K^d}
>         \big(U^{d+1}-|L|^{d+1}\big).
> \end{aligned}
> ```
>
> The exact value is
>
> ```math
> \boxed{\quad E_d(\rho,r)=
>  \frac{\rho d}{(d+2)K^d}
>        \big(U^{d+2}-L|L|^{d+1}\big).\quad}
> ```
>
> For positive $`a`$, the unique continuum minimizer is, almost everywhere,
>
> ```math
> M_*(p)=\1_{\lbrace L\lt |p|\lt U\rbrace }P_+(p)
>               +\1_{\lbrace L\lt -|p|\lt U\rbrace }P_-(p).
> ```
>
> An attained matrix dual certificate is
>
> ```math
> D=-LU I_m,\qquad B_i=(L+U)\mathsf C_i.
> ```

**Theorem** (Exact singularity and divergent curvature) · `thm:cusp`

> For every $`d\ge2`$, put $`E_c=\rho dK^2/(d+2)`$ and $`\delta=r-r_c`$. Then
>
> ```math
> \boxed{\quad
>  E_d(\rho,r)=E_c+\rho K\delta
>  +\frac{\rho d}{d+1}K^{(d-1)/d}|\delta|^{1+1/d}
>  +O(|\delta|^{1+2/d}).\quad}
> ```
>
> The constant in the remainder is for fixed $`d,\rho`$ as $`\delta\to0`$. The energy is continuously differentiable at $`r_c`$ and is twice continuously differentiable on either side, but is not twice differentiable at $`r_c`$. More precisely,
>
> ```math
> \frac{\partial^2 E_d}{\partial r^2}(\rho,r)
>  \sim\frac\rho d K^{(d-1)/d}
>       |r-r_c|^{-(d-1)/d}
>  \qquad(r\to r_c,\ r\ne r_c).
> ```
>
> All formulas are per internal component; multiply by $`m`$ for the full energy.

**Corollary** (A resolved transition for the finite torus) · `cor:resolved`

> Let $`e_d(s)=E_d(1,s)`$, $`K_0=(2/\kappa_d)^{1/d}`$, $`s_c=dK_0/(d+1)`$, and $`c_d^*=dK_0^{(d-1)/d}/(d+1)`$. For the torus Clifford functional write $`\mathcal F_d(\rho,a)=\mathcal F(\rho I_m,(\rho a\mathsf C_i)_i)`$. For all $`\rho\gt 0`$ and all $`s\ge0`$,
>
> ```math
> -\frac d{12}\rho^{-2/d}\le
>  \frac{\mathcal F_d(\rho,\rho^{1/d}s/d)}{m\rho^{1+2/d}}
>              -e_d(s)
>  \le\frac d4\rho^{-2/d}.
> ```
>
> If $`q_\rho\to0`$, $`q_\rho\ne0`$, and $`\rho^{2/d}|q_\rho|^{1+1/d}\to\infty`$, then
>
> ```math
> \frac{
>  \mathcal F_d(\rho,\rho^{1/d}(s_c+q_\rho)/d)/(m\rho^{1+2/d})
>        -e_d(s_c)-K_0q_\rho}
>  {|q_\rho|^{1+1/d}}
>  \longrightarrow c_d^*.
> ```
>
> Equivalently, every shrinking scaled-current window $`|q_\rho|\gg\rho^{-2/(d+1)}`$ resolves the continuum singularity.

<sub>Also in `currents/matrix_current_continuum.tex`, not listed: 3 lemmas.</sub>

#### `tensor/critical_faces.tex`

**Proposition** (Exact finite-power extraction; prior formula) · `prop:exact`

> For every $`n\ge1`$,
>
> ```math
> \mathcal Q_n=
>  \sum_{\substack{k\in\mathbb Z_{\ge0}^J\\\mathbf 1^{\mathsf T}k=n}}
>  \frac{n!}{\prod_jk_j!}\prod_jw_j^{k_j}\,
>  q^{\min_{U\in\mathcal U}c_U\cdot k}.
> ```

**Theorem** (Critical-face law) · `thm:main`

> For the graph mixture in Proposition \[prop:exact\], use the entropy point, face, lattice, penalty, and Gaussian cone defined above. For every residue $`b\in\lbrace 0,\ldots,h-1\rbrace`$, as $`n\to\infty`$ with $`n\equiv b\pmod h`$,
>
> ```math
> \mathcal Q_n\sim C_b\,B^n n^{-r/2},
> ```
>
> where
>
> ```math
> C_b=
>  \frac{\gamma_F\,\mathop{\mathrm{covol}}\Lambda}
>  {(2\pi)^{r/2}\sqrt{\det V_D}}
>  \sum_{t\in ba+\Lambda}e^{-\phi(t)}.
> ```
>
> Every $`C_b`$ is finite and strictly positive. In particular
>
> ```math
> \log_q\mathcal Q_n
>    =n\log_q B-\frac r2\log_q n+\log_q C_{n\bmod h}+o(1).
> ```
>
> The definitions are independent of the choice of integral row basis $`D`$, in the sense that the resulting constants and exponent are unchanged.

**Corollary** (All logarithmic losses are half-integers) · `cor:halfinteger`

> For every fixed graph mixture, the coefficient of $`-\log n`$ in $`\log\mathcal Q_n-n\log B`$ belongs to $`\lbrace 0,\tfrac12,1,\ldots,\tfrac{J-1}{2}\rbrace`$. At a critical parameter the coefficient is determined by the smallest face containing $`v`$, even if the full active-cut polytope has larger dimension.

**Corollary** (A universal half-gap) · `cor:halfgap`

> For every fixed graph mixture in Proposition \[prop:exact\], the limit
>
> ```math
> L=\lim_{n\to\infty}\frac{\mathcal Q_n}{B^n}
> ```
>
> exists and satisfies
>
> ```math
> L\in[0,1/2]\cup\lbrace 1\rbrace .
> ```
>
> In particular no such mixture has a limiting normalized extractable dimension strictly between one half and one. Both endpoints $`1/2`$ and $`1`$ occur.

**Corollary** (Independent lattice and Gaussian-cone limits) · `cor:output`

> Along $`n\equiv b\pmod h`$, under \[eq:outputlaw\],
>
> ```math
> \left(DK,\frac{K-np}{\sqrt n}\right)
>  \ \Longrightarrow\ (T_b,Z_C),
> ```
>
> where $`T_b`$ and $`Z_C`$ are independent. The lattice law is
>
> ```math
> \mathbb P(T_b=t)=\frac{e^{-\phi(t)}}
>  {\sum_{u\in ba+\Lambda}e^{-\phi(u)}},\qquad t\in ba+\Lambda,
> ```
>
> and $`Z_C`$ is the Gaussian with covariance $`\Sigma_F`$, conditioned on the cone in \[eq:gamma\]. Thus normal cut imbalances have bounded lattice scale, while the remaining fluctuations have scale $`\sqrt n`$ and are cut off by the critical cone.

**Proposition** (Critical solid-angle realization) · `prop:cone`

> Let $`J\ge2`$, and let $`C`$ be a full-dimensional rational polyhedral cone in $`T=\lbrace z\in\mathbb R^J:\mathbf 1^{\mathsf T}z=0\rbrace`$. For every integer $`q\ge2`$ there is a direct sum of $`J`$ graph tensors on a path, with an integer $`M\ge0`$, whose endpoint extraction dimensions satisfy
>
> ```math
> \frac{\mathcal Q_n}{(Jq^M)^n}\longrightarrow\mathbb P(G\in C),
> ```
>
> where $`G`$ is an isotropic centered Gaussian on $`T`$. In particular the leading constant at a degenerate critical point need not be $`1`$ or $`1/2`$.

**Proposition** (Water-level formula) · `prop:water`

> There is a unique number $`y\gt \min_jw_j`$ satisfying
>
> ```math
> \sum_{j=1}^m\left(\log\frac{y}{w_j}\right)_+=\log q.
> ```
>
> The exponential base and entropy point are
>
> ```math
> B=\sum_j\max(w_j,y),\qquad
>  p_j=\frac{\max(w_j,y)}B,
> ```
>
> and the multiplier is
>
> ```math
> v_j=\frac{(\log(y/w_j))_+}{\log q}.
> ```
>
> Let $`\ell=|\lbrace j:w_j\lt y\rbrace |`$ and $`z=|\lbrace j:w_j=y\rbrace |`$. Then $`\dim F=\ell-1`$, whereas the full active-cut polytope has dimension $`\ell+z-1`$. Thus the loss is $`n^{-(\ell-1)/2}`$, including at a boundary where $`z\gt 0`$.

**Theorem** (Two critical transitions) · `thm:example`

> The following asymptotics hold as $`n\to\infty`$:
>
> | Wire dimension | Exponential base | Leading normalized dimension |
> | --- | --- | --- |
> | $`q=2,3`$ | $`q+20`$ | $`\mathcal Q_n/B^n\to1`$ |
> | $`q=4`$ | $`24`$ | $`\mathcal Q_n/24^n\to\tfrac12`$ |
> | $`4\lt q\lt 64`$ | $`4\sqrt q+16`$ | $`\mathcal Q_n/B^n\sim C(q)n^{-1/2}`$ |
> | $`q=64`$ | $`48`$ | $`\mathcal Q_n/48^n\sim\dfrac{7\sqrt3}{20\sqrt\pi}n^{-1/2}`$ |
> | $`q\gt 64`$ | $`12q^{1/3}`$ | $`\mathcal Q_n/B^n\sim C_{n\bmod3}(q)n^{-1}`$ |
>
> For $`4\lt q\lt 64`$, set $`s=2\sqrt q/B(q)`$. Then
>
> ```math
> C(q)=\frac1{\sqrt{4\pi s}}
>  \left(1+\frac1{2\sqrt q-1}+\frac1{\sqrt q/2-1}\right).
> ```
>
> For $`q\gt 64`$, put $`\mu=(4q^{1/3},q^{1/3},q^{1/3}/4)`$ and define
>
> ```math
> C_b(q)=\frac{3\sqrt3}{2\pi}
>  \sum_{\substack{z\in\mathbb Z_{\ge0}^3\\\min_j z_j=0\\
>                    z_1+z_2+z_3\equiv b\pmod3}}
>  \mu_1^{-z_1}\mu_2^{-z_2}\mu_3^{-z_3}.
> ```
>
> These sums are positive and exponentially convergent.

<sub>Also in `tensor/critical_faces.tex`, not listed: 2 lemmas, 1 remark.</sub>

## Real and complex analysis

### fabius-derivatives

**Three universal derivatives and an obstruction at the fourth** — [`fabius.tex`](packages/real-and-complex-analysis/fabius-derivatives/fabius.tex)

Package notes: [`README.txt`](packages/real-and-complex-analysis/fabius-derivatives/README.txt).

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

### projection_dimension_research

**Countable projection-dimension spectra and arithmetic singularity of Cantor convolutions** — [`projection_spectrum.tex`](packages/real-and-complex-analysis/projection_dimension_research/projection_spectrum.tex)

Package notes: [`README.md`](packages/real-and-complex-analysis/projection_dimension_research/README.md).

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

> Assume \[eq:bm\]. For every direction $`v`$ the following are equivalent:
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

> Under \[eq:bm\], in the planar chart $`\nu_t=\mathop{\mathrm{Law}}(X_1+tX_2)`$, let $`J`$ be any nonempty open interval with rational endpoints and let $`\rho:[1,\infty)\to(0,\infty)`$ be a positive gauge tending to zero, whose values at positive integers are uniformly computable reals. There exists a computable Liouville number $`t\in J`$ such that $`\nu_t`$ is singular, exact-dimensional of dimension one, Rajchman, and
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

## Convex and metric geometry

### nearly_euclidean_hyperbolicity

**Nearly Euclidean hyperbolicity cones without semidefinite lifts — A fixed-degree, centrally symmetric, uniformly convex strengthening of the claimed counterexample to the Projected Lax Conjecture** — [`paper.tex`](packages/convex-and-metric-geometry/nearly_euclidean_hyperbolicity/paper.tex)

Package notes: [`README.md`](packages/convex-and-metric-geometry/nearly_euclidean_hyperbolicity/README.md).

**Theorem** (Fixed-degree near-ball obstruction) · `thm:main`

> Let $`p`$ be a real homogeneous polynomial of degree $`d\ge1`$ on $`\mathbb R^n`$, hyperbolic in a direction $`e`$, with $`K=K(p,e)`$ having no finite semidefinite lift. For each $`0\lt \epsilon\lt 1`$ there is a homogeneous polynomial $`P_\epsilon(t,y)`$ of degree $`4d`$, hyperbolic with respect to $`(1,0)`$, such that its cone is
>
> ```math
> K(P_\epsilon,(1,0))=\lbrace (t,ty):t\gt 0,\ y\in C_\epsilon\rbrace \ \cup\ \lbrace (0,0)\rbrace ,
> ```
>
> where $`C_\epsilon\subset\mathbb R^n`$ is a compact convex body satisfying:
>
> **(i)** $`C_\epsilon=-C_\epsilon`$ and $`(1-\epsilon)\mathbb B_n\subset C_\epsilon\subset\mathbb B_n`$.
>
> **(ii)** For $`x,y\in C_\epsilon`$, $`0\le\theta\le1`$, and $`w=(1-\theta)x+\theta y`$,
>
> ```math
> w+\frac{\theta(1-\theta)}4\left\lVert x-y\right\rVert^2\mathbb B_n\subset C_\epsilon.
> ```
>
> **(iii)** There is a boundary point $`a_\epsilon`$ with $`T_{a_\epsilon}C_\epsilon`$ linearly isomorphic to $`K`$. Consequently every cap $`C_\epsilon\cap(a_\epsilon+\rho\mathbb B_n)`$, $`\rho\gt 0`$, has no finite semidefinite lift, nor does $`C_\epsilon`$ or its homogenizing cone.
>
> **(iv)** $`P_\epsilon`$ can be scaled so that coefficientwise
>
> ```math
> P_\epsilon(t,y)\longrightarrow (t^2-\left\lVert y\right\rVert^2)^{2d}\qquad(\epsilon\downarrow0).
> ```
>
> **(v)** $`C_\epsilon^\circ`$ is a centrally symmetric semialgebraic convex body with $`C^{1,1}`$ boundary, satisfies $`\mathbb B_n\subset C_\epsilon^\circ\subset(1-\epsilon)^{-1}\mathbb B_n`$, and has no finite semidefinite lift.

**Theorem** (Finite tests and robust size obstruction) · `thm:robust`

> If $`C`$ is any compact full-dimensional convex body with no finite semidefinite lift, then for every $`r\ge1`$ there are finitely many $`x_i\in C`$ and unit vectors $`u_j`$ such that the nonnegative matrix
>
> ```math
> M_{ij}=h_C(u_j)-\left\langle x_i,u_j\right\rangle,\qquad h_C(u)=\max_{x\in C}\left\langle x,u\right\rangle,
> ```
>
> has positive semidefinite rank greater than $`r`$. Moreover there is a number $`\eta_r(C)\gt 0`$ such that no compact convex body with a size-$`r`$ lift lies within Hausdorff distance $`\eta_r(C)`$ of $`C`$. Both assertions apply to $`C_\epsilon`$, its polar, and every cap in Theorem \[thm:main\]\(iii).

**Theorem** (A two-way reduction of lift size) · `thm:transfer`

> The construction of Theorem \[thm:main\] is defined for every hyperbolic seed $`p`$, without a nonliftability assumption. Let $`s(S)`$ denote the least finite semidefinite lift size of a set $`S`$, with $`s(S)=+\infty`$ if none exists. For its seed cone $`K`$ and the symmetric body $`C_\epsilon`$ one has
>
> ```math
> s(K)\le s(C_\epsilon)+n+2,
>  \qquad s(C_\epsilon)\le 2s(K)+2n+2.
> ```
>
> In particular, finite liftability is equivalent for the original cone and the near-Euclidean body. The nonsymmetric intermediate body $`W_\delta`$ satisfies $`s(K)\le s(W_\delta)+n+2`$ and $`s(W_\delta)\le s(K)+n+1`$.

**Proposition** (Hausdorff closure at fixed matrix size) · `prop:closed`

> Let compact convex bodies $`C_k`$ with size-$`r`$ semidefinite lifts converge in Hausdorff distance to a compact full-dimensional convex body $`C`$. Then $`C`$ has a size-$`r`$ lift.

**Proposition** (Tangent cones inherit liftability) · `prop:tangent`

> If a compact full-dimensional convex body $`C\subset\mathbb R^n`$ has a finite semidefinite lift, then $`T_a C`$ has a finite semidefinite lift at every $`a\in C`$.

**Corollary** (One fixed dimension and degree) · `cor:existence`

> Assume OpenAI 095.1. There exist integers $`n,D`$ for which the family in Theorem \[thm:main\] exists for every $`\epsilon\in(0,1)`$, with $`D=4d`$ for the degree $`d`$ of any seed counterexample. In the fixed-dimensional coefficient space of degree-$`D`$ homogeneous polynomials, a power of the Lorentz quadratic belongs to the closure of polynomials defining nonliftable hyperbolicity cones.

**Corollary** (Unbounded SDP size at increasing precision) · `cor:approx`

> Fix $`\epsilon\gt 0`$ in the above construction. For each integer $`r`$ there is a positive approximation tolerance below which no compact convex body of semidefinite lift size at most $`r`$ approximates $`C_\epsilon`$, its polar, or any specified cap from Theorem \[thm:main\]\(iii) in Hausdorff distance. Nevertheless each admits arbitrarily close polyhedral approximations (hence finite semidefinite approximations).

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

### proveit_flat_square_and_companion_theorems

**Convex geometry** — [`ellipsoid/harmonic_ellipsoid.tex`](packages/convex-and-metric-geometry/proveit_flat_square_and_companion_theorems/ellipsoid/harmonic_ellipsoid.tex)

**A flat square that escapes every Hilbert–Schmidt ellipsoid** — [`plane/flat_square.tex`](packages/convex-and-metric-geometry/proveit_flat_square_and_companion_theorems/plane/flat_square.tex)

**One list of rational squares with every infinite compact zero-dimensional accumulation space** — [`squares/universal_square_packings.tex`](packages/convex-and-metric-geometry/proveit_flat_square_and_companion_theorems/squares/universal_square_packings.tex)

Package notes: [`READ_ME.txt`](packages/convex-and-metric-geometry/proveit_flat_square_and_companion_theorems/READ_ME.txt).

#### `ellipsoid/harmonic_ellipsoid.tex`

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

#### `plane/flat_square.tex`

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

#### `squares/universal_square_packings.tex`

**Theorem** · `univ`

> For every infinite compact metrizable zero-dimensional space $`X`$, the unit square admits a packing by the stock \[stock\], with all vertices rational and disjoint tile interiors. The uncovered set equals the tile accumulation set and is homeomorphic to $`X`$. Its area is zero.

**Theorem**

> A packing using the stock \[stock\] has a Cantor uncovered set $`K`$ carrying a probability measure $`\mu`$ and constants $`c,C\gt 0`$ with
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

### renewal_and_convexity_2026-12-01

**Sharp information stability for the even $`L_p`$ Minkowski problem — Exact nonlinear moduli, entropy contraction, and near-disk extremizers** — [`convexity/convex_inverse_stability.tex`](packages/convex-and-metric-geometry/renewal_and_convexity_2026-12-01/convexity/convex_inverse_stability.tex)

**A Common Renewal Clock for Overlapping Random Series — Logarithmic errors, Gaussian fluctuations, and exact moment exponents with applications to divisors of prime predecessors** — [`probability/renewal_small_balls.tex`](packages/convex-and-metric-geometry/renewal_and_convexity_2026-12-01/probability/renewal_small_balls.tex)

Package notes: [`README.txt`](packages/convex-and-metric-geometry/renewal_and_convexity_2026-12-01/README.txt).

#### `convexity/convex_inverse_stability.tex`

**Theorem** (Sharp information stability) · `thm:main`

> Let $`p\ge0`$. Suppose $`S_pL=fS_pK`$, with
>
> ```math
> 0\lt \mathop{\rm ess\,inf}f\le\mathop{\rm ess\,sup}f\lt \infty,
>  \qquad
>  \delta=\mathop{\rm ess\,sup}\log f-
>           \mathop{\rm ess\,inf}\log f.
> ```
>
> Essential bounds may be taken with respect to either measure. Put $`P=\nu_K`$, $`Q=\nu_L`$, and let
>
> ```math
> \,\mathrm d P_f=\frac{f}{\int f\,\mathrm d P}\,\mathrm d P.
> ```
>
> Then
>
> ```math
> \mathop{\mathrm{KL}}(P\Vert Q)+\mathop{\mathrm{KL}}(Q\Vert P_f)\le\mathop{\mathrm{KL}}(P\Vert P_f).
> ```
>
> In particular,
>
> ```math
> \begin{aligned}
> \mathop{\mathrm{TV}}(P,Q)&\le T(\delta):=\tanh(\delta/4),\\
>  J(P,Q)&\le\delta\tanh(\delta/4),\\
>  \mathop{\mathrm{KL}}(P\Vert Q),\ \mathop{\mathrm{KL}}(Q\Vert P)&\le H(\delta),
> \end{aligned}
> ```
>
> where
>
> ```math
> H(\delta)=\log\frac{e^\delta-1}{\delta}-1+
>                  \frac{\delta}{e^\delta-1}\quad(\delta\gt 0),
>  \qquad H(0)=0.
> ```
>
> For each fixed $`p\ge0`$ and each $`D\gt 0`$, the supremum of each left-hand side in \[eq:TV\]–\[eq:KL\] over all admissible pairs with $`\delta\le D`$ equals the corresponding right-hand side at $`D`$. This remains true if $`n=2`$, $`K`$ is the unit disk, and $`L`$ is required to be smooth, strictly convex, centrally symmetric, and within any prescribed positive Hausdorff distance of the unit disk.

*Proof uses an imported input. Sections on exact moduli and geometric sharpness; applies first variation to the imported logarithmic Brunn-Minkowski theorem of OpenAI family 091.*

**Theorem** (Averaged support stability) · `thm:shape`

> In Theorem \[thm:main\], let $`p\gt 0`$, $`t=\mathop{\mathrm{TV}}(P,Q)`$, and let $`\mu=P\wedge Q`$ be the measure with density $`\min(1,r)`$ relative to $`P`$. Thus $`\mu(\mathbb S^{n-1})=1-t`$. Write
>
> ```math
> g_- =\mathop{\rm ess\,inf}g,\quad
>  g_+ =\mathop{\rm ess\,sup}g,\quad
>  m=(g_-+g_+)/2,\quad
>  b=(\log R-m)/p.
> ```
>
> Then
>
> ```math
> \left(\int|\log(h_L/h_K)-b|^2\,\mathrm d\mu\right)^{1/2}
>  \le\frac1p\left(\sqrt{\delta t}+\frac\delta2\sqrt{1-t}\right)
>  \le\frac1p\left(\sqrt{\delta T(\delta)}+\frac\delta2\right).
> ```
>
> The $`1/p`$ order cannot be improved, uniformly over convex bodies, even when $`P=Q`$ and the volumes are equal.

**Proposition** (Volume control and the scale exception) · `prop:volume`

> With the preceding notation, put $`c=(1-p/n)\log R`$. Then
>
> ```math
> \int g\,\mathrm d P+\mathop{\mathrm{KL}}(P\Vert Q)
>  \le c\le
>  \int g\,\mathrm d Q-\mathop{\mathrm{KL}}(Q\Vert P),
> ```
>
> and in particular $`g_-\le c\le g_+`$. If $`p\ne n`$, this bounds $`\log(V_L/V_K)`$ by dividing that interval by $`1-p/n`$, reversing the order when this coefficient is negative. For example, if $`|\log f|\le\varepsilon`$, then
>
> ```math
> \left|\log\frac{V_L}{V_K}\right|
>        \le\frac{n\varepsilon}{|n-p|}\qquad(p\ne n).
> ```
>
> At $`p=n`$, volume cannot be recovered from $`S_pK`$: for every $`a\gt 0`$, $`S_n(aK)=S_nK`$.

**Corollary** (Fisher-type response contraction) · `cor:local`

> Let $`K_s`$ be a family through $`K_0=K`$. Suppose all relevant measures have positive densities with respect to one finite measure and, for bounded functions $`a,v`$, the logarithmic density ratios have the expansions
>
> ```math
> \log\frac{\,\mathrm d\nu_{K_s}}{\,\mathrm d\nu_K}=sa+o(s),\qquad
>  \log\frac{\,\mathrm d S_pK_s}{\,\mathrm d S_pK}=sv+o(s)
>  \quad\text{in }L^\infty(\nu_K).
> ```
>
> Equivalently, write the scores as
>
> ```math
> a=\left.\partial_s\log\frac{\,\mathrm d\nu_{K_s}}{\,\mathrm d\nu_K}\right|_{s=0},
>  \qquad
>  v=\left.\partial_s\log\frac{\,\mathrm d S_pK_s}{\,\mathrm d S_pK}\right|_{s=0}.
> ```
>
> Then, with expectation under $`P=\nu_K`$,
>
> ```math
> \mathbb E a^2\le\mathbb E(av),\qquad
>  \mathbb E a^2+\mathbb E\bigl(a-(v-\mathbb E v)\bigr)^2\le\mathop{\mathrm{Var}}_P(v).
> ```
>
> In particular $`\|a\|_{L^2(P)}\le\|v-\mathbb E v\|_{L^2(P)}`$.

<sub>Also in `convexity/convex_inverse_stability.tex`, not listed: 3 lemmas, 2 remarks.</sub>

#### `probability/renewal_small_balls.tex`

**Theorem** (Uniform renewal approximation) · `thm:renewal`

> Suppose \[eq:concentration\] holds and
>
> ```math
> h\lt \beta\mu.
> ```
>
> There is a deterministic constant $`C\lt \infty`$ and, almost surely, a finite random constant $`C_U`$ such that, for all real $`t\ge0`$,
>
> ```math
> -h\ \le\ \log F_U(t)+hN(t)
>        \ \le\ C_U+C\log(2+t).
> ```
>
> In particular,
>
> ```math
> \sup_{0\le t\le T}|\log F_U(t)+hN(t)|
>        =O_U(\log(2+T)).
> ```
>
> The theorem holds simultaneously for every member of any prescribed countable collection of finite digit laws satisfying \[eq:subcritical\], on the same environment. Constants may depend on the digit law; uniformity over all digit laws is not asserted.

**Corollary** (A single fluctuation process) · `cor:fluctuations`

> Let $`F_{1,U},\ldots,F_{m,U}`$ come from a fixed finite collection of digit laws satisfying the theorem, and put $`h_i=-\log a_i`$. In $`D([0,1],\mathbb R^m)`$, with its usual Skorokhod topology,
>
> ```math
> \left(\frac{\log F_{i,U}(Tu)+h_iTu/\mu}{\sqrt T}
>                           \right)_{i=1}^m
>  \ \Longrightarrow\
>  \left(-\frac{h_i\sigma}{\mu^{3/2}}W(u)\right)_{i=1}^m,
>  \qquad T\longrightarrow\infty,
> ```
>
> where $`W`$ is one standard Brownian motion. Thus the limiting covariance at time $`u`$ is $`u\sigma^2\mu^{-3}(h_ih_j)_{i,j}`$. Almost surely,
>
> ```math
> \begin{aligned}
> \frac{\log F_{i,U}(t)}t&\longrightarrow-\frac{h_i}{\mu},\\
>  \limsup_{t\to\infty}
>  \frac{\log F_{i,U}(t)+h_it/\mu}{\sqrt{2t\log\log t}}
>      &=\frac{h_i\sigma}{\mu^{3/2}},\\
>  \liminf_{t\to\infty}
>  \frac{\log F_{i,U}(t)+h_it/\mu}{\sqrt{2t\log\log t}}
>      &=-\frac{h_i\sigma}{\mu^{3/2}}.
> \end{aligned}
> ```
>
> Moreover,
>
> ```math
> \frac{\log F_{i,U}(t)}{h_i}
>        -\frac{\log F_{j,U}(t)}{h_j}=O_U(\log(2+t)).
> ```

**Theorem** (All positive moments and large masses) · `thm:moments`

> Assume $`U`$ is uniform on $`(0,1)`$ and $`e^{-1}\lt a\lt 1`$. For every real $`q\gt 0`$, there are constants $`C_q\lt \infty`$ and $`t_q\lt \infty`$ such that, for $`t\ge t_q`$,
>
> ```math
> a^q e^{-(1-a^q)t}
>  \ \le\ \mathbb E F_U(t)^q
>  \ \le\ C_q(1+t)^{\max(q-1,0)}e^{-(1-a^q)t}.
> ```
>
> Consequently,
>
> ```math
> \boxed{\displaystyle
>  \lim_{t\to\infty}\frac1t\log\mathbb E F_U(t)^q=a^q-1
>  \quad(q\gt 0).}
> ```
>
> For $`Z_t=-t^{-1}\log F_U(t)`$ and every $`0\lt x\lt h=-\log a`$,
>
> ```math
> \boxed{\displaystyle
>  \lim_{t\to\infty}\frac1t\log\mathbb P\lbrace Z_t\le x\rbrace
>  =-\left[1-\frac{x}{h}+\frac{x}{h}\log\frac{x}{h}\right].}
> ```
>
> This is a large-deviation law for masses larger than their typical exponential scale. Proposition \[prop:small-mass-deviations\] gives the matching small-mass tail for $`h\lt x\lt 1`$. No claim is made about a large-deviation principle on the entire half-line.

**Corollary** (Exact quenched negative-moment threshold)

> Under Theorem \[thm:renewal\], almost surely, for every $`s\gt 0`$,
>
> ```math
> \mathbb E_A[\left\lVert X_U\right\rVert_\infty^{-s}\mid U]\lt \infty
>  \quad\Longleftrightarrow\quad 0\lt s\lt h/\mu.
> ```
>
> In particular the negative moment diverges at $`s=h/\mu`$.

**Corollary** (Mixed positive moments on a common environment) · `cor:mixed-moments`

> In the uniform model, let $`F_{1,U},\ldots,F_{m,U}`$ be admissible conditional masses on one environment, with $`h_j=-\log a_j\lt 1`$. For any positive real $`p_1,\ldots,p_m`$,
>
> ```math
> \lim_{t\to\infty}\frac1t\log
>  \mathbb E\prod_{j=1}^mF_{j,U}(t)^{p_j}
>        =\prod_{j=1}^ma_j^{p_j}-1.
> ```

**Proposition** (Small-mass deviations below the cancellation threshold) · `prop:small-mass-deviations`

> Let $`(U_i)_{i\ge1}`$ be independent uniform random variables on $`(0,1)`$, let
>
> ```math
> R_n=\prod_{i=1}^nU_i,\qquad B_i=R_{i-1}(1-U_i),\qquad R_0=1,
> ```
>
> and let $`(C_i)_{i\ge1}`$ be independent identically distributed finite-valued marks in a finite-dimensional normed real vector space, independent of the uniforms. Assume that $`\|C_i\|\le1`$,
>
> ```math
> a=\mathbb P(C_i=0)\in(e^{-1},1),\qquad h=-\log a.
> ```
>
> For $`t\gt 0`$, define
>
> ```math
> F_t(U)=\mathbb P_C\!\left(
>    \left\|\sum_{i\ge1}B_iC_i\right\|\lt e^{-t}\,\mid\,U
>  \right),\qquad
>  Z_t=-\frac{\log F_t(U)}{t}.
> ```
>
> Writing $`I(r)=r\log r-r+1`$, one has, for every $`h\lt x\lt 1`$,
>
> ```math
> \lim_{t\to\infty}\frac1t\log\mathbb P_U(Z_t\ge x)
>  =-I(x/h).
> ```
>
> Thus the same Poisson rate function governs the small-mass tail in this range. This proposition makes no assertion at or above $`x=1`$, and does not assert a large-deviation principle on the whole half-line.

**Corollary** (Synchronized arithmetic fluctuations) · `cor:arithmetic`

> Assume the accepted prime-predecessor theorem. Fix nonzero matrices $`A_1,\ldots,A_m`$ with $`a_{A_i}\gt e^{-1}`$. For every bounded continuous $`\varphi:\mathbb R^m\to\mathbb R`$,
>
> ```math
> \begin{gathered}
> \lim_{t\to\infty}\lim_{X\to\infty}
>  \mathbb E_{3\le p\le X}\,
>  \varphi\left(
>  \left(\frac{\log F_{A_i,p}(t)+h_{A_i}t}
>                    {h_{A_i}\sqrt t}\right)_{i=1}^m\right)\\
>  =\mathbb E\varphi(Z,\ldots,Z),\qquad Z\sim N(0,1).
> \end{gathered}
> ```
>
> For every $`q\gt 0`$ and every such $`A`$,
>
> ```math
> \lim_{t\to\infty}\frac1t\log
>        \left(\lim_{X\to\infty}\mathbb E_{3\le p\le X}F_{A,p}(t)^q\right)
>        =a_A^q-1.
> ```
>
> In the common limiting environment, the iterated-logarithm constants are $`\pm h_A`$, and $`\log F_{A_i,U}/h_{A_i}-\log F_{A_j,U}/h_{A_j}=O_U(\log(2+t))`$.

<sub>Also in `probability/renewal_small_balls.tex`, not listed: 3 lemmas, 1 remark.</sub>

## Theoretical computer science

### ai_math_research

**A singly exponential determinant bound for primitive integer relations — Graver norms, bounded integer programs, and lattice normalization** — [`determinant_bounds.tex`](packages/theoretical-computer-science/ai_math_research/determinant_bounds.tex)

**Recovering lattice isometries** — [`lattice_recovery.tex`](packages/theoretical-computer-science/ai_math_research/lattice_recovery.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/ai_math_research/README.txt).

Imported inputs, stated below but not proved in the packet: Theorem (Supplied Euclidean Steinitz estimate) `thm:input`.

#### `determinant_bounds.tex`

**Theorem** (Determinant bound for primitive relations) · `thm:main`

> Assume Theorem \[thm:input\]. For every integer matrix $`A`$ of rank $`r\ge1`$ and every Graver element $`g\in\mathcal G(A)`$,
>
> ```math
> \boxed{\left\lVert g\right\rVert_1\le\mathcal B_r\Delta_{\!\Lambda}(A)\le K^r\Delta_{\!\Lambda}(A).}
> ```
>
> There is no restriction on the number of columns, their multiplicities, their entry sizes, or the dimension in which the column lattice is embedded.

**Theorem** (Proximity with arbitrary integral box constraints) · `thm:proximity`

> Let $`A`$ have rank $`r\ge1`$, and let
>
> ```math
> P=\lbrace x\in\mathbb R^n:Ax=b,\ \ell\le x\le u\rbrace ,
>  \qquad \ell,u\in(\mathbb Z\cup\lbrace \pm\infty\rbrace )^n.
> ```
>
> Suppose $`x^*`$ is an optimal vertex for minimizing $`c^Tx`$ over $`P`$, and that an optimal integer solution exists. Then there is an optimal integer solution $`z^*`$ such that
>
> ```math
> \boxed{\left\lVert z^*-x^*\right\rVert_1\le(r+1)\mathcal B_r\Delta_{\!\Lambda}(A)
>               \le(r+1)K^r\Delta_{\!\Lambda}(A).}
> ```
>
> In particular, the last bound is at most $`(2K)^r\Delta_{\!\Lambda}(A)`$.

**Corollary** (Covolume lower bound) · `cor:covolume`

> For $`\Lambda'=T\Lambda`$ in these coordinates,
>
> ```math
> \mathop{\mathrm{covol}}(\Lambda')\ge
>  \frac{1}{\Delta_{\!\Lambda}(A)}\sqrt{\frac{r!}{r^r}}.
> ```

**Corollary** (Davenport constants of arbitrary lattice sets) · `cor:davenport`

> Let $`X`$ be a finite subset of a lattice, spanning a real space of dimension $`r\ge1`$. Let $`\Lambda_X`$ be the lattice generated by $`X`$, and let $`\Delta_X`$ be the largest index of a sublattice generated by $`r`$ independent members of $`X`$. Every irreducible zero-sum sequence over $`X`$ has length at most $`\mathcal B_r\Delta_X`$.

**Corollary** · `cor:fiber`

> Let $`x,y`$ be integer points satisfying $`Ax=Ay`$ and the same box constraints. There is a finite sequence of feasible integer points from $`x`$ to $`y`$ whose successive differences are Graver elements of norm at most $`\mathcal B_r\Delta_{\!\Lambda}(A)`$. Every intermediate point lies coordinatewise between $`x`$ and $`y`$.

**Proposition** · `prop:lower`

> For every $`r\ge1`$ and integer $`D\ge2`$, there is a rank-$`r`$ integer matrix with $`\Delta_{\!\Lambda}=D`$ and a Graver element of norm $`(r+1)D-1`$.

Stated in the paper but not proved there:

**Theorem** (Supplied Euclidean Steinitz estimate) · `thm:input`

> There is an absolute constant $`C_{\mathrm S}\ge1`$ such that every finite sequence $`v_1,\ldots,v_N\in\mathbb R^r`$ satisfying $`\left\lVert v_i\right\rVert_2\le1`$ and $`\sum_i v_i=0`$ admits a permutation $`\pi`$ for which
>
> ```math
> \left\lVert \sum_{i=1}^k v_{\pi(i)}\right\rVert_2\le C_{\mathrm S}\sqrt r
>  \quad(0\le k\le N).
> ```
>
> Repetitions and zero vectors are allowed.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `determinant_bounds.tex`, not listed: 1 definition, 6 lemmas.</sub>

#### `lattice_recovery.tex`

**Theorem** (Robust modular list recovery) · `thm:main`

> Assume the quantum orthogonal-decomposition input stated in Section \[sec:input\]. There is a quantum algorithm which, on $`(G,H,R,p,h,\delta)`$, outputs a set $`\mathcal A`$ with the following properties:
>
> **1\.** Every execution is sound: $`\mathcal A\subseteq\mathcal L_h(G,H;R)`$.
>
> **2\.** With probability at least $`1-\delta`$, simultaneously $`\mathcal A=\mathcal L_h(G,H;R)`$.
>
> **3\.** The running time is bounded by
>
> ```math
> Q(n,h,d,p)\,2^{O(\log^2(n+1))}
>        \mathop{\mathrm{poly}}(\beta+\log(1/\delta)).
> ```
>
> **4\.** Independently of the quantum computation, $`|\mathcal L_h(G,H;R)|\le Q(n,h,d,p)`$.

**Corollary** (Logarithmic damage)

> Fix an odd prime $`p`$ and constants $`a,b`$. If $`h\le a\log(n+1)`$ and $`d\le b\log(n+1)`$, then the time in \[eq:runtime\] is
>
> ```math
> 2^{O(\log^2(n+1))}\mathop{\mathrm{poly}}(\beta+\log(1/\delta)).
> ```
>
> In particular, if $`\det H\not\equiv0\pmod3`$, one may take $`p=3`$, $`d=0`$, and recover the complete list from $`O(\log n)`$ arbitrarily corrupted columns in quantum quasi-polynomial time.

**Corollary** (Known erasures) · `cor:erasures`

> If the $`h`$ unavailable column positions are supplied, the same theorem holds with $`Q`$ replaced by $`p^{h(h+1)/2+hd}`$. The output contains exactly the isometries agreeing with all supplied columns, except for the stated one-sided probability of omission.

*Proof uses an imported input. Deduced from thm:main ("known erasures require a single support"); thm:main assumes imported Anthropic Theorem 31.1 (quantum integral lattice decomposition).*

**Proposition** (Graph recognition) · `prop:recognition`

> If $`R`$ has a genuine lift $`U`$, then $`\Gamma_U`$ is the sum of exactly those indecomposable summands of $`M_R`$ whose projection to the first $`\mathbb Z^n`$ is injective and primitive. In particular, $`R`$ has at most one genuine integral lift.

**Theorem** (Total exact-residue lift) · `thm:lift`

> For every $`G,H,c,R`$ as above there is an algorithm taking
>
> ```math
> 2^{O(\log^2(n+1))}
>  \mathop{\mathrm{poly}}(\mathop{\mathrm{bits}}(G,H,c,R)+\log(1/\epsilon))
> ```
>
> quantum time which returns either a genuine lift of $`R`$ or rejection. It never returns a false lift. If a lift exists, it returns that unique lift with probability at least $`1-\epsilon`$.

**Proposition** (Elementary completion algorithm) · `prop:enumeration`

> All solutions of \[eq:finiteconditions\] can be enumerated in
>
> ```math
> p^{h(h+1)/2+hd}\mathop{\mathrm{poly}}(n,\log p)
> ```
>
> time, and their number is at most $`p^{h(h+1)/2+hd}`$.

**Theorem** (Pointwise stabilizers, including singular forms)

> Let $`\mathbb F_q`$ have odd cardinality, and let $`(V,B)`$ be an $`n`$\-dimensional symmetric bilinear space. Put $`R=\mathop{\mathrm{rad}}(B)`$ and $`d=\dim R`$. Let $`W\subseteq V`$ have codimension $`h`$, and define
>
> ```math
> t=d-\dim(W\cap R),\qquad c=h-t,
>  \qquad U=(W+R)/R\subseteq V/R.
> ```
>
> The quotient $`V/R`$ is nondegenerate and $`U`$ has codimension $`c`$ in it. Let $`s`$ be the radical dimension of the restriction of its form to $`U`$, and put $`a=c-s`$. These parameters are nonnegative: $`t\le h`$, and $`\mathop{\mathrm{rad}}(U)\subseteq U^\perp`$ gives $`s\le c`$. There is a nondegenerate quadratic space $`H`$ of dimension $`a`$ for which the pointwise stabilizer of $`W`$ has order
>
> ```math
> |\mathop{\mathrm{Stab}}(W)|
>  =q^{dc+(d-t)t}|\mathop{\mathrm{GL}}_t(\mathbb F_q)|\,
>   q^{as+s(s-1)/2}|\mathop{\mathrm{O}}(H)|.
> ```
>
> In particular,
>
> ```math
> |\mathop{\mathrm{Stab}}(W)|
>  \leq 3q^{dh+c(c-1)/2}
>  \leq 3q^{dh+h(h-1)/2}.
> ```
>
> If a prescribed partial isometry on $`W`$ admits an invertible extension between two $`n`$\-dimensional bilinear spaces, the number of extensions is given by \[eq:exact-witt-count\] for the source space. If no extension exists, the number is zero.

**Corollary** (Sharper list-size bound) · `cor:sharplist`

> The list in Theorem \[thm:main\] satisfies
>
> ```math
> |\mathcal L_h(G,H;R)|
>  \le 3\binom nh p^{dh+h(h-1)/2}.
> ```
>
> For prescribed erasures the binomial factor is absent. This is a cardinality statement; the fully specified general algorithm retains the running-time bound \[eq:runtime\].

<sub>Also in `lattice_recovery.tex`, not listed: 4 lemmas.</sub>

### ai_theorem_consequences_2026-12-01

**A superlinear circuit lower bound for $`\mathsf{E}^{\mathsf{NP}}`$ from sub-exponential satisfiability** — [`enp_circuits/paper.tex`](packages/theoretical-computer-science/ai_theorem_consequences_2026-12-01/enp_circuits/paper.tex)

**Erdős's equal-gcd problem and the sunflower base** — [`equal_gcd/paper.tex`](packages/theoretical-computer-science/ai_theorem_consequences_2026-12-01/equal_gcd/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/ai_theorem_consequences_2026-12-01/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (\[ClaudeETH, Main Theorem and Corollary 11\]) `thm:sat`; Theorem (Local reductions \[JMV, Theorem 1\]) `thm:jmv`; Theorem (Nondeterministic time hierarchy \[SFM,Zak\]) `thm:hier`; Theorem (\[OAIsun, Theorem 1.1\]) `thm:S`.

#### `enp_circuits/paper.tex`

**Theorem** (Transfer) · `thm:transfer`

> There are a language $`\mathcal{W}\in\mathsf{E}^{\mathsf{NP}}`$ and an integer $`a_0\ge1`$ with the following property. Let $`\tau:\mathbb{N}\to\mathbb{R}`$ be nondecreasing with $`\tau(m)\ge m`$ and such that some deterministic Turing machine decides satisfiability of every $`3`$\-CNF with $`m`$ clauses within $`\tau(m)`$ steps. Let $`s:\mathbb{N}\to\mathbb{N}`$ be nondecreasing with $`s(n)\ge n`$, and suppose
>
> ```math
> \tau\bigl(a_0\,s(a_0n)\bigr)\le 2^{n/2}\qquad\text{for all sufficiently large }n .
> ```
>
> Then $`\mathcal{W}\notin\mathsf{SIZE}(s)`$.

**Theorem** (Superlinear bound) · `thm:main`

> Assume Theorem \[thm:sat\]. There is a constant $`\gamma\gt 0`$ such that $`\mathcal{W}\notin\mathsf{SIZE}(\gamma\,n\sqrt{\log n})`$. In particular $`\mathsf{E}^{\mathsf{NP}}\not\subseteq\mathsf{SIZE}(\gamma\,n\sqrt{\log n})`$.

**Corollary** (A dichotomy) · `cor:dich`

> At least one of the following holds.
>
> **(a)** Variable-count Weak ETH in the sense of \[OAImul\]: for no $`\delta\in(0,1)`$ is $`3`$\-SAT on $`v`$ variables decidable deterministically in time $`2^{O(v^{1-\delta})}`$ times a polynomial in the input length. Then, assuming the multiplication lower bound of \[OAImul\], every deterministic multitape Turing machine that multiplies integers takes at least $`c\,n\sqrt{\log n}`$ steps on some pair of $`n`$\-bit operands, for all large $`n`$.
>
> **(b)** There is $`\delta\gt 0`$ with $`\mathcal{W}\notin\mathsf{SIZE}(n^{1+\delta})`$; in particular $`\mathsf{E}^{\mathsf{NP}}\not\subseteq\mathsf{SIZE}(n^{1+\delta})`$.

Stated in the paper but not proved there:

**Theorem** (\[ClaudeETH, Main Theorem and Corollary 11\]) · `thm:sat`

> There are an absolute constant $`C_0\ge1`$ and a deterministic Turing machine that, given a $`3`$\-CNF with $`m\ge2`$ clauses in which $`n\ge4`$ variables occur, outputs its number of satisfying assignments within $`2^{3C_0m/\sqrt{\log_2 m}}`$ steps.

*Imported input: the packet assumes it and does not prove it.*

**Theorem** (Local reductions \[JMV, Theorem 1\]) · `thm:jmv`

> Let $`M`$ be an algorithm running in time $`T=T(n)\ge n`$ on inputs $`(x,y)`$ with $`|x|=n`$. Given $`x\in\lbrace 0,1\rbrace ^n`$ one can output, in time polynomial in $`n`$ and $`\log T`$, a circuit $`D_x:\lbrace 0,1\rbrace ^{\ell}\to\lbrace 0,1\rbrace ^{3v+3}`$ mapping an index $`j`$ to the $`j`$\-th clause (three $`v`$\-bit variable names and three signs) of a $`3`$\-CNF $`\varphi_x`$, with $`v=\Theta(\ell)`$, such that $`\varphi_x`$ is satisfiable if and only if $`M(x,y)=1`$ for some $`y\in\lbrace 0,1\rbrace ^{T}`$. For every $`r\le n`$ one can take $`\ell=\max(\log_2T,\,n/r)+O(\log n)+O(\log\log T)`$ with every output bit of $`D_x`$ computed by a decision tree of depth $`O(\log r)`$.

*Imported input: the packet assumes it and does not prove it.*

**Theorem** (Nondeterministic time hierarchy \[SFM,Zak\]) · `thm:hier`

> If $`t_1,t_2`$ are time-constructible and $`t_1(n+1)=o(t_2(n))`$, then $`\mathsf{NTIME}(t_1)\subsetneq\mathsf{NTIME}(t_2)`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `enp_circuits/paper.tex`, not listed: 2 lemmas, 3 remarks.</sub>

#### `equal_gcd/paper.tex`

**Theorem** (The exponent) · `thm:main`

> For every $`r\ge3`$,
>
> ```math
> \lim_{N\to\infty}\frac{\log f_r(N)\,\log\log N}{\log N}=\log b_r ,
> ```
>
> where the right-hand side is $`+\infty`$ if $`b_r=\infty`$. Moreover, for all $`N\ge\exp(\exp(19))`$,
>
> ```math
> \log f_r(N)\le\frac{\log N}{\log\log N}
>    \Bigl(\log b_r\Bigl(1+\frac{6\log\log\log N}{\log\log N}\Bigr)+\frac{2}{\log\log N}\Bigr).
> ```

**Corollary** (Equivalence) · `cor:equiv`

> For each $`r\ge3`$ the following are equivalent:
>
> **(i)** the fixed-petal sunflower conjecture for $`r`$: $`M_r(k)\le C^k`$ for some $`C`$ and all $`k`$;
>
> **(ii)** Erdős's conjecture for $`r`$: $`f_r(N)\le N^{C'/\log\log N}`$ for some $`C'`$ and all $`N\ge 3`$.

**Corollary** (Erdős's conjecture) · `cor:erdos`

> Assume Theorem \[thm:S\]. For every $`r\ge3`$ and every $`\varepsilon\gt 0`$ there is $`N_0(r,\varepsilon)`$ such that for $`N\ge N_0`$
>
> ```math
> N^{(\log(r-1)-\varepsilon)/\log\log N}\ \le\ N^{(\log b_r-\varepsilon)/\log\log N}\ \le\ f_r(N)\ \le\
>   N^{(\log b_r+\varepsilon)/\log\log N},
> ```
>
> and $`\log b_r\le\log B_r=O\bigl((\log r)^4(\log\log 2r)^{5/2}\bigr)`$. Thus $`f_r(N)=N^{\Theta_r(1/\log\log N)}`$, as Erdős conjectured.

**Theorem** (Bounded $`\Omega`$) · `thm:omega`

> For all $`r\ge3`$ and $`k\ge0`$ we have $`G_r(k)=M_r(k)`$. The same value is obtained if $`\Omega(a)\le k`$ is replaced by $`\Omega(a)=k`$, or by “$`a`$ is squarefree with exactly $`k`$ prime factors”. Hence, assuming Theorem \[thm:S\], $`G_r(k)\le B_r^k`$.

**Theorem** (A bound for every $`N`$) · `thm:allN`

> Let $`r\ge3`$, $`N\ge2`$ and let $`y`$ be real with $`2\le y\le N`$. Then
>
> ```math
> f_r(N)\le\bigl(1+\lfloor\log_2 N\rfloor\bigr)^{\pi(y)}\,M_r\Bigl(\Bigl\lfloor\frac{\log N}{\log y}\Bigr\rfloor\Bigr),
> ```
>
> where $`\pi(y)`$ is the number of primes up to $`y`$.

**Corollary** · `cor:growing`

> Assume Theorem \[thm:S\]. For all $`r\ge3`$ and all $`N\ge55`$,
>
> ```math
> f_r(N)\le N^{(2\log B_r+\varepsilon_N)/\log\log N},\qquad
>   \varepsilon_N=\frac{\log\log N\cdot\log(1+\log_2 N)}{\sqrt{\log N}}\to0 .
> ```
>
> In particular $`f_r(N)=N^{o(1)}`$ uniformly for $`3\le r\le\exp\bigl((\log\log N)^{1/5}\bigr)`$.

**Theorem** (Polynomials) · `thm:poly`

> For every $`r\ge3`$ and every prime power $`q`$,
>
> ```math
> \lim_{n\to\infty}\frac{\log f_{r,q}(n)\,\log n}{n\log q}=\log b_r .
> ```

**Proposition** · `prop:lower`

> Let $`r\ge3`$ and $`k_0\ge1`$. Then
>
> ```math
> \liminf_{N\to\infty}\frac{\log f_r(N)\,\log\log N}{\log N}\ \ge\ \frac{\log M_r(k_0)}{k_0}.
> ```

Stated in the paper but not proved there:

**Theorem** (\[OAIsun, Theorem 1.1\]) · `thm:S`

> For each $`r\ge 3`$ there is a constant $`B_r`$ such that every $`r`$\-sunflower-free family of distinct sets of size at most $`k`$ has at most $`B_r^k`$ members, for every $`k\ge1`$. One may take $`B_r=2^{CH^4L^{5/2}}`$ with $`H=\log_2(2r)`$, $`L=\log_2(2H)`$ and an absolute constant $`C`$. In particular $`b_r\le B_r\lt \infty`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `equal_gcd/paper.tex`, not listed: 1 definition, 3 lemmas, 4 remarks.</sub>

### asymptotic_sum_formula

**The exact asymptotic sum formula for matrix multiplication — A curved-simplex duality for rectangular exponents, with applications to semisimple algebras, group-theoretic constructions and uniquely solvable puzzles** — [`paper/paper.tex`](packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/asymptotic_sum_formula/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Strassen \[Str88\]; see also \[Zui18,WZ\]) `thm:strassen`; Theorem (Imported input R: rectangular asymptotic rank \[OAIlean\]) `thm:inputR`.

**Theorem** (Curved-simplex duality; unconditional) · `thm:A`

> For every $`(x,y,z)\in\mathbb{R}_{\ge 0}^3`$,
>
> ```math
> \begin{aligned}
> \Omega(x,y,z)&=\max_{a\in\mathcal{A}}\ \bigl[(x+y)a_1+(y+z)a_2+(z+x)a_3\bigr]\\
>    &=\min\bigl\lbrace \lambda\ge0:\ (x+y,\ y+z,\ z+x)\le\lambda\,(1-s_1^2,\ 1-s_2^2,\ 1-s_3^2)\ \text{for some }s\in\mathcal{S}\bigr\rbrace ,
> \end{aligned}
> ```
>
> where $`\mathcal{S}=\lbrace s\in\mathbb{R}_{\ge 0}^3:s_1+s_2+s_3=1\rbrace`$ and vectors are compared coordinatewise. Moreover $`\Omega(x,y,z)=(xy+yz+zx)^2/(4xyz)`$ if $`x,y,z\gt 0`$ and $`1/x,1/y,1/z`$ satisfy the triangle inequalities, and $`\Omega(x,y,z)`$ is the sum of the two largest of $`x,y,z`$ otherwise.

**Theorem** (Exact asymptotic sum formula) · `thm:C`

> Assume Theorem \[thm:inputR\]. For every field $`F`$ and all positive integers $`A_i,B_i,C_i`$ $`(1\le i\le m)`$,
>
> ```math
> \widetilde{\mathrm{R}}_F\Bigl(\bigoplus_{i=1}^m\langle A_i,B_i,C_i\rangle\Bigr)=\max_{a\in\mathcal{A}}\ \sum_{i=1}^m(A_iB_i)^{a_1}(B_iC_i)^{a_2}(C_iA_i)^{a_3}.
> ```

**Theorem** (Spectral hull) · `thm:B`

> Assume Theorem \[thm:inputR\] and let $`\Delta(F)`$ be the asymptotic spectrum of $`3`$\-tensors over $`F`$.
>
> **(i)** For every $`\phi\in\Delta(F)`$ there are $`a\in\mathcal{A}`$ and $`r\in\mathbb{R}_{\ge 0}^3`$ such that, for all $`A,B,C`$,
>
> ```math
> \phi\langle A,B,C\rangle=A^{a_1+a_3-r_1}B^{a_1+a_2-r_2}C^{a_2+a_3-r_3}.
> ```
>
> **(ii)** For every $`a\in\mathbb{R}_{\ge 0}^3`$ with $`a_1a_2a_3\gt 0`$ and $`D(a)=1`$ there is $`\phi_a\in\Delta(F)`$ with $`\phi_a\langle A,B,C\rangle=(AB)^{a_1}(BC)^{a_2}(CA)^{a_3}`$ for all $`A,B,C`$.

**Corollary** (Additivity) · `cor:D`

> Assume Theorem \[thm:inputR\]. For $`1\le i\le m`$ let $`T_i=\langle A_i,B_i,C_i\rangle`$ be *nondegenerate*, meaning that $`u_i=(\ln A_i,\ln B_i,\ln C_i)`$ has positive coordinates whose reciprocals satisfy the strict triangle inequalities. Then
>
> ```math
> \widetilde{\mathrm{R}}\Bigl(\bigoplus_iT_i\Bigr)=\sum_i\widetilde{\mathrm{R}}(T_i)
> ```
>
> if and only if the vectors $`u_1,\dots,u_m`$ are pairwise proportional.

*Proof uses an imported input. Proved in the additivity subsection from the imported rectangular asymptotic rank input (Theorem imported input R), via the sum formula.*

**Corollary** (Algebras) · `cor:E`

> Assume Theorem \[thm:inputR\]. Let $`\mathsf A`$ be a finite-dimensional unital associative $`F`$\-algebra and let $`d_1,\dots,d_s`$ be the degrees of the simple blocks of $`(\mathsf A\otimes_F\overline{F})/\mathop{\mathrm{rad}}`$. Then $`\widetilde{\mathrm{R}}_F(\mathsf A)\ge\max\bigl(\dim_F\mathsf A,\ \sum_i d_i^{9/4}\bigr)`$, with equality $`\widetilde{\mathrm{R}}_F(\mathsf A)=\sum_id_i^{9/4}`$ when $`\mathsf A`$ is separable. In particular $`\widetilde{\mathrm{R}}_F(F[G])=\sum_{\chi\in\mathop{\mathrm{Irr}}(G)}\chi(1)^{9/4}`$ for every finite group $`G`$ whose order is invertible in $`F`$.

*Proof uses an imported input. Proved in the Applications algebras theorem and group algebra corollary; uses the imported rectangular input R.*

**Corollary** (Group-theoretic constructions) · `cor:F`

> Assume Theorem \[thm:inputR\]. If subsets $`(S_i,T_i,U_i)_{i\in I}`$ of a finite group $`G`$ satisfy the simultaneous triple product property, then for every $`a\in\mathcal{A}`$
>
> ```math
> \sum_{i\in I}\bigl(|S_i||T_i|\bigr)^{a_1}\bigl(|T_i||U_i|\bigr)^{a_2}\bigl(|U_i||S_i|\bigr)^{a_3}\ \le\ \sum_{\chi\in\mathop{\mathrm{Irr}}(G)}\chi(1)^{9/4}.
> ```

*Proof uses an imported input. Proved in the group-theoretic method subsection from the sum formula, which rests on the imported input R.*

**Corollary** (Uniquely solvable puzzles) · `cor:G`

> Assume $`\omega=9/4`$ over $`\mathbb{C}`$. Then the strong USP capacity of \[CKSU05\] is at most $`4/3^{3/4}=1.75476\ldots`$, whereas \[CKSU05, Conjecture 3.4\] predicted $`3/2^{2/3}=1.88988\ldots`$.

*Proof uses an imported input. Proof via Coppersmith-Winograd-style bound and omega=9/4 value, which comes from the imported input R.*

**Proposition** (Duality) · `prop:duality`

> Let $`u=(x,y,z)\in\mathbb{R}_{\ge 0}^3`$, $`c=c(u)`$ and $`\lambda=\Omega(u)`$.
>
> **(a)** (Certificate.) There is $`w\in\mathcal{S}`$ with $`c\le\lambda\,(1-w_1^2,1-w_2^2,1-w_3^2)`$. If $`xyz\gt 0`$ and $`1/x,1/y,1/z`$ satisfy the triangle inequalities, one may take
>
> ```math
> w=\frac1\sigma\bigl(\sigma-2xy,\ \sigma-2yz,\ \sigma-2zx\bigr),\qquad\sigma=xy+yz+zx,
> ```
>
> and then $`c=\lambda\,(1-w_1^2,1-w_2^2,1-w_3^2)`$ with equality.
>
> **(b)** (Weak duality.) If $`\lambda'\ge0`$ and $`s\in\mathcal{S}`$ satisfy $`c\le\lambda'(1-s_1^2,1-s_2^2,1-s_3^2)`$, then $`\langle c,a\rangle\le\lambda' D(a)`$ for all $`a\in\mathbb{R}_{\ge 0}^3`$. In particular $`\langle c,a\rangle\le\Omega(u)\,D(a)`$ for all $`a\in\mathbb{R}_{\ge 0}^3`$.
>
> **(c)** (Strong duality.) $`\max_{a\in\mathcal{A}}\langle c,a\rangle=\Omega(u)`$, and $`\Omega(u)`$ is the least $`\lambda'\ge0`$ for which a certificate as in (b) exists.
>
> **(d)** (Maximisers.) If $`xyz\gt 0`$ and the reciprocals satisfy the *strict* triangle inequalities, the maximum in (c) is attained at exactly one point, namely
>
> ```math
> a(u)=\Bigl(\frac{\kappa}{w_1},\frac{\kappa}{w_2},\frac{\kappa}{w_3}\Bigr),\qquad \kappa=\Bigl(\frac1{w_1}+\frac1{w_2}+\frac1{w_3}-1\Bigr)^{-1},
> ```
>
> with $`w`$ as in \[eq:w\]; it satisfies $`D(a(u))=1`$ and has positive coordinates. In all other cases with $`u\ne0`$ the maximum is attained at a unit vector $`e_i`$ with $`c_i=\max_jc_j`$.
>
> **(e)** (Positive maximisers determine the shape.) Let $`u\ne0`$ and let $`a\in\mathcal{A}`$ with $`a_1a_2a_3\gt 0`$ satisfy $`\langle c,a\rangle=\Omega(u)`$. Then $`D(a)=1`$ and $`c=\Omega(u)\,(1-w_1^2,1-w_2^2,1-w_3^2)`$ with $`w_i=\eta(a)/a_i`$. In particular $`a`$ determines $`u/\Omega(u)`$.

**Corollary** · `cor:surjective`

> Let $`a\in\mathbb{R}_{\ge 0}^3`$ with $`a_1a_2a_3\gt 0`$ and $`D(a)=1`$. Put $`w_i=\eta(a)/a_i`$ and
>
> ```math
> x=\tfrac12\bigl(1+w_2^2-w_1^2-w_3^2\bigr),\quad y=\tfrac12\bigl(1+w_3^2-w_1^2-w_2^2\bigr),\quad z=\tfrac12\bigl(1+w_1^2-w_2^2-w_3^2\bigr).
> ```
>
> Then $`u=(x,y,z)`$ has positive coordinates, $`\Omega(u)=1`$, and $`a`$ is the unique maximiser of $`\langle c(u),\cdot\rangle`$ on $`\mathcal{A}`$. Two vectors with positive coordinates and strict triangle inequalities for the reciprocals have the same maximiser \[eq:amax\] if and only if they are proportional.

**Corollary** (Closed forms) · `cor:closed`

> For $`\kappa\ge0`$: $`\Omega(1,1,\kappa)=2`$ if $`\kappa\le\frac12`$ and $`\Omega(1,1,\kappa)=1+\kappa+\frac1{4\kappa}=\frac{(1+2\kappa)^2}{4\kappa}`$ if $`\kappa\ge\frac12`$. For $`0\le\kappa\le2`$, $`\Omega(\kappa,1,\kappa)=(1+\kappa/2)^2`$. In particular $`\Omega(1,1,1)=\frac94`$, $`\Omega(1,1,2)=\frac{25}8`$, $`\Omega(1,2,2)=4`$, and the equation $`\Omega(1,\mu,1)=1+2\mu`$ has the unique positive solution $`\mu=\frac12`$. Finally $`\max_{a\in\mathcal{A}}(a_1+a_2+a_3)=\frac98`$, attained only at $`(\frac38,\frac38,\frac38)`$.

**Corollary** · `cor:additive`

> Assume Theorem \[thm:inputR\], and let $`T_i=\langle A_i,B_i,C_i\rangle`$, $`u_i=(\ln A_i,\ln B_i,\ln C_i)`$, $`1\le i\le m`$.
>
> **(a)** $`\widetilde{\mathrm{R}}(\bigoplus_iT_i)\le\sum_i\widetilde{\mathrm{R}}(T_i)`$, with equality if and only if some $`a\in\mathcal{A}`$ maximises $`\langle c(u_i),\cdot\rangle`$ on $`\mathcal{A}`$ for all $`i`$ simultaneously.
>
> **(b)** If every $`u_i`$ has positive coordinates whose reciprocals satisfy the strict triangle inequalities, equality holds in (a) if and only if $`u_1,\dots,u_m`$ are pairwise proportional.
>
> **(c)** $`\sum_i(A_iB_iC_i)^{3/4}\le\widetilde{\mathrm{R}}(\bigoplus_iT_i)`$. If equality holds, then
>
> ```math
> \sum_iv_i\ln A_i=\sum_iv_i\ln B_i=\sum_iv_i\ln C_i,\qquad v_i=(A_iB_iC_i)^{3/4}.
> ```

**Theorem** (Asymptotic Alder–Strassen bound) · `thm:algebras`

> Assume Theorem \[thm:inputR\]. Let $`\mathsf A`$ be a finite-dimensional unital associative $`F`$\-algebra, let $`\overline{\mathsf A}=\mathsf A\otimes_F\overline{F}`$, and let $`\overline{\mathsf A}/\mathop{\mathrm{rad}}\overline{\mathsf A}\cong\prod_{i=1}^sM_{d_i}(\overline{F})`$. Then
>
> ```math
> \widetilde{\mathrm{R}}_F(\mathsf A)\ \ge\ \max\Bigl(\dim_F\mathsf A,\ \sum_{i=1}^sd_i^{9/4}\Bigr),
> ```
>
> and $`\widetilde{\mathrm{R}}_F(\mathsf A)=\sum_{i=1}^sd_i^{9/4}`$ if $`\mathop{\mathrm{rad}}\overline{\mathsf A}=0`$.

**Corollary** · `cor:groupalgebra`

> Assume Theorem \[thm:inputR\]. Let $`G`$ be a finite group.
>
> **(a)** If $`|G|`$ is invertible in $`F`$, then $`\widetilde{\mathrm{R}}_F(F[G])=\sum_{\chi\in\mathop{\mathrm{Irr}}(G)}\chi(1)^{9/4}`$, the sum being over the irreducible characters of $`G`$ over $`\overline{F}`$. In particular $`|G|\le\widetilde{\mathrm{R}}_F(F[G])\le|G|\,b(G)^{1/4}\le|G|^{9/8}`$, where $`b(G)`$ is the largest character degree.
>
> **(b)** In general $`\widetilde{\mathrm{R}}_F(F[G])\ge\max\bigl(|G|,\sum_\varphi\varphi(1)^{9/4}\bigr)`$, the sum being over the irreducible representations of $`G`$ over $`\overline{F}`$.
>
> **(c)** For every separable $`F`$\-algebra $`\mathsf A`$ and $`n\ge1`$, $`\widetilde{\mathrm{R}}_F(M_n(\mathsf A))=n^{9/4}\widetilde{\mathrm{R}}_F(\mathsf A)`$. For instance $`\widetilde{\mathrm{R}}_\mathbb{R}(\mathbb{C})=2`$, $`\widetilde{\mathrm{R}}_\mathbb{R}(\mathbb H)=2^{9/4}`$ and $`\widetilde{\mathrm{R}}_\mathbb{R}(M_n(\mathbb H))=(2n)^{9/4}`$.

**Theorem** (Sharp simultaneous triple product inequality) · `thm:stpp`

> Assume Theorem \[thm:inputR\]. Let $`(S_i,T_i,U_i)_{i\in I}`$ satisfy the STPP in a finite group $`G`$. Then
>
> ```math
> \max_{a\in\mathcal{A}}\ \sum_{i\in I}\bigl(|S_i||T_i|\bigr)^{a_1}\bigl(|T_i||U_i|\bigr)^{a_2}\bigl(|U_i||S_i|\bigr)^{a_3}\ \le\ \sum_{\chi\in\mathop{\mathrm{Irr}}(G)}\chi(1)^{9/4},
> ```
>
> where $`\mathop{\mathrm{Irr}}(G)`$ is the set of complex irreducible characters. In particular, if $`G`$ realises $`\langle A,B,C\rangle`$ through the triple product property, then $`\exp\Omega(\ln A,\ln B,\ln C)\le\sum_\chi\chi(1)^{9/4}`$.

**Corollary** · `cor:usp`

> If $`\omega=\frac94`$ over $`\mathbb{C}`$ $`(`$in particular under Theorem \[thm:inputR\]$`)`$, then the strong USP capacity $`C`$ satisfies
>
> ```math
> C\ \le\ \min_{m\ge3}\ \frac{m}{(m-1)^{3/4}}\ =\ \frac4{3^{3/4}}\ =\ 1.75476\ldots
> ```

**Proposition** · `prop:bridge`

> For every field $`F`$ and all positive integers $`A,B,C`$, $`\ \omega_F(\ln A,\ln B,\ln C)=\ln\widetilde{\mathrm{R}}_F\langle A,B,C\rangle`$. Consequently the statement $`\omega_F=\Omega`$ on $`\lbrace (\ln A,\ln B,\ln C)\rbrace`$ is equivalent to Theorem \[thm:inputR\].

Stated in the paper but not proved there:

**Theorem** (Strassen \[Str88\]; see also \[Zui18,WZ\]) · `thm:strassen`

> $`\Delta(F)`$ is compact, and for every $`3`$\-tensor $`T`$ over $`F`$, $`\widetilde{\mathrm{R}}_F(T)=\max_{\phi\in\Delta(F)}\phi(T)`$.

*Imported input: the packet assumes it and does not prove it.*

**Theorem** (Imported input R: rectangular asymptotic rank \[OAIlean\]) · `thm:inputR`

> For every field $`F`$ and all positive integers $`A,B,C`$,
>
> ```math
> \ln\widetilde{\mathrm{R}}_F\langle A,B,C\rangle=\Omega(\ln A,\ln B,\ln C),
> ```
>
> with $`\Omega`$ given by \[eq:Omega\].

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper/paper.tex`, not listed: 1 example, 5 lemmas, 6 remarks.</sub>

### checkerboard-permanent

**The permanent in a single checkerboard color** — [`checkerboard.tex`](packages/theoretical-computer-science/checkerboard-permanent/checkerboard.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/checkerboard-permanent/README.txt).

**Theorem** · `thm:main`

> Under the quantitative permanent theorem in \[openai\], for some absolute $`c\gt 0`$ and every sufficiently large $`L`$, each of the following is at least $`\exp(c\Phi(N))`$.
>
> **1\.** The circuit size of $`F_L`$, of $`Z_L`$, and of $`Z_L/Z_L(\mathbf1)`$. The bound also holds for coefficientwise border circuits for these polynomials.
>
> **2\.** The order of any affine pencil $`A_0+\sum_{v\in B}b_vA_v`$ whose positive semidefinite locus is $`S_L`$.
>
> Using the independent quantitative premise in \[anthropic\] gives $`\exp(c(\log N)^{4/3})`$ in both conclusions.

*Proof uses an imported input. Reduction proved (planar matching network, circuits, stability); lower bound assumes imported OpenAI permanent circuit lower bound.*

**Theorem** · `thm:reduction`

> There is a constant $`K`$ such that for every $`n\ge2`$ and every $`L\ge Kn`$, there are affine forms $`b_v(X,z)`$, an integer $`0\le d\le |B|`$, and $`c_n\in\mathbb C^\times`$ such that
>
> ```math
> [z^d]F_L\bigl((b_v(X,z))_{v\in B}\bigr)=c_n\mathop{\mathrm{per}}_n(X).
>         \qquad(3)
> ```
>
> Each form is a constant, a scalar multiple of one $`X_{ij}`$ plus a constant, or $`z`$. The variable $`z`$ occurs at exactly $`d`$ sites. Conversely, a representation (3) by arbitrary jointly affine forms needs $`|B|\ge n^2`$.

**Theorem** · `thm:lift`

> Under the border permanent bound of \[openai\], exact membership in $`S_L`$ has worst-case real algebraic computation-tree depth at least $`\exp(c\Phi(N))`$ for all sufficiently large $`N`$. For every representation
>
> ```math
> S_L=\lbrace b:\exists y\in\mathbb R^k,\ A_0+\textstyle\sum b_vA_v+\sum y_jD_j\succeq0\rbrace
> ```
>
> of matrix order $`r`$, one has $`(k+1)\log(r+2)\ge c'\Phi(N)`$. In particular, for each fixed $`C\gt 0`$, lifts of order $`r\le N^C`$ need $`k=\Omega_C(\log N/(\log\log N)^2)`$. The border premise in \[anthropic\] likewise gives $`\Omega((\log N)^{4/3})`$ on the right of the tradeoff.

<sub>Also in `checkerboard.tex`, not listed: 1 lemma.</sub>

### coarsening_barrier

**A sharp coarsening barrier in the asymptotic spectrum of tensors — Discrete transport, a lattice–continuum phase transition, and growing-order blindness of exact local restrictions** — [`paper.tex`](packages/theoretical-computer-science/coarsening_barrier/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/coarsening_barrier/README.md).

**Theorem** (Sharp coarsening phase diagram) · `thm:phase`

> Assume Euclidean prices. For every field, every $`d\ge1`$, every even $`k\ge2`$, and every integer $`r\ge2`$, let $`\mathfrak G_{d,k}(r)`$ be the supremum of $`G_q(\mathcal M)`$ over $`q\ge2`$ and finite nonempty matching families for which $`S_{q,\pi}\succeq T_{q,\pi}`$ for every coloring into at most $`r`$ nonempty classes. Then
>
> ```math
> \frac{1}{10}\frac{\sqrt d}{D_{d,k,r}}
>  \ \le\ \mathfrak G_{d,k}(r)\ \le\ 64\frac{\sqrt d}{D_{d,k,r}}.
> ```
>
> The lower bound is achieved as an inequality by an explicit family and a single finite alphabet, $`q=(4r)^{512d}`$. It has $`L\le(4r)^N`$ and $`B\le\min\lbrace \sqrt d,B_0\rbrace`$. A branch with exactly the target signature exists for every such coloring. In addition, all compatible-cut spectral tests pass simultaneously as described in Proposition \[prop:compatible\]. The upper bound holds even if one assumes only that every grouped Euclidean spectral comparison used in the proof passes at unit rate (in particular if every grouped amortized copy cost is at most one).

**Theorem** (Growing-order blindness with matching operational bounds) · `thm:operational`

> Let $`r\ge2`$, $`d\ge\left\lceil 32A_r\right\rceil`$, and choose the even grid size
>
> ```math
> k=2\left\lceil \tfrac12\sqrt{d/A_r}\right\rceil,\qquad q=(4r)^{512d}.
> ```
>
> There is an explicit family $`\mathcal M`$ with $`L\le(4r)^N`$ such that, over every field:
>
> **(i)** $`S_{q,\pi}\succeq T_{q,\pi}`$ exactly for every partition into at most $`r`$ superparties. Every compatible-cut spectral test also passes.
>
> **(ii)** $`S_q^{\otimes 2k}\succeq T_q`$ exactly, with no auxiliary catalyst.
>
> **(iii)** Assuming Euclidean prices, the ungrouped conversion cost satisfies
>
> ```math
> \frac16\sqrt{d/A_r}\ \le\ c(S_q,T_q)\ \le\ 2k\ \le\ 4\sqrt{d/A_r}.
> ```
>
> The lower bound survives returned catalysts and subexponential common-diagonal overhead.
>
> **(iv)** Some partition into $`2^{\left\lceil 32A_r\right\rceil}`$ nonempty classes has a Euclidean-certified grouped copy cost of at least $`256/255`$, so not even unit-rate amortized conversion is possible after that grouping. In particular the smallest number of groups detecting exact failure is strictly greater than $`r`$ and at most $`2^{\left\lceil 32A_r\right\rceil}\le 2[r(r+1)]^{32\ln 2}`$.

*Proof uses an imported input. Proved in routing and obstruction sections; parts (iii) and (iv) rest on the imported Euclidean-price theorem (Theorem 1.1 of the Euclidean geometry manuscript), taken as correct.*

**Corollary** (A positive power of all parties can be merged) · `cor:poly`

> For every fixed integer $`K\ge2`$, there are an even integer $`k`$ and an explicit sequence of $`N=k^d`$\-party pairs of tensors over every field such that $`c(S,T)\ge K`$, yet every grouping into at most $`N^{\eta-o(1)}`$ superparties admits a one-copy exact restriction, where $`\eta=1/(k^2\ln k)\gt 0`$ and one can take $`k=12K`$. The lower bound assumes Euclidean prices. Alternatively, for any fixed $`0\lt \alpha\lt 1`$, one may have $`r=2^{\lfloor d^\alpha\rfloor}`$ and $`c(S,T)=\Theta(d^{(1-\alpha)/2})`$.

**Theorem** (Necessary branch entropy) · `thm:branches`

> Let $`t=2\left\lfloor r/2\right\rfloor`$ and $`B\le\sqrt d/4`$. If, for every coloring into at most $`r`$ classes, some branch has the target quotient signature, then, unconditionally,
>
> ```math
> L\ge t^{h/8}=t^{N/16}.
> ```
>
> Assuming Euclidean prices, if $`d\ge\left\lceil 32A_r\right\rceil`$ and $`q=(4r)^{512d}`$, then even the weaker condition of unit-rate grouped spectral comparison for every coloring implies
>
> ```math
> L\ge t^{h/16}=t^{N/32}.
> ```
>
> Consequently, in the large-gap regime $`d\ge80A_r`$ of Theorem \[thm:operational\], the order $`\log L=\Theta(N\log r)`$ of our switched-matching construction is necessary, not an artifact of enumerating colorings. This necessity is specific to the matching-switch model.

**Proposition** (Every colored matching quotient has a cheap lift) · `prop:lift`

> For any coloring of $`X`$ into at most $`r`$ classes and any perfect matching $`M_*`$, there is a perfect matching $`M`$ with identical quotient signature and
>
> ```math
> \ell(M)\le\min\lbrace \sqrt d,B_0\rbrace .
> ```
>
> The matching can be constructed by at most $`r(r+1)/2`$ bipartite assignments with rational squared costs.

**Proposition** (All compatible cuts pass) · `prop:compatible`

> For the augmented family, every compatible family of bipartitions of $`X`$ has a single matching branch that saturates each cut, i.e. crosses it $`\min(|A|,N-|A|)`$ times for each side $`A`$. Consequently $`F(S_q)\ge F(T_q)`$ for every spectral point whose wire metric is a nonnegative linear combination of the cut metrics of some compatible family.

<sub>Also in `paper.tex`, not listed: 7 lemmas, 1 remark.</sub>

### coarsening_spectrum_research

**Coarsening-invisible obstructions to asymptotic tensor conversion — A determinantal construction, a nonpolyhedral order cone, and finite-test impossibility over every field** — [`paper.tex`](packages/theoretical-computer-science/coarsening_spectrum_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/coarsening_spectrum_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported Euclidean prices, $`\mathsf{EP}`$) `thm:EP`.

**Theorem** (Finite-test impossibility) · `thm:main`

> Assume $`\mathsf{EP}`$ (Theorem \[thm:EP\]). Fix a field $`\mathbb F`$, $`r\ge3`$, and any finite list $`f_1,\ldots,f_m\in\mathcal X_r(\mathbb F)`$. There are nonzero, concise, $`r`$\-party tensors $`S,T`$ with the following properties.
>
> **(i)** For every partition of $`[r]`$ into fewer than $`r`$ blocks, the grouped tensors are locally linearly isomorphic (in their grouped ambient spaces).
>
> **(ii)** $`f_i(S)\le f_i(T)`$ for every $`i`$, but a Euclidean spectral point $`f_*`$ satisfies $`f_*(S)\gt f_*(T)`$.
>
> **(iii)** $`S\not\lesssim T`$. In fact the conversion of $`n`$ copies of $`T`$ to $`n`$ copies of $`S`$, with a nonzero returned catalyst and diagonal overhead of size $`b_n`$, requires $`b_n\ge(f_*(S)/f_*(T))^n`$, even allowing algebraic degeneration.
>
> **(iv)** $`S,T`$ are direct sums of members of a finite alphabet depending only on $`r`$, each a product of at most $`2r+2`$ binary wires, with local dimension at most $`64`$ at every party. Multiplicities, not the alphabet, depend on the tests.

**Theorem** (Large coarsening-equivalent antichains) · `thm:antichain-intro`

> For each $`r\ge3`$ and $`M\ge2`$ there are $`M`$ concise tensors of one format, over every field, whose grouped tensors are all locally isomorphic for each proper partition, and whose full tensors are pairwise asymptotically incomparable, even with the assistance in Theorem \[thm:main\]\(iii). For $`r=3`$ an explicit pair has format $`27\times36\times27`$ using only binary wires. A larger-alphabet wire family has global rates in both directions bounded above by $`6/7+o(1)`$, while its properly grouped two-party rates equal one.

*Proof uses an imported input. Sections on incomparability and on arbitrary finite rankings; the incomparability uses spectral points from the imported Euclidean-prices theorem EP.*

**Theorem** (Continuum of exposed rays) · `thm:cone`

> The dual cone $`\mathcal K`$ of \[eq:cone\] has an exposed ray $`\mathbb R_{\ge0}(1,s,s^2)`$ for every $`1\lt s\le t_0`$. In particular neither $`\mathcal K`$ nor $`\mathcal K^*`$ is polyhedral. No finite system of linear inequalities in the three polynomial coefficients can describe \[eq:cone\].

**Theorem** (Finite ranking universality) · `thm:ranking`

> Fix $`r\ge3`$, $`k,M\ge1`$. Select $`k`$ distinct $`s_1,\ldots,s_k\in(1,t_0]`$ and choose Euclidean spectral points $`f_i`$ with $`t(f_i)=s_i`$ and $`D(f_i)\ne0`$. For any prescribed strict total ordering of $`M`$ labels at each of the $`k`$ points, there are $`M`$ concise tensors $`T_1,\ldots,T_M`$, of the same format and all properly coarsening-isomorphic, whose evaluations have exactly those orderings. They can be constructed using binary wires and positive direct sums alone, with degree at most $`k-1`$ in the polynomial factor.

Stated in the paper but not proved there:

**Theorem** (Imported Euclidean prices, $`\mathsf{EP}`$) · `thm:EP`

> For each field and each placement of $`r`$ distinct sites $`x_i`$ in real Euclidean space, there is a spectral point $`f_x`$ such that, with $`W(x)`$ the segment-normalized mean width of their convex hull,
>
> ```math
> f_x(E_{ij}(q))=q^{\|x_i-x_j\|/W(x)},\qquad
>  W(x)=\sqrt{2\pi}\,\mathbb E\max_i\langle g,x_i\rangle,
> ```
>
> where $`g`$ is a standard Gaussian in the ambient space. For three sites $`W`$ is half the triangle perimeter. These evaluations hold simultaneously for all wires and extend multiplicatively and additively to all tensor expressions.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

### coin_degree_research

**Beyond the square-root barrier: exact-degree coin discrimination and noise-resistant Boolean renormalization** — [`coin_degree.tex`](packages/theoretical-computer-science/coin_degree_research/coin_degree.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/coin_degree_research/README.md).

**Theorem** (Degree exponent and noise invariance) · `thm:main`

> Under \[eq:source\], one has $`1/2\lt \beta\le1`$. For every fixed $`0\lt \rho\le1`$ and $`(1-\rho)/2\lt e\lt 1/2`$,
>
> ```math
> \boxed{\lim_{\delta\downarrow0}\frac{\log D_{\rho,e}(\delta)}{\log(1/\delta)}=\frac1\beta\lt 2.}
> ```
>
> For every $`\zeta\gt 0`$ the upper bound $`D_{\rho,e}(\delta)=O(\delta^{-1/\beta-\zeta})`$ can be realized by repeating a single finite odd gate on disjoint blocks for $`O(\log(1/\delta))`$ levels, with a fixed final odd majority gate. More strongly, for each fixed $`\rho`$ there is a gate with degree $`D`$ and effective slope $`\lambda\gt \sqrt D`$ giving an upper bound $`O(\delta^{-\log D/\log\lambda})`$ with exponent strictly less than two.

**Proposition** (Lower bound for arbitrary randomized Boolean maps) · `prop:lb`

> If $`F`$ is a random Boolean map, with randomness independent of the inputs and supported on functions of degree at most $`d`$, distinguishing $`\pm\delta`$ with error at most $`e\lt 1/2`$, then
>
> ```math
> d+1\ge\left(\frac{1-2e}{-\log(1-\delta)}\right)^{1/\beta}.
> ```
>
> In particular $`D_{\rho,e}(\delta)=\Omega(\delta^{-1/\beta})`$ as $`\delta\downarrow0`$.

**Theorem** (Entire scaling profile) · `thm:entire`

> Let $`G`$ be an odd Boolean gate of degree $`D`$ with $`\lambda=\rho L(G)\gt \sqrt D`$ and $`h=\rho h_G`$. Let $`q=\mathop{\mathrm{deg}} h`$. There is a unique entire function $`\Phi:\mathbb C\to\mathbb C`$ satisfying
>
> ```math
> \Phi(0)=0,\quad\Phi'(0)=1,\qquad \Phi(\lambda z)=h(\Phi(z)).
> ```
>
> It is odd, takes real values in $`[-1,1]`$ on the real axis, and
>
> ```math
> h^{\circ k}(z/\lambda^k)\longrightarrow\Phi(z)
> ```
>
> locally uniformly on $`\mathbb C`$. Its entire-function order is exactly $`\log q/\log\lambda\lt 2`$.

**Corollary** (Superlinear Fisher information) · `cor:fi`

> Let $`Y_k`$ be the output of the depth-$`k`$ homogeneous noisy tree of Theorem \[thm:entire\], before any majority readout, and let $`\mathcal I_k(0)`$ denote the Fisher information about the common leaf mean at zero. Then
>
> ```math
> \mathcal I_k(0)=\lambda^{2k}= (D^k)^{\log(\lambda^2)/\log D},
>  \qquad \frac{\log(\lambda^2)}{\log D}\gt 1.
> ```
>
> The transition scale of $`\mathbb E_tY_k`$ is $`t\asymp\lambda^{-k}`$ and its scaled local profile is $`\Phi`$ from Theorem \[thm:entire\].

<sub>Also in `coin_degree.tex`, not listed: 1 definition, 5 lemmas, 1 remark.</sub>

### connected_counting_research

**Subexponential Relative Counting of Connected Vertex Sets — Modular cancellation, multiaffine fingerprints, and sparse hash buckets** — [`paper.tex`](packages/theoretical-computer-science/connected_counting_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/connected_counting_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported bounded-width model counting \[anthropic,openai\]).

**Theorem** (Main transfer) · `thm:main`

> Given such a family and rational $`0\lt \varepsilon\le1`$, $`0\lt \delta\le1/2`$, there is a bounded-running-time randomized algorithm returning a nonnegative rational $`\widehat C`$ with
>
> ```math
> \mathbb P[(1-\varepsilon)|S|\le\widehat C\le(1+\varepsilon)|S|]\ge 1-\delta.
> ```
>
> If $`S=\varnothing`$ it always returns zero. Its time is
>
> ```math
> (L+1)^{O(1)}\mathop{\mathrm{poly}}(\varepsilon^{-1},\log(1/\delta),b_0)\,2^{O(f(n))},
> ```
>
> where $`b_0`$ is the binary input length of the two accuracy parameters. It uses polynomial space in $`L+n+b_0`$ under the imported polynomial-space manuscript claim. For fixed parameters, $`f(n)=o(n)`$. The same assertions hold with additional witness pins.

**Corollary** (Dense graph problems) · `cor:graph`

> Theorem \[thm:main\] applies to counting nonempty connected induced vertex sets, connected dominating sets, connected vertex covers, inclusion-minimal dominating sets that induce connected subgraphs, connected vertex sets containing specified terminals, and ordered connected bipartitions. Any of these can be restricted to a prescribed cardinality. For explicitly given simple graphs the input factor is polynomial in $`n`$ (and the parameter encoding lengths).

*Proof uses an imported input. Applications section reduces each problem to the main transfer theorem, which rests on an imported, unverified bounded-width counting theorem.*

**Corollary** (Deterministic fixed-modulus counting) · `cor:mod`

> For every fixed prime $`p`$, $`|S|\bmod p`$ is computable deterministically in $`(L+1)^{O(1)}2^{O(n\ell/\sqrt\lambda)}`$ time by setting all weights to $`1`$ and omitting parities. All size coefficients can be obtained with the same exponential factor.

*Proof uses an imported input. Follows from the modular projection lemma plus the imported unverified exact CNF counting theorem; weights set to 1, no parities.*

**Proposition** (Minimal dominating sets with connectedness) · `prop:minimal`

> The family of inclusion-minimal dominating sets of $`G`$ whose induced graph is connected fits Definition \[def:family\], even if $`G`$ is dense. Theorem \[thm:main\] gives a relative approximation to its count and Corollary \[cor:mod\] gives its exact residue modulo each fixed prime.

**Corollary** (Almost-uniform generation)

> For a nonempty solution family, an algorithm returns a witness with distribution within total variation distance $`\varepsilon`$ of uniform (allowing a failure symbol), in time $`2^{O(f(n))}\mathop{\mathrm{poly}}(L,n,1/\varepsilon)`$ and polynomial space under the space premise.

Stated in the paper but not proved there:

**Theorem** (Imported bounded-width model counting \[anthropic,openai\])

> For any fixed width $`a`$, a Boolean $`a`$\-CNF with $`N`$ variables and explicit bit length $`L'`$ can be counted exactly by a uniform deterministic algorithm in time
>
> ```math
> (L'+1)^{O_a(1)}2^{O_a(N\log\log N/\sqrt{\log N})}.
> ```
>
> The OpenAI manuscript additionally claims polynomial space for this bound. The Anthropic formal statement supplies the time bound, even uniformly for growing width with the stated width dependence.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 1 definition, 5 lemmas.</sub>

### cubic_matching_research

**Hard perfect matching on logarithmic-girth cubic graphs — Quadratic-size odd-cut-preserving projections, a sharp SDP relaxation threshold, and fast numerical evaluation** — [`paper.tex`](packages/theoretical-computer-science/cubic_matching_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/cubic_matching_research/README.md).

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

> Use the graphs in Theorem \[th:structure\]. Assume the inputs listed below. As even $`n\to\infty`$:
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

### cubical_tensor_conversion

**The square-root law for switched tensor networks — Exact leading conversion rates, entropic corrections, and cubical rigidity over every field** — [`paper.tex`](packages/theoretical-computer-science/cubical_tensor_conversion/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/cubical_tensor_conversion/README.md).

**Theorem** (Exact large-alphabet capacity) · `thm:main`

> Over every field, for every $`q\ge2`$,
>
> ```math
> \frac1C\le\mathcal R(U_q\to T_q)\le\frac1C+\frac{B\log_2 L}{C\log_2 q}.
> ```
>
> In particular $`\lim_{q\to\infty}\mathcal R(U_q\to T_q)=C^{-1}`$. The lower bound is a supremal rate: every strictly smaller rate is realized by exact local maps on all sufficiently large powers, without an external catalyst. The upper bound also holds with a subexponential common-diagonal overhead, and for arbitrary exact catalysts.

*Proof uses an imported input. Section "Cubical inequalities and the capacity theorem" proves both sides; uses the imported theorems of OpenAI's Euclidean geometry in the asymptotic spectrum of tensors.*

**Theorem** (Entropy correction and metric rigidity) · `thm:entropy`

> Suppose $`a_{[d]}\gt 0`$. Define a probability vector $`\lambda`$ by
>
> ```math
> \lambda_i=\frac{N}{C}\sum_{A\ni i}\frac{a_A b_i^{-2}}{h_A},\qquad
>  \mathsf H(\lambda)=-\sum_i\lambda_i\log_2\lambda_i.
> ```
>
> Then $`\lambda_i\gt 0`$ and, over every fixed field,
>
> ```math
> \mathcal R(U_q\to T_q)=\frac1C+
>  \frac{B\bigl(\log_2 N+\mathsf H(\lambda)\bigr)}{C\log_2 q}
>  +o\!\left(\frac1{\log q}\right).
> ```
>
> Moreover, for spectral points minimizing the conversion-rate ratio at alphabet $`q`$, the normalized wire distances converge, as $`q\to\infty`$, to
>
> ```math
> d_*(x,y)=\frac1B\sqrt{\sum_{i:x_i\ne y_i}b_i^{-2}}.
> ```
>
> The same metric conclusion holds for points whose ratios tend to $`1/C`$, even without requiring the entropy-order optimality. Every limiting metric is realized by an isometric $`d`$\-dimensional orthotope in a compatible CAT(0) spectral extension.

*Proof uses an imported input. Sections on rigidity and on the entropy correction; built on the main theorem and the same imported Euclidean tensor-spectrum theorems.*

**Corollary** (All cuts pass, but the rate tends to zero) · `cor:gap`

> For every field and every $`q\ge2`$,
>
> ```math
> \frac1{\sqrt d}\le R_{d,q}\le\frac1{\sqrt d}+\frac{\sqrt d\log_2(dN)}{N\log_2 q}.
> ```
>
> For every fixed $`q\ge2`$, $`R_{d,q}=(1+O(d^2/2^d))/\sqrt d`$ as $`d\to\infty`$. For fixed $`d`$, as $`q\to\infty`$,
>
> ```math
> R_{d,q}=\frac1{\sqrt d}+\frac{\sqrt d\log_2(dN)}{N\log_2 q}+o(1/\log q).
> ```
>
> Every bipartite flattening rank of $`U_q`$ is at least that of $`T_q`$. More precisely, the smallest rate upper bound supplied by any single bipartite flattening is
>
> ```math
> R_{\rm cut}=\frac{\log_q(N q^N+(d-1)N)}{N}\ge1.
> ```
>
> Thus the ratio of the cut-predicted rate to the true rate is $`(1+o(1))\sqrt d`$ for fixed $`q`$ as $`d\to\infty`$. In terms of the number $`k=2^d`$ of parties, this is an unbounded $`\Theta(\sqrt{\log k})`$ separation.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### degree_constrained_forests

**Rank-compressed signed tensor networks for exact degree-constrained forest counting** — [`forest.tex`](packages/theoretical-computer-science/degree_constrained_forests/forest.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/degree_constrained_forests/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported Boolean contraction theorem) `thm:import`.

**Theorem** (Degree-constrained forest counting) · `thm:main`

> Assume the Boolean tensor-contraction theorem stated in Section \[sec:input\]. There is one deterministic algorithm that outputs every coefficient of $`P_G`$ exactly, in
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

> For a simple undirected graph $`G`$ with $`n`$ vertices and $`m`$ edges, and arbitrary allowed degree sets $`D_v\subseteq\lbrace 0,\ldots,n-1\rbrace`$, the number of spanning trees satisfying $`\deg_T(v)\in D_v`$ for every vertex is computable with the time and space bounds of Theorem \[thm:main\]. The entire distribution of the number of leaves can be output in the same bounds.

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

### dense_cnf_gate_complexity

**Dense-CNF gates do not evade superlinear circuit lower bounds — A signed compilation and an adaptive width–gate tradeoff** — [`paper.tex`](packages/theoretical-computer-science/dense_cnf_gate_complexity/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/dense_cnf_gate_complexity/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (AF-E01, uniform counting; imported) `thm:AF`.

**Theorem** (Two-count signed compilation) · `thm:compile`

> For every CNF-test circuit $`C`$ with $`n`$ inputs and every integer $`k\ge2`$, there are two ordinary CNFs $`F_0,F_1`$ on a common set of at most
>
> ```math
> V=n+4g(C)+2L_k(C)+4
> ```
>
> variables, of width at most $`k+1`$, such that
>
> ```math
> \#\lbrace x:C(x)=1\rbrace =\#F_0-\#F_1.
> ```
>
> They can be constructed in time polynomial in the explicit input length and $`n+g+L_k`$. The same identity holds with any input prefix or specified output values imposed on both CNFs. In particular the reduction is exact, not a randomized estimate. There is no restriction on the number of short clauses.

**Theorem** (Uniform exact counting) · `thm:time`

> Assume AF-E01 (stated in Section \[sec:premise\]). There is one deterministic algorithm which, on input $`C,k`$, computes the count in Theorem \[thm:compile\] in bit time
>
> ```math
> (\mathcal L+V+1)^{O(1)}+
>  2^{O\left((k+2)^2 V\,\frac{\log\log(V+4)}{\sqrt{\log(V+4)}}\right)}.
> ```
>
> The constants are independent of $`k`$. In particular, for fixed $`k`$ and no long clauses, the exponential part is $`2^{O_k((n+g)\log\log(n+g+4)/\sqrt{\log(n+g+4)})}`$. The algorithm needs no promise of satisfiability or nonzero success probability.

*Proof uses an imported input. Time bound proved by applying compilation to the counter; assumes imported AF-E01 uniform CNF counting theorem, stated as premise.*

**Theorem** (Adaptive gate lower bound) · `thm:lower`

> Assume AF-E01. There exist a single language $`W\in\mathsf E^{\mathsf{NP}}`$, a constant $`c\gt 0`$, and an infinite set of input lengths $`\mathcal I`$ with the following property. For every sufficiently large $`N\in\mathcal I`$, every CNF-test circuit $`C`$ computing $`W`$ on $`N`$ inputs, and *every* integer $`k\ge2`$,
>
> ```math
> \mathcal B_k(C):=(k+2)^2\bigl(N+g(C)+L_k(C)\bigr)
>  \gt c\,N\frac{\sqrt{\log N}}{\log\log N}.
> ```
>
> The language and hard lengths do not depend on $`k`$, and the constant is independent of gate arity, clause count, or depth.

*Proof uses an imported input. Proof of the adaptive lower bound section gives full contradiction argument; assumes imported AF-E01 counting theorem.*

**Corollary** (Dense bounded-width gates) · `cor:fixed`

> For each fixed $`k\ge2`$, the same language requires $`\Omega_k(N\sqrt{\log N}/\log\log N)`$ gates at all sufficiently large lengths in $`\mathcal I`$ even when each gate is an arbitrary $`k`$\-CNF or $`k`$\-DNF on previous bits. More generally, the same lower bound holds for $`g+L_k`$ in circuits with unrestricted clause width.

*Proof uses an imported input. Derived from the lower bound by absorbing the N term; inherits assumed AF-E01 premise.*

**Corollary** (Growing-width and near-endpoint threshold gates) · `cor:growing`

> Fix $`0\le\alpha\lt 1/4`$ and let $`k_N=\max(2,\lfloor(\log N)^\alpha\rfloor+1)`$. For all sufficiently large $`N\in\mathcal I`$, a circuit of $`k_N`$\-CNF/DNF gates requires
>
> ```math
> \Omega\left(\frac{N(\log N)^{1/2-2\alpha}}{\log\log N}\right)
> ```
>
> gates. The same bound, up to constants, holds for circuits with arbitrary binary gates, these CNF/DNF gates, and threshold gates on distinct signed incoming wires whose threshold $`t`$ and arity $`d`$ satisfy $`\min\lbrace t,d-t+1\rbrace \le k_N`$. It also holds if exact-weight gates are permitted with $`\min\lbrace t,d-t\rbrace \le k_N-1`$.

*Proof uses an imported input. Derived from lower bound plus threshold gate gadgets ("This proves all of Corollary"); inherits assumed AF-E01 premise.*

**Corollary** (Exact conditional sampling and equivalence)

> For circuits in Theorem \[thm:time\], any specified pattern on the input or gate outputs can be counted exactly with the same asymptotic bound, up to polynomial overhead. The algorithm can find an accepting assignment if one exists, or sample uniformly among all accepting assignments, with polynomial expected overhead. Equivalence of two such circuits can be decided within the same bound with the sum of their gate and long-clause budgets.

Stated in the paper but not proved there:

**Theorem** (AF-E01, uniform counting; imported) · `thm:AF`

> There exist one deterministic finite-stack Turing machine and one absolute constant $`A`$ such that, for every integer width $`w\ge1`$ and each CNF on $`v\ge4`$ occurring variables with $`m\ge2`$ distinct clauses of width at most $`w`$ in the source encoding, the machine counts satisfying assignments within
>
> ```math
> 2^{A\min\left\lbrace wm/\sqrt{\log m},\,
>  w^2v\log\log v/\sqrt{\log v}\right\rbrace }
> ```
>
> steps. The machine and $`A`$ are independent of $`w`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 1 definition, 1 lemma.</sub>

### dense_mixed_circuit_research

**Exact counting and superlinear lower bounds for dense mixed-basis Boolean circuits** — [`main.tex`](packages/theoretical-computer-science/dense_mixed_circuit_research/main.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/dense_mixed_circuit_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Accepted counting input, AF-E01) `thm:input`.

**Theorem** (Mixed-basis exact counting) · `thm:count`

> Under Theorem \[thm:input\], there is a single deterministic algorithm computing the number of accepting primary-input assignments of every circuit in Definition \[def:model\] in bit time
>
> ```math
> (L+N)^{O(1)} 2^{O\left(b\log q+(k+1)^2 N\log(q+1)h(N)\right)}.
> ```
>
> All constants in the exponent and polynomial overhead can be chosen absolute. The same bound, up to a polynomial factor, applies after fixing any subset of inputs or gate values, to finding an accepting assignment, and to obtaining the exact Hamming-weight profile of the primary inputs. For fixed $`k`$ and $`q`$, there is also a polynomial-working-space algorithm with time $`(L+N)^{O_{k,q}(1)}2^{O_{k,q}(b+Nh(N))}`$, using \[openai\] instead of Theorem \[thm:input\].

*Proof uses an imported input. Proved via Ramanujan-sum identity, accumulator lemma and counting calls; assumes accepted AF-E01 counting theorem.*

**Theorem** (One language, simultaneous lower bound) · `thm:lower`

> Under Theorem \[thm:input\], there exist a language $`W\in\mathsf{E}^{\mathsf{NP}}`$ and positive rational constants $`c,\delta`$ such that at infinitely many input lengths $`n`$, *no* circuit of Definition \[def:model\] computes $`W`$ on $`\lbrace 0,1\rbrace ^n`$ while satisfying both
>
> ```math
> \begin{aligned}
> (k+1)^2\lceil\log(q+1)\rceil(n+g)&\le c n B(n),\\
>  b\lceil\log q\rceil &\le\delta n.
> \end{aligned}
> ```
>
> The hard lengths and language are simultaneous for all admissible choices of $`k,q,g,b`$, not just one fixed parameter sequence. They do not depend on the circuit's depth or wire count.

*Proof uses an imported input. Single-witness-language section gives the contradiction proof; assumes accepted AF-E01 counting theorem.*

**Corollary** (Fixed modulus and width) · `cor:fixed`

> For each fixed $`k\ge2`$ and $`q\ge2`$, the same $`W`$ at the hard lengths of Theorem \[thm:lower\] requires more than
>
> ```math
> c_{k,q}\, n\frac{\sqrt{\log n}}{\log\log n}
> ```
>
> noninput gates if at most $`\delta_q n`$ gates are exceptional, where $`c_{k,q},\delta_q\gt 0`$. For example, all ordinary gates can be arbitrary 2-DNFs/2-CNFs, while up to $`\delta_q n`$ gates are arbitrary weighted MOD-$`q`$ gates. Any fixed finite family of moduli is covered by choosing a common multiple. At the same hard lengths, for each fixed $`0\lt \eta\lt 1/4`$ and widths $`k\le(\log n)^{1/4-\eta}`$ with fixed $`q`$, one obtains a lower bound of order $`n(\log n)^{2\eta}/\log\log n`$ under the same exceptional-gate restriction.

*Proof uses an imported input. Follows from the lower bound by substituting fixed parameters, proof ending "proves Theorem and Corollary"; assumes AF-E01.*

**Proposition** · `prop:rich`

> For every sufficiently large $`d`$ there is a function of $`d`$ bits computable by one width-2 DNF gate that requires $`\Omega(d)`$ gates over the basis of unbounded AND/OR and all binary Boolean gates (with free wire complementation). More generally, for fixed $`k\ge2`$, some width-$`k`$ monotone DNF on $`d`$ inputs requires $`\Omega(\min\lbrace \binom dk/d,\sqrt{\binom dk}\rbrace )`$ such gates.

**Theorem** (Prime implicant enumerator) · `thm:prime`

> Assume the fixed-width instance of Theorem \[thm:input\] (or \[openai\]). Given an arbitrary CNF with $`a`$ declared variables and $`m`$ clauses, regardless of widths or incidence density, the polynomial
>
> ```math
> P_F(X)=\sum_{p\text{ a prime implicant of }F}X^{|p|}
> ```
>
> can be computed exactly in deterministic time $`\mathop{\mathrm{poly}}(L+a+m)2^{O((a+m)h(a+m))}`$ and polynomial working space using \[openai\]. Here a prime implicant is an inclusion-minimal consistent partial assignment that forces $`F=1`$ on all completions, and $`|p|`$ counts its assigned variables. This includes unsatisfiable CNFs, tautologies, and arbitrary signed literals.

**Corollary** (Dense hypergraphs and graphs) · `cor:dom`

> For an arbitrary hypergraph on $`a`$ vertices and $`m`$ explicitly given edges, the size distribution of all inclusion-minimal transversals is computable in the bound of Theorem \[thm:prime\]. For an arbitrary simple undirected graph on $`a`$ vertices (including dense graphs), the size distribution of all inclusion-minimal dominating sets is computable in deterministic time $`\mathop{\mathrm{poly}}(a)2^{O(ah(a))}`$ and polynomial working space. The smallest and largest sizes and their exact multiplicities follow from the polynomial. The analogous bound holds for inclusion-minimal total dominating sets, with the open rather than closed neighborhoods as edges.

Stated in the paper but not proved there:

**Theorem** (Accepted counting input, AF-E01) · `thm:input`

> There is one deterministic finite-alphabet machine and an absolute constant $`A`$ such that for every $`K\ge1`$, a CNF with $`v\ge4`$ occurring variables, $`m\ge2`$ distinct clauses, and width at most $`K`$ can be counted exactly within
>
> ```math
> 2^{A\min\lbrace Km/\sqrt{\log m},\ K^2v\log\log v/\sqrt{\log v}\rbrace }
> ```
>
> steps, in the source's binary encoding.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `main.tex`, not listed: 1 definition, 3 lemmas.</sub>

### deterministic_global_rigidity

**Deterministic recognition of generic global rigidity — in time $`\exp\exp(O(\sqrt{\log n}\,\log\log n))=2^{n^{o(1)}}`$** — [`deterministic_global_rigidity.tex`](packages/theoretical-computer-science/deterministic_global_rigidity/deterministic_global_rigidity.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/deterministic_global_rigidity/README.txt).

**Theorem** (Main result) · `thm:main`

> Assume the characteristic-zero hitting-set result stated in \[sec:input\], in its stronger form. There is one deterministic algorithm which, given a simple graph $`G=([n],E)`$ and a dimension $`1\le d\le n-2`$, decides generic global rigidity in $`\mathbb R^d`$ in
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
> Here $`R`$ is the rigidity matrix and $`\Omega`$ the stress matrix, defined in \[sec:geometry\]. We have $`D\le n^3`$ for $`n\ge3`$, and
>
> ```math
> |w_e|\le \max(1,|E|)\,r!\,D^{r+1}\qquad(e\in E).
> ```
>
> The complete certificate has $`O(n^4\log n)`$ bits, and all four conditions in \[eq:checks\] are checkable in deterministic polynomial bit time. Every certificate passing those conditions certifies the generic graph property, whether or not it was produced by our construction.

*Proof uses an imported input. Sections 4-9, ending "completing the proofs of thm:main, cor:weak"; uses the imported hitting-set results listed in Section "Exactly what is imported".*

**Corollary** (Weaker source input) · `cor:weak`

> If only the weaker hitting-set theorem in \[sec:input\] is used, every conclusion of \[thm:main\] holds with running time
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

> Let $`1\le d\le n-2`$. If any rational $`p,w`$ satisfy all four conditions in \[eq:checks\], then $`G`$ is generically globally rigid in dimension $`d`$.

**Corollary** (All dimensions and bounded deletion budgets) · `cor:profile`

> In the time form \[eq:time\], one can compute a given graph's complete generic global-rigidity profile for $`d=1,\ldots,n-2`$, with a certificate in every YES dimension. For each fixed integer $`b\ge0`$, one can also decide whether generic global rigidity in a specified dimension survives every deletion of at most $`b`$ edges, or every deletion of at most $`b`$ vertices.

<sub>Also in `deterministic_global_rigidity.tex`, not listed: 1 definition, 3 lemmas.</sub>

### exact_parametric_stochastic_games

**Exact Parametric Stochastic Games with Polynomial Delay — An output-sensitive continuation theorem from a polynomial-time game solver** — [`parametric_games.tex`](packages/theoretical-computer-science/exact_parametric_stochastic_games/parametric_games.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/exact_parametric_stochastic_games/README.md).

**Theorem** (Global symbolic continuation) · `thm:main`

> Assume an algorithm that computes the exact value vector of any rational instance of \[eq:bellman\] satisfying \[eq:promise\] in $`S(L)`$ deterministic bit operations, where $`S`$ is polynomial (or quasipolynomial). There is a deterministic algorithm which returns a partition
>
> ```math
> 0=\alpha_0\lt \alpha_1\lt \cdots\lt \alpha_B=1
> ```
>
> with the following properties.
>
> **1\.** On $`(\alpha_{h-1},\alpha_h)`$, the vector $`v(x)`$ is a vector of rational functions in $`\mathbb Q(X)`$, explicitly computed, and a single pure stationary policy pair is optimal from every initial state against arbitrary opposing strategies. At each interior endpoint, either adjacent pair and value expression is valid.
>
> **2\.** The partition is minimal: adjacent pieces have different rational-function vectors (not merely different selected policies). Each interior endpoint is represented by a nonzero integer polynomial and a rational isolating interval containing exactly one distinct real root of that polynomial.
>
> **3\.** The algorithm makes exactly $`B`$ calls to the numerical value solver, each on an input of length $`L^{O(1)}`$. Its total bit cost is
>
> ```math
> (B+1)\bigl(L^{O(1)}+S(L^{O(1)})\bigr).
> ```
>
> With a polynomial solver it has polynomial delay, including before its first and after its last output, and polynomial working storage if the pieces are streamed. The oracle workspace may be included; a polynomial-time solver uses polynomial space.
>
> **4\.** All globally optimal deterministic stationary action choices at any interior parameter can be recovered from the reported polynomial residuals, without enumerating policy pairs. The entire output, including absence of redundant boundaries, has an independently polynomial-time checkable certificate.

**Corollary** (Consequence of the November 24 result) · `cor:poly`

> Under Theorem 11 of \[sp\], the complexity in \[eq:cost\] is $`(B+1)L^{O(1)}`$. The output is exact; in particular there is no precision assumption, no promise of an isolated optimal strategy, and no dependence on the inverse of the smallest positive stopping probability other than its encoded bit length.

*Proof uses an imported input. Follows from the main theorem and the numerical reduction, assuming Theorem 11 of the November 24 manuscript (accepted, unverified).*

**Corollary** (Earlier premise alone) · `cor:qp`

> Under the October 5 theorem \[qp\] alone, the same symbolic output and certificates can be computed in $`(B+1)2^{O((\log(L+2))^2)}`$ bit operations using polynomially many threshold calls per piece. Here we claim quasipolynomial delay, not polynomial delay or polynomial oracle workspace.

*Proof uses an imported input. Proved in the section on recovering exact values by binary search and continued fractions, assuming the earlier October 5 mean-payoff theorem.*

**Proposition** (Tent-map family) · `prop:tent`

> For every $`k\ge1`$ there is a game with $`3(k+1)`$ live states, two actions at most per state, and three possible terminal rewards $`-1,0,1`$. Its continuation graph is acyclic, every continuation row has sum at most $`3/4`$, and the only nonconstant primitive probabilities are $`x`$ and $`1-x`$ in the initial-layer stopping rows. Under the natural sparse encoding it has length $`O(k\log(k+2))`$. Its value vector has at least $`2^k`$ distinct maximal open rational pieces.

<sub>Also in `parametric_games.tex`, not listed: 1 definition, 2 lemmas.</sub>

### expander_cut_research

**Formal arithmetic hardness on every expander, despite easy evaluation over many finite fields** — [`paper.tex`](packages/theoretical-computer-science/expander_cut_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/expander_cut_research/README.md).

**Theorem** (Transfer and main lower bound) · `thm:main`

> Let $`G`$ be connected, $`h=h(G)`$, and $`D`$ be prime to $`\mathop{\mathrm{char}} F`$ when the characteristic is positive (no restriction in characteristic zero). For $`m\ge2`$ with
>
> ```math
> r_m=1+(m-1)^2+(m-2)^2(m-1)\le h,
> ```
>
> there is an explicit coefficient-extraction reduction from $`Z_{G,D}`$ to $`\mathop{\mathrm{HC}}_m`$, with overhead polynomial in $`m,D`$ per circuit gate for exact and Laurent-border circuits. For the truncated Zariski border model the overhead is polynomial in $`N,M,D,m`$ per gate.
>
> Consequently, accepting the manuscript theorem of OpenAI \[oaihc\], for any fixed $`a\gt 0,b\gt 0`$ and sufficiently large $`N`$, every connected $`G`$ with $`h(G)\ge N^a`$ and every $`D\le N^b`$ satisfying the characteristic condition obey
>
> ```math
> \underline{L}_{\le DM}(Z_{G,D})\ge
>  \exp\!\left(c_a\frac{(\log N)^2}{(\log\log N)^2}\right),
> ```
>
> for some $`c_a\gt 0`$ (the threshold may depend on $`a,b`$ and the characteristic). In particular the same is a lower bound for exact and ordinary border circuits. Using only the Anthropic lower bound \[anthvp\] instead, exact and Laurent-border sizes are at least $`\exp(c'_a(\log N)^{4/3})`$.

**Theorem** (Many-field evaluation separation) · `thm:many`

> Fix a prime power $`q=p^f`$ and a positive vertex-expansion constant $`\alpha`$. Write $`\partial_V S`$ for the vertices outside $`S`$ adjacent to a vertex in $`S`$. For every sufficiently large connected $`N`$\-vertex graph $`G`$ satisfying
>
> ```math
> |\partial_V S|\ge\alpha |S|\qquad(0\lt |S|\le N/2),
> ```
>
> put $`\ell=\lfloor\sqrt{\log_q N}\rfloor`$ and $`D_N=\prod_{j=1}^{\ell}(q^j-1)`$. Then $`D_N\le N`$ and $`Z_{G,D_N}`$ has the lower bounds of Theorem \[thm:main\] in characteristic $`p`$, even over $`\overline{\mathbb F}_p`$. Yet, for each $`1\le j\le\ell`$, the function on $`\mathbb F_{q^j}^{E}`$ given by evaluating this same formal polynomial is computable uniformly in deterministic logarithmic space, with the graph and weights supplied as input. For bounded-degree graphs its degree is $`O(N^2)`$ and it has $`O(N)`$ variables. In characteristic two, evaluation is exactly the connectivity indicator for the spanning graph formed by zero-weight edges.

*Proof uses an imported input. Lower bounds follow from thm:main transfer, which accepts OpenAI Hamiltonian-cycle circuit lower bound; lem:easy part unconditional.*

**Corollary** (Explicit cubic examples) · `cor:ram`

> Assume OpenAI family 178 \[oairam\]. For every fixed $`d\ge3`$, every sufficiently large even $`N`$, and every fixed finite field $`\mathbb F_q`$, one can deterministically construct in polynomial bit time a simple $`d`$\-regular Ramanujan graph and the integer exponent $`D_N`$ of Theorem \[thm:many\]. These graphs give a uniformly specified polynomial family with the stated lower bounds, while all the indicated finite-field evaluation functions are in deterministic logarithmic space. In particular $`d=3`$ suffices.

*Proof uses an imported input. Assumes OpenAI family 178 (Ramanujan construction) plus lower bounds of thm:main/thm:many.*

**Corollary**

> For fixed maximum degree $`\Delta`$, fixed $`D\ge1`$, and fixed integer bound $`W\ge1`$, $`Z_{G,D}(w)`$ on $`0\le w_e\le W`$ has a uniform exact deterministic bit algorithm in time $`2^{O(N/\sqrt{\log N})}`$, accepting the clause-count theorem of Anthropic \[antheth\]. Thus for $`D=1`$ it applies over the integers to the very same zero-field cut polynomial with the all-characteristic arithmetic lower bound (over characteristic zero). This statement is for fixed $`D,W`$ only, not for the growing exponent $`D_N`$.

<sub>Also in `paper.tex`, not listed: 5 lemmas.</sub>

### four_cycle_research

**Sparse Four-Cycle Counting and All-Edge Sensitivity — A deterministic exponent of $`(13-\sqrt{19})/6`$** — [`paper.tex`](packages/theoretical-computer-science/four_cycle_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/four_cycle_research/README.md).

**Theorem** (Main algorithm) · `thm:main`

> Assume the rectangular upper bound \[eq:mm\] below. For every fixed $`\varepsilon\gt 0`$ there is a uniform deterministic algorithm which, given $`G`$, integer vectors $`w,h\in\mathbb Z^E`$ with $`|w_e|,|h_e|\lt 2^B`$, computes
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
> can all be computed within $`O_\varepsilon(M^{\gamma_\star+\varepsilon})`$ word time, as can the unconditional histogram $`D_j`$ and the analogous vertex-conditioned histograms. Integer-weighted versions have the cost \[eq:bit\]. More generally a fixed number of marked edge sets can be handled simultaneously, with a constant depending on that number.

**Corollary** (Permutation profiles)

> Under the same rectangular premise, for a permutation of length $`n`$, all 24 exact counts of order-isomorphic subsequences of length four can be computed deterministically in time $`O_\varepsilon(n^{\gamma_\star+\varepsilon})`$ in the word model.

<sub>Also in `paper.tex`, not listed: 1 lemma, 1 remark.</sub>

### gaussian_inference_research

**Exact Inference Is Hard Arbitrarily Close to a Gaussian — A permanent encoding with bounded analytic features and invisible lower moments** — [`paper.tex`](packages/theoretical-computer-science/gaussian_inference_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/gaussian_inference_research/README.md).

**Theorem** (Near-Gaussian encoding) · `thm:main`

> Let $`n,k\ge1`$, $`0\lt \beta\le1`$, $`b=1+\beta/2`$, $`m=2n`$, and $`\delta=\beta/(256m^2)`$. There is a positive analytic function $`R_A:\mathbb R^{n+1}\to\mathbb R`$ for each $`A\in[-1,1]^{n\times n}`$, explicitly described using $`O(n^2+k)`$ elementary operations and rational constants when $`\beta`$ is rational, with the following properties.
>
> **1\.** $`V_A(u)=b\left\lVert u\right\rVert^2/2-\log R_A(\sqrt b\,u)+\log R_A(0)`$ is even, $`V_A(0)=0`$, $`\nabla V_A(0)=0`$, and for all $`u`$,
>
> ```math
> I_{n+1}\preceq\nabla^2 V_A(u)\preceq (1+\beta) I_{n+1}.
> ```
>
> **2\.** If $`\pi_A`$ has Lebesgue density proportional to $`e^{-V_A}`$, then at every point
>
> ```math
> \left|\frac{d\pi_A}{d\gamma_{n+1,b}}-1\right|\le4\delta,
> \qquad \left\lVert \pi_A-\gamma_{n+1,b}\right\rVert_{\mathrm{TV}}\le2\delta.
> ```
>
> **3\.** Put $`\lambda=\delta/(8n)^n`$ and $`Z_A=\mathbb E_{\gamma_{n+1}} R_A`$. Then
>
> ```math
> Z_A=1+\lambda\mathop{\mathrm{per}}(A),\qquad
> \mathcal Z_A:=\left(\frac b{2\pi}\right)^{(n+1)/2}\int_{\mathbb R^{n+1}} e^{-V_A(u)}\,du=\frac{Z_A}{R_A(0)}.
> ```
>
> The positive number $`R_A(0)`$ is independent of $`A`$ and is explicitly rational for rational $`\beta`$.
>
> **4\.** Let $`Y`$ denote the last coordinate under $`\pi_A`$. Its moments of all integer orders $`0\le j\lt 2k`$ agree exactly with those of $`N(0,b^{-1})`$. For a positive, explicitly rational constant $`C_k`$ depending only on $`k`$,
>
> ```math
> M_A:=\frac{b^k\mathbb E_{\pi_A} Y^{2k}}{(2k-1)!!}=1+\frac{\delta}{C_k Z_A}.
> ```
>
> In particular for $`k=1`$ the mean is zero and the encoded statistic is a single variance. Either $`\mathcal Z_A`$ or $`M_A`$ determines $`\mathop{\mathrm{per}}(A)`$ by a fixed rational expression of constant arithmetic size.

**Corollary** (Precision separation) · `cor:main`

> For rational $`\beta\gt 0`$, evaluating either of the two rational-valued targets in Theorem \[thm:main\] exactly is #P-hard under polynomial-time reductions on $`0`$–$`1`$ matrix inputs. More precisely, with $`a=\delta/C_k`$, additive accuracy
>
> ```math
> \varepsilon_{\mathcal Z}=\frac{\lambda}{4R_A(0)},\qquad
>  \varepsilon_M=\frac{a\lambda}{16}
> ```
>
> suffices to recover the exact integer permanent by a single call and rounding. When $`k`$ and the bit length of $`\beta`$ are polynomial in $`n`$, both error tolerances have polynomial bit length. For fixed $`k`$ and $`\beta\ge n^{-O(1)}`$, $`O(n\log n)`$ bits of absolute precision suffice.
>
> Assuming AF-V01/02/05, any exact rational arithmetic circuit for either target on the input cube has size $`n^{\Omega((\log n)^{1/3})}`$, and the polynomial $`\mathcal Z_A`$ (with $`k,\beta`$ fixed per dimension) has the same lower bound for division-free border size. With the numerical transfer theorem in \[numerical\], the exact arithmetic lower bound also has a precision-uniform randomized decision-program counterpart (Section \[sec:numerical\]).

*Proof uses an imported input. Hardness part proved via Valiant's permanent theorem; circuit lower bounds assume the imported Anthropic bounds AF-V01/02/05.*

**Theorem** (Joint Gaussian moment matching with hard next moment) · `thm:joint`

> Use the parameters and features of Theorem \[thm:main\], and set
>
> ```math
> \widehat R_A(x,y)=1+\delta H_A(x)h_k(y),\qquad
> \widehat V_A(u)=b\left\lVert u\right\rVert^2/2-\log\widehat R_A(\sqrt b\,u).
> ```
>
> The potential is analytic, even, normalized at its known minimizer $`0`$, and satisfies $`I\preceq\nabla^2\widehat V_A\preceq(1+\beta)I`$. The associated probability law $`\widehat\pi_A`$ has Gaussian-relative partition function exactly $`1`$, and
>
> ```math
> \left|\frac{d\widehat\pi_A}{d\gamma_{n+1,b}}-1\right|\le\delta,
> \qquad\left\lVert \widehat\pi_A-\gamma_{n+1,b}\right\rVert_{\mathrm{TV}}\le\delta/2.
> ```
>
> For every real polynomial $`p`$ of total degree less than $`2k`$,
>
> ```math
> \mathbb E_{\widehat\pi_A}p=\mathbb E_{\gamma_{n+1,b}}p.
> ```
>
> In particular for $`k\ge2`$, the entire unscaled law is centered and isotropic, with covariance $`I_{n+1}`$ (the displayed scaled law has covariance $`b^{-1}I_{n+1}`$). Its first $`n`$ coordinates are jointly exactly Gaussian, irrespective of $`k`$. Nevertheless, for its final coordinate $`Y`$,
>
> ```math
> \widehat M_A:=\frac{b^k\mathbb E_{\widehat\pi_A}Y^{2k}}{(2k-1)!!}
>  =1+\frac{\lambda}{C_k}\mathop{\mathrm{per}}(A).
> ```
>
> Hence the exact value of just this local moment is #P-hard on rational descriptions; additive accuracy $`\lambda/(4C_k)`$ suffices to recover the $`0`$–$`1`$ permanent. The assumed AF-V01/02 bounds imply $`n^{\Omega((\log n)^{1/3})}`$ exact rational circuit and division-free border circuit lower bounds for $`\widehat M_A`$. The numerical transfer theorem also applies to this polynomial as in Section \[sec:numerical\].

**Theorem** (Transfer to near-Gaussian inference) · `thm:numeric`

> Assume AF-V02 and the numerical theorem just stated. There is $`c_0\gt 0`$ so that for all sufficiently large $`n`$, with $`s_n=\lfloor n^{c_0(\log_2 n)^{1/3}}\rfloor`$, and any fixed $`k,\beta`$ in the permitted ranges, every randomized arithmetic decision program of depth at most $`s_n`$ for any $`T\in\lbrace \mathcal Z_A,M_A,\widehat M_A\rbrace`$ obeys
>
> ```math
> \Pr\lbrace |\mathrm{output}-T(A)|\le\epsilon\rbrace
>  \le\min(1,C_{n,k,\beta}\epsilon^{\alpha_n}),
>  \qquad \alpha_n=\frac1{2^{s_n+c_1}+n},
> ```
>
> where $`A`$ is uniform on $`[0,1]^{n^2}`$, $`c_1`$ is an absolute integer, and $`C_{n,k,\beta}`$ is finite and independent of the program and its precision-dependent constants. In particular, no polynomial operation bound independent of precision attains uniform success probability $`2/3`$ at arbitrarily small error.

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

### geometric_sdp_lower_bounds

**Exponential SDP lower bounds for matching on a line and a one-unit transition for Euclidean TSP** — [`paper.tex`](packages/theoretical-computer-science/geometric_sdp_lower_bounds/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/geometric_sdp_lower_bounds/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Source theorem, fixed shift; OpenAI \[openai\]) `thm:input`.

**Theorem** (Line matching, even exponentially large factors) · `thm:line`

> There are absolute constants $`\gamma,c\gt 0`$ and $`N_0`$ with the following property. For every even $`N\ge N_0`$ and every integer $`1\le A\le 2^{\gamma N}`$, there is a fixed set $`S_{N,A}`$ of $`N`$ distinct integers of magnitude $`O(AN^2)`$ such that any common real SDP relaxation of perfect matchings on $`[N]`$ guaranteeing factor $`A`$ for every bijection $`p:[N]\to S_{N,A}`$, with costs $`c_{ij}=|p(i)-p(j)|`$, has order at least $`2^{cN}`$.
>
> Consequently, even an approximation factor $`2^{\gamma' N}`$, for some absolute $`\gamma'\gt 0`$, on one-dimensional Euclidean instances with $`O(N)`$\-bit coordinates requires order $`2^{\Omega(N)}`$. For every fixed factor the same conclusion holds on an integer grid of diameter $`O(N^2)`$, and it requires only the headline fixed-shift theorem of \[openai\].

*Proof uses an imported input. Proved via slack lemma and uniform near-endpoint bound, but depends on imported OpenAI PSD-rank theorem (thm:input).*

**Theorem** (A one-unit TSP transition) · `thm:tsp`

> There are absolute constants $`\eta,b\gt 0`$ such that for every sufficiently large $`N`$ divisible by four, an explicit family of $`N`$\-city Euclidean metrics with all nonzero distances in $`\lbrace 3,4,5\rbrace`$ has the following properties. The metrics admit realizations in affine dimension $`N/2+1`$, with half-integral coordinates in an ambient dimension $`N+4`$. Each has TSP optimum $`7N/2+1`$.
>
> **(i)** Any common SDP relaxation of Hamiltonian cycles guaranteeing additive error $`\rho\le 1-2^{-\eta N}`$ has order at least $`2^{bN}`$.
>
> **(ii)** A common LP with $`O(N^2)`$ inequalities guarantees additive error $`1`$ for this family. In particular it admits an SDP of order $`O(N^2)`$.
>
> The fixed-error part of (i), for each fixed $`0\le\rho\lt 1`$, also follows from the headline theorem in \[openai\] alone.

*Proof uses an imported input. Proved via explicit TSP construction and lemma slack; lower bound (i) uses imported OpenAI PSD-rank theorem.*

**Corollary** (Exponential worst-case gap for small common formulations) · `cor:gap`

> For any sequence of common SDP relaxations of order $`2^{o(N)}`$ containing all perfect matchings, for every sufficiently large even $`N`$ there is a relabelling of $`S_{N,\lfloor2^{\gamma N}\rfloor}`$ on which the factor-$`\lfloor2^{\gamma N}\rfloor`$ guarantee fails. The optimal integer solution is obtainable by sorting. In particular, this applies to common polynomial-size LPs and SDPs. The failure can be an unbounded relaxation, or a finite lower bound below the specified threshold; no positive relaxation value is presumed.

*Proof uses an imported input. Corollary of thm:line, which rests on imported OpenAI PSD-rank source theorem.*

**Corollary** (Relative approximation for this Euclidean TSP family)

> A common SDP with multiplicative guarantee $`1+1/(7N+1)`$ requires exponential order. Indeed, writing $`L=7N/2+1`$ for the true optimum, $`L/(1+1/(7N+1))=L-1/2`$. At the slightly weaker factor $`1+2/(7N)`$ the degree LP suffices, since $`L/(L-1)=1+2/(7N)`$. These are relative guarantees for the displayed family, not guarantees for arbitrary Euclidean TSP instances.

*Proof uses an imported input. Direct arithmetic from thm:tsp; exponential order relies on imported OpenAI PSD-rank theorem.*

Stated in the paper but not proved there:

**Theorem** (Source theorem, fixed shift; OpenAI \[openai\]) · `thm:input`

> There is an absolute $`c_0\gt 0`$ such that for every fixed $`0\lt \varepsilon\lt 1`$, $`\mathop{\mathrm{rank_{psd}}} B_n(\varepsilon)\ge 2^{c_0n}`$ for all sufficiently large even $`n`$ (the threshold can depend on $`\varepsilon`$).

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 2 lemmas, 2 remarks.</sub>

### gram_and_transport_research_2026-11-30

**Recovering every integral Gram realization — Quantum algorithms at small determinant and codimension** — [`gram_factorization/gram_factorization.tex`](packages/theoretical-computer-science/gram_and_transport_research_2026-11-30/gram_factorization/gram_factorization.tex)

**Sharp truncation growth for simultaneous Euclidean couplings** — [`sharp_transport/sharp_transport.tex`](packages/theoretical-computer-science/gram_and_transport_research_2026-11-30/sharp_transport/sharp_transport.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/gram_and_transport_research_2026-11-30/README.md).

#### `gram_factorization/gram_factorization.tex`

**Theorem** (Complete integral Gram recovery) · `thm:main`

> Assume the uniform quantum standard-lattice recovery theorem stated in Section \[sec:oracle\]. There is a uniform quantum algorithm with the following properties. Given a positive definite symmetric matrix $`G\in\mathbb Z^{n\times n}`$, $`n\geq1`$, an integer $`c\geq0`$, and an integer accuracy parameter $`k\geq1`$ (put $`\varepsilon=2^{-k}`$), it outputs a list of representatives of factors \[eq:factor\] modulo signed row permutations. Every output is an exact valid factor, and there are no duplicate representatives. With probability at least $`1-\varepsilon`$, every equivalence class occurs. On every run, its time is bounded by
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

> Fix $`A,K\gt 0`$. If $`\Delta\leq(n+2)^A`$ and $`c\leq\log^K(n+2)`$, complete recovery has running time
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
> times a polynomial in their bit lengths. Enumerate the symmetric integer matrices in the box \[eq:height\], and keep exactly the positive definite matrices of determinant $`d`$.

<sub>Also in `gram_factorization/gram_factorization.tex`, not listed: 2 definitions, 5 lemmas.</sub>

#### `sharp_transport/sharp_transport.tex`

**Theorem** (Sharp truncated order) · `thm:main`

> Let $`d\ge2`$, $`p\gt 1`$, and $`\eta\ge1`$. Then
>
> ```math
> \frac13\eta^{1-1/p}
>  \le R_{d,p}(\eta)
>  \le\min\left\lbrace \eta,\frac{pA_d}{p-1}\eta^{1-1/p}\right\rbrace .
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
> A single simultaneous coupling achieves the upper bound in \[eq:main\] for all $`p\gt 1`$ and all $`\eta\ge1`$. The same conclusions hold for $`\mathcal P_p(\mathbb R^d)`$.

**Proposition** (A common weak-$`L^1`$ bound) · `prop:tail`

> The coupling of Lemma \[lem:input\] satisfies, for every $`r\gt 0`$,
>
> ```math
> \mathbb P\lbrace \left\lVert X_\mu-X_\nu\right\rVert_2\gt r\rbrace
>  \le \min\left\lbrace 1,\frac{A_dW_1(\mu,\nu)}{r}\right\rbrace .
> ```

**Proposition** (Exact edge minimax value) · `prop:cycle`

> For $`p\gt 0`$, $`\eta\ge1`$, and $`m\ge2`$,
>
> ```math
> \begin{aligned}
> &\inf_{(X_0,\ldots,X_{m-1})}
>  \max_{0\le j\lt m}
>  \mathbb E\min\left\lbrace
>   \frac{\left\lVert X_j-X_{j+1}\right\rVert_2^p}{a_m^p},\eta\right\rbrace
>  \\
>  &\hspace{25mm}=1+\frac{\min\lbrace K_{m,p},\eta\rbrace -1}{m},
> \end{aligned}
> ```
>
> where $`X_j\sim\mu_j`$ and $`X_m:=X_0`$. This minimax problem concerns the $`m`$ cycle edges; it is not a claim of an exact value for all pairs or for \[eq:definition\].

**Corollary** (Common randomness on a bounded target) · `cor:bounded`

> Let $`K\subset\mathbb R^d`$ be a bounded Borel set of diameter $`D_K`$, and $`p\gt 1`$. There is a simultaneous coupling of all laws supported on $`K`$ such that
>
> ```math
> \left\lVert X_\mu-X_\nu\right\rVert_{L^p}
>  \le\left(\frac{pA_d}{p-1}D_K^{p-1}W_1(\mu,\nu)\right)^{1/p}
>  \le\left(\frac{pA_d}{p-1}D_K^{p-1}W_p(\mu,\nu)\right)^{1/p}.
> ```
>
> If $`K`$ contains a nondegenerate planar circle, the exponent $`1/p`$ of $`W_p`$ cannot be increased in a uniform estimate over all laws on $`K`$, for any simultaneous coupling.

<sub>Also in `sharp_transport/sharp_transport.tex`, not listed: 1 definition, 1 lemma.</sub>

### integral_sums_of_squares_research

**A determinant-parameter quantum algorithm for integral sums of squares** — [`paper.tex`](packages/theoretical-computer-science/integral_sums_of_squares_research/paper.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/integral_sums_of_squares_research/README.txt).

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

> Fix the error tolerance, or more generally allow $`p\leq\beta^{O(1)}`$. For every fixed $`A\gt 0`$, Theorem \[thm:main\] runs in quantum quasipolynomial time in $`\beta`$ on inputs satisfying
>
> ```math
> D\leq \bigl(\log_2(\beta+2)\bigr)^A.
> ```
>
> For every fixed excess dimension $`k`$ and fixed $`A\gt 0`$, Theorem \[thm:fixedk\] is quantum quasipolynomial on $`D\leq\beta^A`$.

<sub>Also in `paper.tex`, not listed: 6 lemmas.</sub>

### interaction_cycle_rank_simulation

**Subexponential Exact Quantum Simulation in Interaction Cycle Rank — Arbitrary coefficient precision and polynomial workspace** — [`paper.tex`](packages/theoretical-computer-science/interaction_cycle_rank_simulation/paper.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/interaction_cycle_rank_simulation/README.txt).

Imported inputs, stated below but not proved in the packet: Proposition (Imported contraction interface) `prop:source`.

**Theorem** (Exact contraction in cycle rank) · `thm:network`

> Fix integers $`d_0,D\ge2`$ and a number field $`K`$ with a fixed embedding into $`\mathbb C`$. For networks of maximum degree at most $`d_0`$, bond dimensions at most $`D`$, and explicitly represented entries in $`K`$, there is a deterministic exact contraction algorithm with
>
> ```math
> \begin{aligned}
> T(\mathcal N)&\le (L+1)^a\,2^{C\mathfrak f(\beta(\mathcal N))},\\
>  S(\mathcal N)&\le (L+1)^a,
> \end{aligned}
> ```
>
> for constants $`a,C`$ depending only on the fixed data. Rational entries are the special case $`K=\mathbb Q`$. Arbitrarily large numerators and denominators are allowed. The algorithm follows from the source contraction argument specified in Section \[sec:source\].

**Theorem** (Quantum simulation) · `thm:quantum`

> Fix a number field $`K\subseteq\mathbb C`$ closed under complex conjugation. Let $`U`$ be a circuit of one- and two-qubit unitary matrices whose entries are explicitly given in $`K`$, with full binary input length $`L`$. The initial computational-basis string is included in the input. Then each of the following quantities is computable exactly in $`(L+1)^{O(1)}2^{O(\mathfrak f(\beta(U)))}`$ bit time and polynomial workspace:
>
> **1\.** any specified amplitude $`\langle y\rvertU\lvert x\rangle`$;
>
> **2\.** any specified marginal $`p(z_A)=\Pr[Y|_A=z_A]`$ for a subset $`A`$ of the output qubits;
>
> **3\.** a conditional marginal given a specified positive-probability event that fixes values on a subset of output bits; a zero conditioning probability is detected exactly.
>
> For an integer accuracy parameter $`p\ge1`$, put $`\epsilon=2^{-p}`$. There is also a fair-coin sampler within total variation $`\epsilon`$ of the output law, or of such a conditional output law, with worst-case time
>
> ```math
> (L+\log(1/\epsilon)+1)^{O(1)}
>  2^{O(\mathfrak f(\beta(U)))}
> ```
>
> and workspace polynomial in $`L+\log(1/\epsilon)`$.

**Theorem** (Precision-robust Boolean contraction) · `thm:integer`

> A bounded-degree Boolean tensor network with explicit signed integer tables, $`E`$ edges and binary description length $`L`$ can be contracted exactly in $`(L+1)^{O(1)}2^{O(\mathfrak f(E))}`$ time and polynomial space. The same is true for a bipartite network satisfying the source degree bound, with $`E+\!L`$ in place of $`L`$ if needed.

**Proposition** (Why exact sampling has a different space statement)

> Under the usual sequential fair-coin model, an almost-surely halting sampler with a fixed worst-case work-space bound on a fixed input has rational output probabilities. Consequently an exact sampler for all Clifford+$`T`$ output laws cannot have a worst-case polynomial workspace bound.

Stated in the paper but not proved there:

**Proposition** (Imported contraction interface) · `prop:source`

> Fix positive constants $`C,A,b`$. A bipartite Boolean tensor network with at most $`Cs`$ edges, maximum degree at most $`\lceil s^{9/10}\rceil`$ and polynomially many vertices can be contracted over
>
> ```math
> \mathcal B_{P_0,\ell}
>    =(\mathbb Z/2^{P_0}\mathbb Z)[V]/(V^\ell)
> ```
>
> in time $`(s+\mathcal L)^{O(1)}2^{O(s/\sqrt{\log s})}`$ and $`(s+\mathcal L)^{O(1)}`$ space, provided $`P_0,\ell\le Cs`$. Here $`\mathcal L`$ is the description length, and entry evaluation is allowed time $`(s+\mathcal L)^b2^{A s^{9/10}}`$ and polynomial space.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 2 definitions, 5 lemmas, 1 remark.</sub>

### local_inference_hardness_2026-11-30

**Exact local inference near the uniform assignment model — A single matching probability remains algebraically hard under symmetry, double stochasticity, and a fixed uniform diagonal** — [`paper.tex`](packages/theoretical-computer-science/local_inference_hardness_2026-11-30/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/local_inference_hardness_2026-11-30/README.md).

**Theorem** (Local scalar inference lower bound) · `thm:main`

> Assume \[eq:premise\]. There are constants $`c_*\gt 0`$ and $`N_*\gt 0`$ such that, for every $`N\geq N_*`$ and every nonempty relatively open set $`\mathcal O\subset\mathcal S_N^+`$, any rational arithmetic circuit defined on $`\mathcal O`$ and equal there to $`\mu_{12}`$ has size at least
>
> ```math
> \exp\!\left(c_*\,\frac{(\log N)^2}{(\log\log N)^2}\right).
> ```
>
> The same lower bound holds for the worst-case depth of any bounded-depth exact arithmetic computation tree correct on $`\mathcal O`$.

**Corollary** (An arbitrarily small neighborhood is enough) · `cor:arbitrary`

> Let $`(\delta_N)`$ be any sequence with $`0\lt \delta_N\lt 1`$. The lower bound \[eq:main-bound\] holds for exact computation of $`\mu_{12}`$ on $`\mathcal S_N(\delta_N)`$, with the same $`c_*`$ and $`N_*`$. No lower bound on the rate at which $`\delta_N`$ tends to zero is needed.

*Proof uses an imported input. Follows from thm:main and imported permanent circuit lower bound (premise P); "no lower bound on rate of delta\_N needed".*

**Theorem** (The finite response already contains the obstruction) · `thm:jet`

> Let $`J_N`$ be the total-degree-$`(N-1)`$ Taylor polynomial at $`H=0`$ of $`H\mapsto\mu_{12}(U_N+H)`$, restricted to $`\mathcal T_N`$. Under the degree-component border lower bound stated in \[oai\], both the exact arithmetic circuit size and the ordinary border arithmetic circuit size of $`J_N`$ satisfy \[eq:main-bound\], after possibly changing $`c_*`$ and $`N_*`$. A fixed rational linear coordinate chart for $`\mathcal T_N`$ may be used to regard $`J_N`$ as an ordinary polynomial.

*Proof uses an imported input. Uses degree-component border lower bound imported from [oai]; reduction proved.*

**Theorem** (Restriction-preserving permanent reduction) · `thm:transfer`

> There is an absolute constant $`K`$ with the following property. Let $`N\geq6`$, let
>
> ```math
> n=\lfloor N/2\rfloor-2,\qquad m=n+2,\qquad M=2m\in\lbrace N,N-1\rbrace ,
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

> Let $`A`$ be any positive $`N\times N`$ matrix with $`|Na_{ij}-1|\leq\delta\lt 1`$, and put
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

### local_probabilities_and_rational_rank

**Local optical probabilities require superpolynomial smooth and algebraic computation** — [`optics/local_optical_probability.tex`](packages/theoretical-computer-science/local_probabilities_and_rational_rank/optics/local_optical_probability.tex)

**Undecidable Rational Orthogonal Rank with Complete Local Realizability** — [`orthogonality/rational_orthogonal_rank.tex`](packages/theoretical-computer-science/local_probabilities_and_rational_rank/orthogonality/rational_orthogonal_rank.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/local_probabilities_and_rational_rank/README.txt).

#### `optics/local_optical_probability.tex`

**Theorem** (Smooth probability-estimation lower bound) · `thm:main`

> Assume that for some $`c\gt 0`$ and all sufficiently large $`n`$, every real arithmetic circuit for $`\mathop{\mathrm{per}}_n`$ has more than $`n^{c(\log_2 n)^{1/3}}`$ gates, with constants and inputs counted. For every fixed $`r`$, any regular smooth estimator satisfying \[eq:success\] obeys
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

> Assume also the border permanent lower bound in the source repository. Consider a jointly measurable randomized finite arithmetic computation tree with a common finite indexing of paths, using scalar $`+,-,\times,/`$, arbitrary real constants, and comparisons, of bounded worst-case cost $`s`$. Divisions must be valid on an executed successful path. Paths can have poles at the identity and elsewhere. If \[eq:success\] holds, then
>
> ```math
> s\ge n^{\Omega((\log n)^{1/3})}.
> ```
>
> For success probability bounded below by a positive absolute constant, the same asymptotic lower bound holds for the maximum, over inputs, of the expected running time.

*Proof uses an imported input. The source border lower bound now proves Theorem rational: imported border lower bound plus Burgisser factor bound.*

**Proposition** · `prop:jets`

> The polynomials $`H_{\omega,j}`$ obey \[eq:jetprob\] with $`a=4^na_n`$, $`b=4^nb_n`$, and $`\delta=\delta_n`$.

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

#### `orthogonality/rational_orthogonal_rank.tex`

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

> For every graph produced in Theorem \[thm:main\],
>
> ```math
> \mathop{\mathrm{mr}}_{\mathbb Q}(H_f)=\mathop{\mathrm{mr}}_{\mathbb Q}^+(H_f)=\mathop{\mathrm{forank}}_{\mathbb Q}(G_f)\in\lbrace 3,4\rbrace .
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

### logarithmic_girth_hardcore_circuits

**Arithmetic hardness with fast numerical evaluation on logarithmic-girth cubic bipartite graphs — A transfer theorem for the multivariate independence polynomial** — [`paper.tex`](packages/theoretical-computer-science/logarithmic_girth_hardcore_circuits/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/logarithmic_girth_hardcore_circuits/README.md).

**Theorem** (High-girth hardness and evaluation) · `thm:main`

> There is a deterministic polynomial-time construction, on input $`n\ge2`$ (time polynomial in $`n`$, not its binary length), of a connected simple 3-regular bipartite graph $`G_n`$ and a projection $`\pi_n`$ with the following properties. Write $`N=N_n=|V(G_n)|`$.
>
> **(i)** $`n^2\le N\le n^{O(1)}`$ and $`\mathop{\mathrm{girth}}(G_n)\ge c_0\log N`$ for an absolute $`c_0\gt 0`$ for all sufficiently large $`n`$.
>
> **(ii)** $`\pi_n(Z_{G_n})=\mathrm{HC}_n`$ as a polynomial identity over $`\mathbb Z`$, where $`\mathrm{HC}_n`$ is the directed Hamiltonian-cycle polynomial. The only scalar substitutions needed are $`0,1,-1,-2`$. The family and projection do not depend on the characteristic.
>
> **(iii)** Under the November 24 OpenAI lower bound \[oa-lb\], there is an absolute $`c_1\gt 0`$ such that for every characteristic $`p`$ and every sufficiently large $`n`$ (threshold depending only on $`p`$), exact and ordinary border circuit size over every field of characteristic $`p`$ are at least
>
> ```math
> \exp\left(c_1\frac{(\log N)^2}{(\log\log N)^2}\right).
> ```
>
> Under the independently claimed Anthropic bound \[anth-lb\] alone, exact and formal Laurent-series border size are at least $`\exp(\Omega((\log N)^{4/3}))`$.
>
> **(iv)** Under the sparse counting-SAT time bound \[anth-eth,oa-eth\], evaluation at arbitrary elements of any fixed finite commutative ring $`R`$ takes deterministic time $`2^{O_R(N/\sqrt{\log N})}N^{O_R(1)}`$. With the polynomial-space manuscript bound in \[oa-eth\], the same time bound is possible in polynomial space. For rational activities with signed numerators and positive denominators of at most $`B`$ bits each, the exact answer can be computed in time
>
> ```math
> (N(B+1))^{O(1)}2^{O\left(N(B+1)/\sqrt{\log(2+N(B+1))}\right)}
> ```
>
> and polynomial space under the same source assumption. In particular, $`B=o(\sqrt{\log N})`$ gives $`2^{o(N)}`$ time. These evaluation algorithms apply to all graphs of bounded maximum degree, not just the constructed family.
>
> **(v)** Without these imported results, there is a deterministic relative approximation scheme running in fully polynomial time for rational activities $`x_v\in[0,1]`$. Moreover, for $`0\lt \eta\lt 1`$ there is a uniformly constructible division-free rational-coefficient circuit of size $`(N/\eta)^{O(1)}`$ whose polynomial $`P_{G_n,\eta}`$ satisfies, simultaneously for all real $`x\in[0,1]^N`$,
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

### model_checking_tropical_shapley_apsp_2026-12-01

**Model checking, max-plus systems, Shapley games and shortest paths below $`n^{5/2}`$ — Consequences of catalogued algorithmic theorems from three sources** — [`paper.tex`](packages/theoretical-computer-science/model_checking_tropical_shapley_apsp_2026-12-01/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/model_checking_tropical_shapley_apsp_2026-12-01/README.md).

**Theorem** · `thm:mu`

> Assume Input \[in:games\]. Given a finite Kripke structure $`K=(S,R,\lambda)`$ and a closed $`\mu`$\-calculus formula $`\varphi`$, the set $`[\![\varphi]\!]_K`$ is computed in time polynomial in $`(|S|+|R|)\,|\varphi|`$. The bound does not depend on the alternation depth of $`\varphi`$. Consequently the model-checking problem for the modal $`\mu`$\-calculus is $`\mathsf P`$\-complete.

**Corollary** · `cor:bes`

> Assume Input \[in:games\].
>
> **(i)** The solution of a Boolean equation system with $`N`$ variables and right-hand sides of total size $`L`$, with arbitrarily many alternating blocks of least and greatest fixed points, is computed in time polynomial in $`N+L`$.
>
> **(ii)** Emptiness of a nondeterministic parity tree automaton with state set $`Q`$ and transition relation $`\Delta\subseteq Q\times\Sigma\times Q^d`$ is decided in time polynomial in $`|Q|+d\,|\Delta|`$, independently of the number of priorities.

**Theorem** · `thm:trop`

> Let $`A,B\in\mathbb R_{\max}^{m\times n}`$, with no row of $`A`$ identically $`-\infty`$.
>
> **(a)** System \[eq:sys\] has a solution $`x\in\mathbb R_{\max}^n`$ with $`x_j\ne-\infty`$ if and only if $`\nu(\mathsf{c}_j)\ge0`$. In particular it has a finite solution $`x\in\mathbb R^n`$ if and only if $`\nu\ge0`$ at every state.
>
> **(b)** Let $`\sigma`$ be an optimal Max policy and $`W=\lbrace u:\nu(u)\ge0\rbrace`$. Then $`G_\sigma`$ maps $`W`$ into $`W`$, has no cycle of negative reward inside $`W`$, and
>
> ```math
> x_j=\begin{cases}p(\mathsf{c}_j)&\mathsf{c}_j\in W,\\-\infty&\mathsf{c}_j\notin W,\end{cases}
> \qquad
> p(u)=\min\lbrace \text{reward of a finite walk of }G_\sigma\text{ from }u\rbrace ,
> ```
>
> is a solution of \[eq:sys\] whose support is the largest possible. Here the empty walk has reward $`0`$. If the finite entries of $`A,B`$ are integers, so are the finite $`x_j`$, and $`-(n+m-1)w\le x_j\le0`$ where $`w`$ bounds the magnitudes of the finite entries.
>
> **(c)** Assume Input \[in:games\]. Then the set $`\lbrace j:\nu(\mathsf{c}_j)\ge0\rbrace`$ and the solution of (b) are computed with a number of arithmetic operations and comparisons polynomial in $`m+n`$, for arbitrary real finite entries, and in polynomial bit time on rational input.

**Corollary** · `cor:maxatom`

> Assume Input \[in:games\]. The following are decided, and solved when solvable, in strongly polynomial time and in polynomial bit time on rational input.
>
> **(i)** The max-atom problem \[BNR10\]: satisfiability over $`\mathbb Z`$ of a conjunction of atoms $`\max(x_{j_1}+c_1,\dots,x_{j_l}+c_l)\ge x_j`$.
>
> **(ii)** Feasibility of AND/OR precedence constraints with arbitrary time lags \[MSS04\]: start times $`S\in\mathbb R^n`$ with $`S_j\ge\min_{i\in X}(S_i+d_{X,i,j})`$ for each waiting condition $`(X,j)`$, where the $`d_{X,i,j}`$ are reals of either sign.

**Proposition** (Tropical linear-fractional programming) · `prop:tlfp`

> Assume Input \[in:games\]. Let $`A,B\in(\mathbb Z\cup\lbrace -\infty\rbrace )^{m\times n}`$ and $`c,d\in(\mathbb Z\cup\lbrace -\infty\rbrace )^n`$, neither identically $`-\infty`$, with finite entries of magnitude at most $`w`$. Let
>
> ```math
> \Lambda=\bigl\lbrace \lambda\in\mathbb R:\ \exists x\in\mathbb R^n,\ A\otimes x\le B\otimes x,\
> \textstyle\max_j(c_j+x_j)\le\lambda+\max_j(d_j+x_j)\bigr\rbrace .
> ```
>
> Then $`\Lambda`$ is empty, or all of $`\mathbb R`$, or $`[\lambda^*,\infty)`$ with $`\lambda^*\in\mathbb Z`$ and $`|\lambda^*|\le(n+m+1)w`$. Which case holds, the value $`\lambda^*=\min_x\bigl(\max_j(c_j+x_j)-\max_j(d_j+x_j)\bigr)`$ and a minimizer are found in time polynomial in $`m`$, $`n`$ and $`\log w`$.

**Theorem** · `thm:shapley`

> Assume Input \[in:contr\]. Given a concurrent discounted game with rational data in binary, including $`\beta`$, and an integer $`k\ge0`$, a vector $`\hat v\in\mathbb Q^S`$ with $`\|\hat v-v^*\|_\infty\le2^{-k}`$ is computed in time polynomial in the bit size of the game and in $`k`$.

**Proposition** · `prop:strat`

> Let $`\|\hat v-v^*\|_\infty\le\varepsilon'`$ and let $`\sigma_s`$ be an optimal strategy of Max in the matrix game $`M_s(\hat v)`$ for each $`s`$. Then the stationary strategy $`\sigma`$ guarantees Max at least $`v^*_s-2\varepsilon'/(1-\beta)`$ from every state $`s`$, and symmetrically for Min. Hence, under Input \[in:contr\], $`\varepsilon`$\-optimal stationary strategies are computed in time polynomial in the input size and $`\log(1/\varepsilon)`$.

**Corollary** (Rectangular robust Markov decision processes) · `cor:robust`

> Assume Input \[in:contr\]. Consider a discounted Markov decision process with states $`S`$, actions $`\mathcal A_s`$, rational rewards $`r(s,a)`$, rational discount $`\beta\lt 1`$, and for each $`(s,a)`$ a nonempty polytope $`P_{s,a}=\lbrace q\in\mathbb R^S:q\ge0,\ \sum q=1,\ H_{s,a}q\le h_{s,a}\rbrace`$ of admissible transition laws with rational data. Its robust value, the fixed point of
>
> ```math
> T(v)_s=\max_{a\in\mathcal A_s}\ \min_{q\in P_{s,a}}\bigl(r(s,a)+\beta\,q\cdot v\bigr),
> ```
>
> is computed exactly in time polynomial in the binary input size.

**Proposition** · `prop:mu`

> Assume Input \[in:rect\]. For $`0\le t\le3/4`$ the equation $`\omega(1,\mu,1)=1+2\mu-t`$ has exactly one solution $`\mu\in(0,1]`$, namely
>
> ```math
> \mu(t)=\frac{t+\sqrt{1+t^2}}2 .
> ```
>
> In particular $`\mu(0)=1/2`$ and $`\mu(3/4)=1`$.

**Theorem** · `thm:apsp`

> Assume Inputs \[in:rect\] and \[in:thin\](b). There is $`\varepsilon\gt 0`$ such that, for every fixed $`c`$, all-pairs shortest paths on a directed $`n`$\-vertex graph with integer edge weights of magnitude at most $`(\log n)^c`$ and no negative cycle are computed deterministically in $`O(n^{5/2-\varepsilon})`$ time. In particular this holds for unweighted directed graphs.

**Theorem** · `thm:conv`

> Assume Input \[in:thin\](a). For every fixed $`\nu`$, the $`(\min,+)`$\-convolution of two integer sequences of length $`n`$ with entries of magnitude at most $`n^\nu`$ is computed deterministically in
>
> ```math
> \widetilde O\bigl(n^{2-0.00175/6}\bigr)\le O\bigl(n^{1.99971}\bigr)
> ```
>
> time. The same bound holds for $`(\max,+)`$\-convolution.

**Corollary** · `cor:knap`

> Assume Input \[in:thin\](a). Unbounded knapsack with $`n`$ items, capacity $`t`$ and values at most $`t^{\nu}`$, for fixed $`\nu`$, is solved deterministically in $`\widetilde O\bigl(n+t^{2-0.00175/6}\bigr)`$ time.

Stated in the paper but not proved there:

**Theorem** (Emerson–Jutla; Stirling) · `thm:fund`

> For every state $`s`$: $`s\in[\![\varphi]\!]_K`$ if and only if Verifier wins $`G(K,\varphi)`$ from $`(s,\varphi)`$.

*Not proved in the paper. Cited as the classical Emerson-Jutla/Stirling theorem with references; text only says what its proof uses and gives no argument.*

<sub>Also in `paper.tex`, not listed: 2 definitions, 4 inputs, 4 lemmas, 4 remarks.</sub>

### near_identity_permanent

**Permanent Hardness Arbitrarily Close to the Identity — A precision separation on positive definite, symmetric, constant-diagonal stochastic matrices** — [`paper.tex`](packages/theoretical-computer-science/near_identity_permanent/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/near_identity_permanent/README.md).

**Theorem** (Near-identity hardness) · `thm:main`

> For every $`N\ge6`$, set $`n=\lfloor(N-4)/2\rfloor`$. There is an explicitly given affine map $`B_{N,r}(X,t)`$ of $`n^2+1`$ real variables, mapping $`[-1,1]^{n^2+1}`$ into $`\mathcal S_{N,r}`$, with the following properties.
>
> **1\.** Every $`B\in\mathcal S_{N,r}`$ has $`\mathop{\mathrm{spec}}(B)\subset[1-2r,1]`$, $`\|B-I\|_2\le2r`$, $`\kappa_2(B)\le(1-2r)^{-1}`$, and
>
> ```math
> 0\le \mathop{\mathrm{per}}(B)-(1-r)^N\le18r^2(1-r)^N.
> ```
>
> **2\.** Assuming \[oa, Theorem 1.1\], there are absolute $`c\gt 0,N_0`$ such that for all $`N\ge N_0`$ and all $`r\in(0,1/8]`$, every exact real arithmetic circuit for the permanent on $`\mathcal S_{N,r}`$ has size at least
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

> Under \[eq:input\], no polynomial-order affine-linear determinant represents $`F`$ exactly or approaches $`F`$ coefficientwise. In either case the required order is at least of the form \[eq:lb\], with a possibly smaller constant $`c`$.

**Corollary** (Exact adaptive arithmetic) · `cor:adaptive`

> Assume \[eq:input\]. The same type of lower bound holds on the parameter cube for worst-case operation count of exact real arithmetic decision programs with $`+,-,\times,/`$ and three-way comparisons, even with arbitrary real constants. This also holds for randomized programs with a uniform worst-case operation budget and positive probability of exact success on a set of inputs of positive measure, provided the seed is independent of the input and the events are measurable.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### normalization_query_phase_diagram_2026-12-01

**Optimal query exponents for log-concave normalization — A product sampling reduction and a curvature–accuracy phase diagram** — [`normalization_complexity.tex`](packages/theoretical-computer-science/normalization_query_phase_diagram_2026-12-01/normalization_complexity.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/normalization_query_phase_diagram_2026-12-01/README.txt).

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

### pit-from-permanent-hardness

**Deterministic identity testing in time $`2^{n^{o(1)}}`$ for arithmetic circuits and for the closure of $`\mathsf{VP}`$** — [`paper/paper.tex`](packages/theoretical-computer-science/pit-from-permanent-hardness/paper/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/pit-from-permanent-hardness/README.md).

**Theorem** (main theorem; uses Input \[in:B\]) · `t:main`

> There are constants $`C\gt 0`$ and $`N_0`$ and a deterministic algorithm that, given $`N\ge N_0`$ in unary, outputs in time $`\exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)`$ a set $`\mathcal{H}_N\subseteq\mathbb{Z}^N`$ with the following property: for every field $`F`$ of characteristic zero, $`\mathcal{H}_N`$ is a hitting set for $`\mathcal{C}_F(N,N,N)`$. In particular $`|\mathcal{H}_N|\le \exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)=2^{N^{o(1)}}`$.

**Theorem** (uses only the Lean-checked Input \[in:A\]) · `t:mainA`

> The statement of Theorem \[t:main\] holds with $`\exp\exp\bigl(C(\ln N)^{3/4}\bigr)`$ in place of $`\exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)`$.

**Theorem** (hardness to hitting sets) · `t:general`

> Let $`F`$ be a field of characteristic zero, and let $`m\ge 2`$ and $`N\ge 2`$ be integers with
>
> ```math
> \underline{L}_F(\mathrm{PERM}_m) \gt  (m+1)^4 N^9 .
> ```
>
> Then for all $`n,s,d\le N`$ the set $`G_{m,n}\bigl(\lbrace 0,1,\dots,d\rbrace ^{U}\bigr)\subseteq\mathbb{Z}^n`$, where $`|U|\lt 2m^4`$, is a hitting set for $`\mathcal{C}_F(n,s,d)`$. It has at most $`(d+1)^{2m^4}`$ points, and their coordinates are nonnegative integers below $`m!\,d^m+1`$.

**Theorem** (conditional; uses Input \[in:C\]) · `t:ports`

> Suppose that characteristic zero admits ports. Then there are constants $`C`$ and $`N_0`$ such that the statement of Theorem \[t:main\] holds with $`\exp\bigl((\ln N)^{C}\bigr)`$ in place of $`\exp\exp\bigl(C\sqrt{\ln N}\,\ln\ln N\bigr)`$; that is, $`\mathcal{C}_F(N,N,N)`$ has explicit hitting sets of quasi-polynomial size.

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

### quantile_product_research

**A Truly Subcubic Index for Exact Weighted Quantiles of Pairwise Matrix Sums** — [`quantile_product.tex`](packages/theoretical-computer-science/quantile_product_research/quantile_product.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/quantile_product_research/README.md).

**Theorem** (Index for weighted sum distributions) · `thm:main`

> Under the selected-entry data-structure premise in Section \[sec:premise\], set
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

### quantum_energy_density_2026-12-01

**Subexponential approximation of quantum energy density from exact counting — Arbitrary bounded-degree interactions, vanishing density error, and explicit positive tensor states** — [`quantum_energy_density.tex`](packages/theoretical-computer-science/quantum_energy_density_2026-12-01/quantum_energy_density.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/quantum_energy_density_2026-12-01/README.txt).

**Theorem** (Ground-energy density and a variational state) · `thm:ground`

> Accept the source counting theorem stated in Section \[sec:four-counts\]. For every fixed $`k,D,p\ge1`$ there is a deterministic classical algorithm which, on an input as above and rational $`0\lt \varepsilon\le1`$, returns rational numbers $`L,U`$ and a finite positive tensor-state description $`\sigma`$ such that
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

> For every fixed $`0\lt a\lt 1/2`$, the interval width in \[eq:ground-output\] can be at most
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

> Under the same source assumption, for every fixed $`k,D,p`$ and rational $`\beta\gt 0`$, $`0\lt \varepsilon\le1`$, a deterministic algorithm returns a certified rational interval for $`F_H(\beta)`$ of width at most $`\varepsilon n`$. Its time has the form \[eq:ground-runtime\], with the exponential parameter replaced by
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
> Their construction takes time polynomial in the input length and $`S`$. Consequently, under \[eq:source-count\], $`Z`$ is computed exactly in deterministic time
>
> ```math
> \mathop{\mathrm{poly}}(L+S+1)\,
>  2^{O_k(S/\sqrt{\log(2+S)})}.
> ```
>
> For bounded-arity circuits, $`w=O_k(G+n)`$, where $`n`$ is the number of qubits. Identity wires may be suppressed, so this estimate includes circuits with many idle qubits.

<sub>Also in `quantum_energy_density.tex`, not listed: 1 definition, 3 lemmas.</sub>

### quota_factor_research

**Approximate Counting of Optimal Quota-Constrained Graph Factors — A multiplicity-normalized matching reduction and a two-partition hardness boundary** — [`quota_factors.tex`](packages/theoretical-computer-science/quota_factor_research/quota_factors.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/quota_factor_research/README.md).

**Theorem** (Counting, optimization, and sampling) · `thm:main`

> Assume the unweighted general-graph perfect-matching FPRAS of \[OAI113\]. There are uniform randomized algorithms with the following properties.
>
> **1\.** For $`Z`$ or $`Z_*`$, given rational $`0\lt \varepsilon,\delta\lt 1`$, the output is a nonnegative rational $`\widehat Z`$ (respectively $`\widehat Z_*`$) with relative error at most $`\varepsilon`$ with probability at least $`1-\delta`$. On an empty family every execution returns zero. Every execution uses time polynomial in the total binary input length, $`\varepsilon^{-1}`$, and $`\log(\delta^{-1})`$.
>
> **2\.** On a nonempty family, given rational $`0\lt \tau\lt 1`$, a sampler always produces a feasible $`F`$ and has total-variation distance at most $`\tau`$ from $`W(F)/Z`$. The analogous sampler always produces a minimum-cost feasible $`F`$ and approximates $`W(F)/Z_*`$ on the minimizers. Every execution uses time polynomial in the input length and $`\tau^{-1}`$.
>
> **3\.** Feasibility and the minimum cost, with a witness on nonempty inputs, are deterministically computable in polynomial bit time, independently of the imported FPRAS.
>
> All statements remain valid with arbitrary laminar families of exact middle-degree quotas instead of a partition, including an unconstrained remainder. Maximum-cost objectives follow by negation.

**Theorem** (A boundary for overlapping quotas) · `thm:hardness`

> If exact middle-degree quotas may be specified on two partitions of $`V`$ simultaneously, deciding feasibility is NP-complete, even on graphs consisting of disjoint single edges, with $`a_v=0`$, $`w_{v,0}=w_{v,1}=1`$, $`w_{v,2}=0`$, and unit edge activities. Consequently an FPRAS for this generalization would imply $`\mathsf{RP}=\mathsf{NP}`$. This holds even if the FPRAS does not promise zero output on every unsuccessful random tape.

**Theorem** (Optimal weighted perfect-matching FPRAS) · `thm:optpm`

> Under the imported perfect-matching FPRAS, the total activity of the minimum-cost perfect matchings of a finite simple graph with nonnegative rational activities and arbitrary binary-encoded integer costs has an FPRAS. Its running time is polynomial on every random tape in the input length, $`\varepsilon^{-1}`$ and $`\log(\delta^{-1})`$. Here minimum cost is taken over matchings of positive activity. Zero is detected on every execution when no such matching exists.

**Proposition** (Laminar extension) · `prop:laminar`

> The assertions of Theorem \[thm:main\] hold if a laminar family $`\mathcal L`$ of subsets of $`V`$ prescribes exact middle-state counts $`t(S)`$, leaving vertices outside the maximal sets unconstrained.

**Corollary** (Path-and-cycle packings with endpoint quotas) · `cor:paths`

> On an arbitrary finite simple graph, there is an FPRAS and an almost-exact polynomial-time sampler for weighted vertex-disjoint packings of nontrivial paths and cycles with any prescribed exact number of path components and, more generally, exact endpoint counts on arbitrary disjoint vertex groups or a laminar family. Vertices may be required to be absent, used as endpoints, or used as degree-two vertices. Arbitrary nonnegative rational edge and vertex-state activities and binary costs are allowed, including restriction to optimal packings.

<sub>Also in `quota_factors.tex`, not listed: 6 lemmas, 1 remark.</sub>

### rank_interaction_counting

**Subexponential exact partition functions for low-rank interaction systems** — [`main.tex`](packages/theoretical-computer-science/rank_interaction_counting/main.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/rank_interaction_counting/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Anthropic clique contraction, assumed) `thm:clique`; Theorem (OpenAI Boolean contraction, assumed) `thm:bool`.

**Theorem** (Rank-sensitive exact counting) · `thm:main`

> Assume the uniform clique-contraction theorem in Section \[sec:upstream\]. One deterministic algorithm computes \[eq:Z\], for every instance as above, in bit time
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

> Assume OpenAI's Boolean contraction theorem (Section \[sec:upstream\]). For integer weights, the residue $`Z(G)\bmod 2^P`$ can be computed with polynomial working space and bit time
>
> ```math
> (L+P)^{O(1)}2^{O(\Phi(\max\lbrace s,P,2\rbrace )+B)}.
> ```
>
> Here $`P\ge1`$ is the number of output bits, and $`s,B`$ have the meaning above. In particular, if $`P=O(1+s)`$, the exponential part is as in \[eq:time\]. For integer instances with a certified magnitude bound $`|Z|\lt 2^{P-1}`$ and $`P=O(1+s)`$, this is also an exact, polynomial-space algorithm. For rational instances the same applies to the integer numerator after clearing the input denominators. We do not assert polynomial space for the general exact bound in Theorem \[thm:main\].

**Proposition** (Exact sampling and marginals) · `prop:pin`

> For a nonnegative rational instance with positive partition function, an exact sample from the associated distribution and all core single-site marginal probabilities can be obtained with exponential factor $`2^{O(\Phi(s)+B)}`$ and polynomial dependence on $`L`$. Sampling has the stated expected bit-time guarantee, with independent fair random bits; core marginals are deterministic. All original single-site marginals can be computed deterministically within the structural bound \[eq:cycle\], or within \[eq:sparse\] under that corollary's hypotheses.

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

### rational_team_games

**Undecidable Rational Symmetric Equilibria in Four-Player Team Games — Full support, near-uniformity, explicit real equilibria, and fractal rational loci** — [`paper.tex`](packages/theoretical-computer-science/rational_team_games/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/rational_team_games/README.md).

**Theorem** (Interior rational-equilibrium universality) · `thm:main`

> Given any nonempty list $`q_1,\ldots,q_s\in\mathbb Z[Y_1,\ldots,Y_n]`$ of degree at most two ($`n\ge1`$), and rational tolerances $`0\lt \epsilon\le1`$, $`0\lt \eta\le1/4`$, there is a polynomial-time transformation (for the explicit quadratic-list encoding) to a four-player anonymous team game $`A`$ with rational payoffs, satisfying all of the following.
>
> **1\.** Every tensor entry belongs to $`[1/2-\eta,1/2+\eta]`$.
>
> **2\.** Every real symmetric Nash equilibrium $`p`$ has full support and satisfies
>
> ```math
> \max_{1\le i\le N}\lvert Np_i-1\rvert\lt \epsilon.
> ```
>
> **3\.** An explicit symmetric equilibrium $`p^*`$ over $`\mathbb Q(\sqrt2)`$, depending only on the dimensions and tolerance $`\epsilon`$ (not on the input coefficients), is supplied. The maximum expected common payoff on symmetric profiles is $`1/2`$, attained at $`p^*`$.
>
> **4\.** There is an effective rational decoding map from $`\mathcal E_\mathbb Q(A)`$ onto the common rational zero set of the $`q_j`$. Every nonempty fiber is infinite. In particular, $`\mathcal E_\mathbb Q(A)\ne\varnothing`$ if and only if the input quadratic system has a rational solution.
>
> **5\.** The rational symmetric equilibria are exactly the rational symmetric profiles of common expected payoff $`1/2`$.
>
> One can take $`N=n+10+2(s+3)+1`$ actions. The construction is unconditional; the undecidability conclusion below uses the indicated arithmetic input.

**Corollary** (Undecidability and height) · `cor:dec`

> Accept OpenAI family 004 as catalogued in ProveIt \[h10\]. For any fixed rational $`\epsilon,\eta`$ in the above ranges, the exact rational symmetric Nash equilibrium existence problem is undecidable, even under all the promises of Theorem \[thm:main\], and even when the real equilibrium $`p^*`$ is provided as part of the instance. Accepting the same source's degree refinement, it has Turing degree $`0'`$ in the promise-oracle sense. No total computable function of the length of an explicit game description bounds the least common denominator of a rational symmetric equilibrium on soluble instances of the constructed family.

**Theorem** (Marked equilibrium universality) · `thm:marked`

> Let $`S\subseteq\mathbb Q^\ell\cap\lbrace y:\lVert y\rVert\le 1/4\rbrace`$ be Diophantine over $`\mathbb Q`$, given by an existential polynomial presentation and with the stated boundedness promise. There is an effective four-player game with the same support, near-uniformity, payoff and real-witness promises of Theorem \[thm:main\], and designated action indices $`J=(j_1,\ldots,j_\ell)`$ and a rational $`r\gt 0`$, such that
>
> ```math
> \pi(p)=\frac{(p_{j_1}-1/N,\ldots,p_{j_\ell}-1/N)}r,
>  \qquad
>  \pi(\mathcal E_\mathbb Q(A))=S,
>  \quad \pi(\overline{\mathcal E_\mathbb Q(A)})=\overline S.
> ```
>
> Closures are Euclidean, including the empty set. Every nonempty rational fiber is infinite.

**Corollary** (Noncomputable and fractal equilibrium closure) · `cor:fractal`

> Accept the fractal rational-point closure result of the ProveIt octic package \[octic\], including its additional integer-definability premise. For any fixed rational $`\epsilon,\eta`$ as above there exists a single finite four-player anonymous rational team game satisfying the same promises and having rational symmetric equilibria, whose rational symmetric equilibrium closure has exactly continuum-many connected components. The supremum of one of its action probabilities on the rational symmetric equilibria has Turing degree $`0'`$. Consequently this closure is not a computable compact set in the representation by finite rational Hausdorff nets.

**Proposition** (Strict inward direction away from uniformity) · `prop:radial`

> For every point of the simplex with $`\lVert \xi\rVert\ge\delta`$, the derivative toward its uniform point satisfies $`D\gt 0`$.

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

### reliability_research

**Arithmetic Hardness of Highly Reliable Cubic Networks — Characteristic-free border lower bounds, logarithmic girth, and an exact-counting separation** — [`paper.tex`](packages/theoretical-computer-science/reliability_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/reliability_research/README.md).

**Theorem** (Main lower bound) · `thm:main`

> Under input A there is a uniformly constructible sequence $`G_n`$ of connected simple 3-regular bipartite graphs with $`N_n=|V(G_n)|=n^{O(1)}`$, $`N_n\ge n`$, and girth $`\Omega(\log N_n)`$ such that, for each field $`F`$ and all sufficiently large $`n`$ (threshold may depend on the characteristic),
>
> ```math
> \boxed{\quad L_F(\mathop{\mathrm{Rel}}_{G_n}),\ \underline L_F(\mathop{\mathrm{Rel}}_{G_n})\ \ge\ N_n^{c_0(\log N_n)^{1/3}}\quad}
> ```
>
> for an absolute $`c_0\gt 0`$. Here $`L`$ is division-free circuit size and $`\underline L`$ is the Laurent-series approximation size in input A. The graph sequence is independent of $`F`$. It can be generated in time polynomial in $`n`$ (with a large absolute exponent). The reliability family belongs to $`\mathsf{VNP}`$ over every field.

**Corollary** (Near-certain reliability) · `cor:box`

> Over $`\mathbb R`$, for every nonempty open rectangular box $`B\subset(0,1)^{N_n}`$, the exact circuit lower bound of Theorem \[thm:main\] holds for a circuit required to compute $`\mathop{\mathrm{Rel}}_{G_n}`$ only on $`B`$. For any fixed integer $`s`$ below that theorem's border lower bound, no sequence of size-at-most-$`s`$ real arithmetic circuits converges pointwise to $`\mathop{\mathrm{Rel}}_{G_n}`$ throughout $`B`$. On each compact rectangular subbox $`K\subset B`$ with nonempty interior there is a positive (not explicitly estimated) uniform error gap for such circuits.
>
> In particular, for any $`0\lt \eta\lt 1`$, the conclusions hold on
>
> ```math
> B_\eta=\left(1-\frac{\eta}{N_n},1\right)^{N_n},
> \qquad \mathop{\mathrm{Rel}}_{G_n}(\boldsymbol p)\gt 1-\eta\quad(\boldsymbol p\in B_\eta).
> ```

**Theorem** (Exact profile) · `thm:algorithm`

> Under input B, given $`H`$ and these rational probabilities, all $`M+1`$ coefficients of $`P_H`$ are computable deterministically in
>
> ```math
> \boxed{\quad \mathop{\mathrm{poly}}(N+S)\,2^{O(S/\sqrt{\log(S+2)})}\quad}
> ```
>
> bit operations, with polynomial working space. Here $`N`$ may include the size of the constructed network or its padded topology, if explicitly supplied. With bounded bit-length probabilities the bound is $`\mathop{\mathrm{poly}}(N+M)2^{O(M/\sqrt{\log(M+2)})}`$. The same asymptotic bound up to polynomial factors gives exact success-conditioned sampling, when success has positive probability, using an expected polynomial number of random bits.

<sub>Also in `paper.tex`, not listed: 7 lemmas, 1 remark.</sub>

### sharp_tensor_simulation_research

**A sharp $`\sqrt{2}`$ law for tensor simulation — Optimal shared-label overhead, circuit comparison, and uniform binary witnesses** — [`main.tex`](packages/theoretical-computer-science/sharp_tensor_simulation_research/main.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/sharp_tensor_simulation_research/README.md).

**Theorem** (Sharp capacity sandwich) · `thm:capacity`

> For every $`k\ge2`$, every spectral price system over every field, and every nonnegative local budget vector,
>
> ```math
> \mathcal G(x;w)\ \le\ \mathcal B_H(x;w)\ \le\ \mathcal C_H(x;w)
>        \ \le\ \lambda_k\mathcal G(x;w)
>        \ \le\ \lambda_k\mathcal B_H(x;w).
> ```
>
> The coefficient $`\lambda_k`$ is sharp for both structured capacities. For placements on a Euclidean flat of dimension $`d\ge1`$, replace it by $`\lambda_{\min\lbrace k,d+1\rbrace }`$; this bound is also sharp.

**Proposition** (Regular-simplex capacities) · `prop:simplex`

> For $`k\ge2`$, take the vertices of a regular $`(k-1)`$\-simplex of side length one,
>
> ```math
> x_i=\frac{1}{\sqrt2}
>        \left(e_i-\frac1k\mathbf1\right)\in\mathbb R^k,
>                     \qquad 1\le i\le k,
> ```
>
> and give every party unit budget. Then
>
> ```math
> C_k:=\mathcal C_H(x;\mathbf1)=\sqrt{\frac{k(k-1)}2},
>  \qquad
>  G_k:=\mathcal G(x;\mathbf1)=\mathcal B_H(x;\mathbf1)=:B_k=\frac{k}{2}.
> ```
>
> Consequently $`C_k/G_k=C_k/B_k=\lambda_k`$. If $`Z_1,\ldots,Z_k`$ are independent standard normal variables, the price of the common binary label on all parties is
>
> ```math
> W_k=\sqrt\pi\,
>                        \mathbb E\max_{1\le i\le k}Z_i.
> ```

**Theorem** (Sharp universal synthesis law) · `thm:synthesis`

> Over every field $`\mathbb F`$ and for every integer $`k\geq2`$,
>
> ```math
> \boxed{\ \beta_k^{\mathrm G}(\mathbb F)
>        =\beta_k^{\mathrm H}(\mathbb F)
>        =\lambda_k=\sqrt{\frac{2(k-1)}k}\ }.
> ```
>
> Every individual tensor has a graph synthesis satisfying \[eq:synthesis-budget\] with $`c=\lambda_k`$ itself. For every $`c\lt \lambda_k`$, some fixed finite tensor has no rate-$`c`$ synthesis even with arbitrary shared-label resources. The lower obstruction remains valid for geometric border synthesis over an algebraic closure. The equality concerns the worst-case supremum; it does not assert that a finite tensor attains that supremum.

**Theorem** (Spectral formula for synthesis rates) · `thm:rate-formula`

> For every nonzero tensor $`T`$ of local dimensions at most $`n\geq2`$,
>
> ```math
> \begin{aligned}
> \beta_{\mathrm G}(T;n)
>    &=\max_F\frac{\log_2 F(T)}
>                       {(\log_2 n)\mathcal G_F(\mathbf1)},
>                          \\
>  \beta_{\mathrm H}(T;n)
>    &=\max_F\frac{\log_2 F(T)}
>                       {(\log_2 n)\mathcal B_F(\mathbf1)}.
> \end{aligned}
> ```
>
> The maxima range over the normalized spectrum over $`\mathbb F`$. The same formulas hold if geometric border sums are permitted, and both rates are unchanged by extending the ground field and extending $`T`$ by scalars.

**Theorem** (A fixed tensor with a persistent sum obstruction) · `thm:obstruction`

> Fix $`k\geq3`$, a field $`\mathbb F`$, $`0\leq c\lt \lambda_k`$, and $`\epsilon\gt 0`$. There exist $`n\geq2`$ and a fixed nonzero tensor $`T`$ of local dimensions at most $`n`$ such that any identities for its powers as sums of $`J_N`$ local images of shared-label resources with per-party source dimensions at most $`n^{cN+o(N)}`$ satisfy
>
> ```math
> \liminf_{N\to\infty}\frac{\log_n J_N}{N}
>        \geq\frac{C_k-cB_k}{W_k}-\epsilon.
> ```
>
> The same assertion holds for geometric border sums. The tensor may be chosen from the explicit binary family in Theorem \[thm:universal-profile\].

**Theorem** (Improved graph-to-general circuit comparison) · `thm:circuit-comparison`

> For every field $`\mathbb F`$ and every integer $`k\geq2`$,
>
> ```math
> \gamma_k^{\mathrm G}(\mathbb F)
>    \leq\gamma_k(\mathbb F)
>    \leq\sqrt{\frac{2(k-1)}{k}}\,
>               \gamma_k^{\mathrm G}(\mathbb F).
> ```
>
> The upper coefficient improves the coefficient $`2(k-1)/k`$ in Zhou's Theorem 6.13 \[Zhou\]. We do not assert that the improved coefficient is optimal for circuit exponents.

**Theorem** (Uniform binary realization of the median profile) · `thm:universal-profile`

> Fix $`k\geq2`$. There is an explicit sequence $`U_n^{(k)}`$ of nonzero zero-one integer tensors with $`k`$ local dimensions at most $`2^n`$ such that, for every $`\eta\gt 0`$, there is $`n_0=n_0(k,\eta)`$ for which
>
> ```math
> 0\leq M_k(x)-\frac{H(U_n^{(k)};x)}{n}\leq\eta D(x)
>  \qquad(n\geq n_0).
> ```
>
> The same $`n_0`$ works for every field, every real Hilbert space, every compatible Euclidean price system $`H`$ over that field, and every placement $`x`$. The integer entries are interpreted in the chosen field. No effective bound for $`n_0(k,\eta)`$ is asserted.

<sub>Also in `main.tex`, not listed: 1 definition, 6 lemmas, 3 remarks.</sub>

### signed_multicover_research

**Subexponential Exact Counting of Minimal Dominating Sets and Minimal Multicovers — A signed, variable-linear transfer from bounded-width model counting** — [`paper.tex`](packages/theoretical-computer-science/signed_multicover_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/signed_multicover_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported counting theorem, Anthropic \[anthropic\]).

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

**Theorem** (Imported counting theorem, Anthropic \[anthropic\])

> There is one deterministic finite-alphabet counting machine and an absolute constant $`C`$ such that, for every $`k\ge1`$ and every $`k`$\-CNF with $`v\ge4`$ occurring variables and $`c\ge2`$ distinct clauses, its exact number of satisfying assignments is computable within
>
> ```math
> 2^{C\min\lbrace kc/\sqrt{\log c},\ k^2h(v)\rbrace }
> ```
>
> steps, in the encoding of the source statement. In particular we can use the second term alone.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### sparse_lowrank_exact_research

**Subexponential exact permanents and hafnians of sparse-plus-low-rank matrices** — [`main.tex`](packages/theoretical-computer-science/sparse_lowrank_exact_research/main.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/sparse_lowrank_exact_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Clique input theorem, assumed) `thm:input`.

**Theorem** (Hafnian with a sparse correction) · `thm:haf`

> Let $`N`$ be even, $`S\in\mathbb Q^{N\times N}`$ symmetric, $`U\in\mathbb Q^{N\times r}`$, and $`C\in\mathbb Q^{r\times r}`$ symmetric. Put $`A=S+UCU^{\mathsf T}`$, and let $`\beta=b(G_S)`$ for the simple graph $`G_S`$ with edge $`ij`$, $`i\lt j`$, precisely when $`S_{ij}\ne0`$. Under the clique-contraction input theorem in Section \[sec:input\], one uniform deterministic algorithm computes $`\mathop{\mathrm{haf}}(A)`$ exactly in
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

> For $`\beta=O(n)`$ and $`r=o(n)`$, Theorem \[thm:per\] gives time $`L^{O(1)}2^{o(n)}`$. The analogous assertion holds with $`N`$ for hafnians. More generally $`\beta=o(n\sqrt{\log n})`$ and $`r=o(n)`$ suffice. For $`\beta=O(n)`$ and $`r=O(n/(\sqrt{\log n}\log\log n))`$, the permanent bound is $`L^{O(1)}2^{O(n/\sqrt{\log n})}`$.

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

### sparse_lowrank_hamiltonian

**Subexponential exact Hamiltonian-cycle sums for sparse-plus-low-rank matrices** — [`main.tex`](packages/theoretical-computer-science/sparse_lowrank_hamiltonian/main.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/sparse_lowrank_hamiltonian/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Assumed input) `thm:input`.

**Theorem** (Main theorem) · `thm:main`

> Let $`A=S+UV^{\mathsf T}`$, with $`S\in\mathbb Q^{n\times n}`$ and $`U,V\in\mathbb Q^{n\times r}`$ explicitly supplied. Let $`m=|\mathop{\mathrm{supp}} S|`$ and
>
> ```math
> f(m)=\frac{m}{\sqrt{\log(2+m)}},\qquad
>  D(n,r)=\binom{n+r}{r}.
> ```
>
> Assume the clique input theorem in Section \[sec:source\]. There is one uniform deterministic algorithm computing \[eq:hc\] in bit time
>
> ```math
> L^{O(1)}2^{O(f(m)+\log D(n,r))}.
> ```
>
> For $`r\gt 0`$, $`\log D(n,r)=O(r\log(2+n/r))`$; $`D(n,0)=1`$. There are no sign, positivity, symmetry, or numerical-precision restrictions on the entries. The bound applies to $`m=0`$ as written.

**Corollary** (Dense instances) · `cor:dense`

> If $`m=O(n)`$ and $`r=o(n)`$, the time is $`L^{O(1)}2^{o(n)}`$. For fixed $`r`$ it is $`L^{O(1)}2^{O(n/\sqrt{\log(2+n)})}`$ when $`m=O(n)`$. More generally $`m=o(n\sqrt{\log n})`$ and $`r=o(n)`$ suffice. If $`m=0`$ and $`r`$ is fixed, the theorem gives polynomial time.

**Corollary** (Complements and dense full-rank weights) · `cor:complement`

> Given a list of $`m`$ forbidden directed arcs on $`n\ge2`$ vertices, the number of Hamiltonian cycles avoiding all forbidden arcs can be computed in $`L^{O(1)}2^{O(f(m))}`$ bit time. For an undirected forbidden graph, replace every forbidden edge by its two orientations and divide the result by two when $`n\ge3`$. Furthermore the main theorem applies to every matrix $`I_n+UV^{\mathsf T}`$, even with all entries positive and rank $`n`$.

**Proposition** (One polynomial to evaluate) · `prop:poly`

> Define
>
> ```math
> P(x,y)=\sum_{\substack{I,J\subseteq[n]\setminus\lbrace o\rbrace \\|I|=|J|\le r}}\det((D_0)_{I,J})\, Q_{I,J}(x,y),
> ```
>
> where
>
> ```math
> Q_{I,J}=\sum_{\substack{B\subseteq[n]\setminus\lbrace o\rbrace \\I\cup J\subseteq B}}(-1)^{|B|}
>  \sum_{\tau:B\setminus I\overset{\sim}{\to}B\setminus J}
>  s(\tau;I,J)\left(\prod_{i\in B\setminus I}S_{i,\tau(i)}\right)P_{[n]\setminus B}(x,y).
> ```
>
> Then $`\mathop{\mathrm{HC}}(A)=\Phi(P)`$, and $`P`$ has degree at most $`n`$ in the entire $`x`$ block and at most $`n`$ in the entire $`y`$ block.

**Proposition** (Evaluation modulo a small prime) · `prop:eval`

> For each fixed $`I,J`$, sum the clique contractions for all high branches and all $`h`$, multiplying each contraction by $`\sigma(h)`$, modulo $`p`$. The result equals $`Q_{I,J}(x,y)\bmod p`$ and costs $`L^{O(1)}2^{O(f(m))}`$ bit time for primes of polynomial magnitude in $`L`$.

Stated in the paper but not proved there:

**Theorem** (Assumed input) · `thm:input`

> There is a computable sequence $`K_0\lt K_1\lt \cdots`$ with $`K_0\ge2`$ and $`\log K_\ell=\Theta(2^\ell)`$, and one uniform procedure which, for $`K=K_\ell`$, computes
>
> ```math
> \sum_{(z_{ij})}\prod_{i=1}^K W_i((z_{ij})_{j\ne i})
> ```
>
> for one shared $`\lambda`$\-bit label $`z_{ij}=z_{ji}`$ on each unordered pair, given query access to integer-valued tables $`W_i`$ whose magnitudes are less than $`2^B`$. Its operation count and maximum state size are bounded by
>
> ```math
> 2^{O(K^2\lambda/\sqrt{\log K})}\bigl(K(\lambda+B+1)\bigr)^{O(K^2)}.
> ```
>
> An operation is a table query or a step computable in a fixed polynomial in the state size. The largest available level below a bound can be found in polynomial time in the bound (with the level and size represented in unary).

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `main.tex`, not listed: 5 lemmas.</sub>

### spectral_permanent_no_exceptions_2026-12-01

**Permanent Hardness at Every Balanced Two-Point Spectrum — An exact rotation identity, local rational reductions, and constant-diagonal orthogonal projections** — [`paper.tex`](packages/theoretical-computer-science/spectral_permanent_no_exceptions_2026-12-01/paper.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/spectral_permanent_no_exceptions_2026-12-01/README.txt).

**Theorem** (Uniform local arithmetic hardness) · `thm:main`

> Under Input A, there are absolute constants $`b\gt 0,N_0`$ such that for every even $`N=2d\ge N_0`$, every real $`\alpha\ne0`$, every $`C\in\mathrm O(d)`$, and every $`r\gt 0`$, the permanent on $`\mathcal M_\alpha(C,r)`$ has exact and Laurent-border arithmetic complexity greater than
>
> ```math
> \boxed{\exp\!\bigl(b(\log N)^{4/3}\bigr).}
> ```
>
> No sequence of real circuits with a common size bound at or below this quantity converges pointwise to the permanent on this promise. The constants $`b,N_0`$ are independent of $`\alpha,C,r`$. In particular, $`\alpha`$ and $`r`$ may vary with $`N`$ and tend to zero arbitrarily quickly.

**Corollary** (Constant-diagonal projections) · `cor:projection`

> Under Input A, the same arithmetic lower bound holds on every set
>
> ```math
> \lbrace \Pi(B):B\in U(C,r)\rbrace .
> ```
>
> Every matrix in this set is a symmetric orthogonal projection of rank $`N/2`$, with every diagonal entry equal to $`1/2`$. The conclusions hold in all three arithmetic models.

**Theorem** (Exact rational hardness, including shrinking parameters) · `thm:bit`

> For each even order $`N=2d`$, let $`\alpha_N\in\mathbb Q\setminus\lbrace 0\rbrace`$, $`r_N\in\mathbb Q_{\gt 0}`$, and $`C_d\in\mathrm O(d,\mathbb Q)`$ be computable in polynomial time with polynomial bit length. Exact permanent evaluation on rational members of
>
> ```math
> \mathcal M_{\alpha_N}(C_d,r_N)
> ```
>
> is $`\#\mathsf P`$\-hard under polynomial-time nonadaptive Turing reductions. It suffices to use the orders $`N=16n`$. This conclusion uses Input B, not Input A.
>
> If $`0\lt |\alpha_N|\lt 1`$, every instance is positive definite. In particular the theorem applies to $`C_d=I_d`$, $`\alpha_N=1/2`$, and to $`\alpha_N=2^{-N^2}`$, with, for example, $`r_N=2^{-N^2}`$. Exact permanent evaluation on the rational projections $`\Pi(B)`$ in the corresponding neighborhoods is likewise $`\#\mathsf P`$\-hard.

**Theorem** (Exact spectral extraction) · `thm:extract`

> For every real $`m\times m`$ matrix $`Q`$ and every real $`\alpha`$, there is a polynomial $`G_{Q,\alpha}`$ of degree at most $`m`$ such that
>
> ```math
> F_\alpha(B(c,s;Q))=G_{Q,\alpha}((c^2-s^2)^2)
>  \quad(c^2+s^2=1).
> ```
>
> Its leading coefficient is exactly
>
> ```math
> \boxed{[y^m]G_{Q,\alpha}(y)=\alpha^{4m}(\mathop{\mathrm{per}} Q)^2.}
> ```
>
> For $`\alpha\ne0`$, take $`m+1`$ unit-circle pairs $`(c_j,s_j)`$ with distinct $`y_j=(c_j^2-s_j^2)^2`$. Then
>
> ```math
> \boxed{(\mathop{\mathrm{per}} Q)^2=\alpha^{-4m}\sum_{j=0}^m
>  \frac{\mathop{\mathrm{per}} M_\alpha(B(c_j,s_j;Q))}
>  {\displaystyle\prod_{\ell\ne j}(y_j-y_\ell)}.}
> ```
>
> The pairs can all be rational and arbitrarily close to $`(1,0)`$.

**Theorem** (One-query extraction) · `thm:one-query`

> Given $`Q\in\mathrm O(m,\mathbb Q)`$ and $`\alpha\in\mathbb Q\setminus\lbrace 0\rbrace`$, one exact evaluation of $`F_\alpha`$ at an explicitly constructed rational lift $`B(c,s;Q)\in\mathrm O(2m,\mathbb Q)`$ determines $`(\mathop{\mathrm{per}} Q)^2`$ in polynomial bit time. The pair $`(c,s)`$ can be required to be arbitrarily close to $`(1,0)`$ with polynomial bit cost in the binary description of the prescribed positive rational tolerance.

**Theorem** (Effective rational localization) · `thm:localize`

> Given $`d\ge1`$, $`\alpha\in\mathbb Q\setminus\lbrace 0\rbrace`$, $`C,B\in\mathrm O(d,\mathbb Q)`$, and $`r\in\mathbb Q_{\gt 0}`$, one can compute $`F_\alpha(B)`$ from at most $`2d^2+1`$ evaluations of $`F_\alpha`$ at rational members of $`U(C,r)`$. The queries are nonadaptive, and their construction and the exact rational postprocessing take polynomial bit time in the supplied data. All query entries and all intermediate rational quantities have polynomial bit length.

**Proposition** (One query at source-derived centers) · `prop:fewer`

> For a fixed rational $`\alpha\ne0`$ and fixed positive rational radius, a single query of order $`16n`$ suffices if the centers are the explicit lifted source centers $`\mathop{\mathrm{diag}}(I_{4n},Q_{4n}^0)`$. The same statement holds for projections after scaling. The remaining computation is polynomial-time integer and rational arithmetic.

**Corollary** (A completely explicit rational spectrum) · `cor:half`

> Under Input A, the local arithmetic lower bound \[eq:lower\] holds for real symmetric positive definite matrices with diagonal $`1`$ and spectrum
>
> ```math
> \underbrace{\tfrac12,\ldots,\tfrac12}_{N/2},
>  \underbrace{\tfrac32,\ldots,\tfrac32}_{N/2}.
> ```
>
> Their condition number is exactly $`3`$, trace is $`N`$, and determinant is $`(3/4)^{N/2}`$. Independently of Input A, exact evaluation on the rational such matrices in the prescribed block-family neighborhoods is $`\#\mathsf P`$\-hard.

*Proof uses an imported input. Proof follows from main results; arithmetic bound assumes Input A, hardness part assumes Input B imported from the earlier packet.*

**Corollary** (Every prescribed positive condition number above one)

> Under Input A, for each real $`\kappa\gt 1`$, choosing $`\alpha=(\kappa-1)/(\kappa+1)`$ gives the arithmetic lower bound on positive definite correlation matrices of condition number exactly $`\kappa`$, with both eigenvalues fixed. For rational $`\kappa\gt 1`$, the rational bit-hardness conclusion also applies, independently of Input A. A polynomial-time rational sequence $`\kappa_N\gt 1`$ of polynomial bit length is allowed as well.

**Corollary** (Exact hardness arbitrarily near the identity)

> Theorems \[thm:main\] and \[thm:bit\] apply to $`\alpha_N=2^{-N^2}`$. Every instance then has
>
> ```math
> \|M_{\alpha_N}(B)-I_N\|_2=2^{-N^2},\qquad
>  \mathop{\mathrm{cond}}_2M_{\alpha_N}(B)=
>  \frac{1+2^{-N^2}}{1-2^{-N^2}}.
> ```
>
> All instances at order $`N`$ still have exactly the same two eigenvalues. The arithmetic conclusion uses Input A; the rational exact-evaluation conclusion uses Input B only.

*Proof uses an imported input. Follows from the main and bit-hardness theorems with stated alpha; arithmetic part uses Input A, exact part uses Input B.*

<sub>Also in `paper.tex`, not listed: 4 lemmas, 3 remarks.</sub>

### spectral_permanent_research

**Permanent Hardness on Fixed Spectral Orbits — A constant-overhead orthogonal filter, local border lower bounds, and almost perfectly conditioned correlation matrices** — [`paper.tex`](packages/theoretical-computer-science/spectral_permanent_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/spectral_permanent_research/README.md).

**Theorem** (Local hardness on symmetric involutions) · `thm:main`

> Assume (P). There are explicit algebraic centers $`Q_m^0`$ and constants $`b\gt 0,m_0`$ such that for every $`m\ge m_0`$ and every $`r\gt 0`$, the exact and Laurent border complexities of $`\mathop{\mathrm{per}}`$ on $`\mathcal S_{m,r}`$ exceed
>
> ```math
> \exp\bigl(b(\log(2m))^{4/3}\bigr).
> ```
>
> The same bound holds for pointwise approximation by sequences of real circuits of that bounded size. The constants in the bound are independent of $`r`$, which can depend arbitrarily on $`m`$. The exact and Laurent border statements also hold if only rational inputs in the promise set are required.

**Theorem** (Positive definite, fixed spectrum) · `thm:spd`

> Assume (P). With the same centers and some absolute $`b'\gt 0`$, for every sufficiently large $`m`$ and every $`r\gt 0`$, at most $`m`$ parameters $`\alpha\in(0,1)`$ can have Laurent border complexity of $`\mathop{\mathrm{per}}`$ on $`\mathcal M_{m,r,\alpha}`$ at most $`\exp(b'(\log(2m))^{4/3})`$. Moreover, every fixed transcendental $`\alpha\in(0,1)`$ satisfies the lower bound for all sufficiently large $`m`$ and all $`r\gt 0`$. Both statements apply also to exact circuits and ordinary pointwise approximations. Every promised matrix has diagonal $`1`$, spectrum $`1-\alpha,1+\alpha`$ with equal multiplicities, and condition number $`(1+\alpha)/(1-\alpha)`$.

**Theorem** (Rational bit-model hardness, without (P)) · `thm:bit`

> Fix any rational $`r\gt 0`$. Exact permanent evaluation on rational inputs in $`\mathcal S_{m,r}`$ is #P-hard under polynomial-time Turing reductions. More precisely, one oracle evaluation at order $`8n`$, followed by polynomial-time rational arithmetic and integer square root, recovers the permanent of any $`n\times n`$ zero–one matrix, for all sufficiently large $`n`$. The rational oracle inputs have polynomial bit length.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### submodular_flow_research

**Approximate counting and sampling of optimal integral submodular flows — Binary capacities, convex costs, and a two-constraint hardness boundary** — [`paper.tex`](packages/theoretical-computer-science/submodular_flow_research/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/submodular_flow_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported input, OpenAI family 114) `thm:input`.

**Theorem** (Flow counting and optimization) · `thm:main`

> Under Input Theorem \[thm:input\], there are uniform algorithms with the following properties for \[eq:flows\]:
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

> With the same assumptions, let $`\mathcal Y=\lbrace Df:f\in\mathcal F\rbrace`$. The number $`|\mathcal Y|`$ admits an FPRAS and almost-uniform sampling with the guarantees of Theorem \[thm:main\]. This counts distinct vectors, regardless of how many different integral flows realize them. The same holds for minimum-cost imbalance vectors under a separable discrete-convex cost on the vertex coordinates, and for the set of integer imbalance vectors realizable in each of two networks on the same vertex set (with separate binary bounds, and without any additional submodular constraint). Each sampled vector can be lifted to an actual integral flow in polynomial time in each relevant network.

*Proof uses an imported input. We now prove Theorem patterns using Theorem input (imported FPRAS).*

**Theorem** (A hardness boundary) · `thm:hard`

> Replace the single imbalance condition by $`Df\in B(g_1)\cap B(g_2)`$, where each $`g_i`$ is an integral fully submodular function, and $`B`$ is the base polyhedron defined below. Feasibility is NP-complete for explicit simple instances with $`l=0,u=1`$, even when each constraint individually has an integral feasible flow. In this subclass the two functions are direct sums of modular functions and partition-matroid ranks. Counting the flows is parsimoniously at least as hard as counting perfect three-dimensional matchings. An FPRAS for this two-constraint class would imply $`\mathsf{RP}=\mathsf{NP}`$.

**Proposition** (Exact bijection) · `prop:bijection`

> Equations \[eq:ports\] give an affine bijection, with integral inverse, between the real flow polytope in \[eq:flows\] and $`B(r_1)\cap B(r_2)`$, and hence a bijection of their integral points.

**Theorem** (Counting minimizers of separable convex polymatroid intersection) · `thm:convex`

> Let $`r_1,r_2`$ be equal-total-rank integer polymatroid functions on $`E`$ with polynomial-bit rank oracles. Let $`U_i\in\mathbb Z_{\geq 0}`$ be binary bounds on all coordinates of their common bases (e.g. $`U_i=\min(r_1(\lbrace i\rbrace ),r_2(\lbrace i\rbrace ))`$). For each $`i`$, let $`\psi_i:[0,U_i]\cap\mathbb Z\to\mathbb Q`$ be discrete convex with exact polynomial-bit value oracles. Under Input Theorem \[thm:input\], there is an FPRAS for the number of minimizers of $`\sum_i\psi_i(x_i)`$ over integral common bases. An exact optimal value and a minimizing integral point, if nonempty, can be computed deterministically in polynomial oracle-bit time. The counting reduction produces an integer translate of another common-base instance.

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

### subquadratic_determinant_ilp_2026-12-01

**Subquadratic determinant dependence in integer programming — An exact convolution transfer through short lattice quotients** — [`subquadratic_determinant_ilp.tex`](packages/theoretical-computer-science/subquadratic_determinant_ilp_2026-12-01/subquadratic_determinant_ilp.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/subquadratic_determinant_ilp_2026-12-01/README.txt).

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

> Accept the real-input min-plus product assertion of \[AVW26, Theorem 35\], as requested in the research brief. Then there is an exact Las Vegas algorithm for standard-form integer programming with expected bit complexity
>
> ```math
> \boxed{2^{O(r)}\Delta_{\!\Lambda}(A)^{1999/1000}\mathop{\mathrm{poly}}(L).}
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `subquadratic_determinant_ilp.tex`, not listed: 1 definition, 9 lemmas.</sub>

### switched_wire_hierarchy

**A sharp hierarchy of multipartite tensor conversion tests — Extremal coarsenings, linear separations, and an exact entropy crossover for switched wires** — [`paper.tex`](packages/theoretical-computer-science/switched_wire_hierarchy/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/switched_wire_hierarchy/README.md).

**Theorem** (Sharp large-alphabet hierarchy) · `thm:large`

> For all fields, all $`N=2h\ge4`$, all integers $`q\ge2`$, and $`s=r-1\in[1,N-1]`$, we have
>
> ```math
> \frac{B_sQ}{s\log_2\bigl(s\,2^{hQ/s}+N-1-s\bigr)}
>  \le \mathsf C_r^*(N,q)\le\mathcal C_r(N,q)\le b_s.
> ```
>
> In particular
>
> ```math
> \lim_{q\to\infty}\mathsf C_r^*(N,q)=\lim_{q\to\infty}\mathcal C_r(N,q)=b_s,
> ```
>
> with $`N,r`$ held fixed. The lower bound remains valid with exactly returned nonzero catalysts of arbitrary dimension and common-diagonal assistance of subexponential dimension in the target-copy count. The upper bound is achieved asymptotically by explicit exact local restrictions without assistance.

*Proof uses an imported input. Proved in the routing, tree and obstruction sections; lower bound uses the imported Euclidean-price theorem, accepted as correct.*

**Theorem** (Strict adjacent levels, exactly) · `thm:hierarchy`

> Fix $`N=2h\ge4`$. Choose a single integer $`q=2^Q`$ with
>
> ```math
> Q\gt 2h^2\log_2(N-1).
> ```
>
> Use the path source and target in \[eq:source\]–\[eq:reflection\]. For every $`2\le r\lt N`$, set $`s=r-1`$ and
>
> ```math
> S_r=U^{\otimes B_s},\qquad Z=T^{\otimes h}.
> ```
>
> For every partition into at most $`r`$ groups, $`(S_r)_\pi\succeq Z_\pi`$ exactly. There is an explicit consecutive-interval partition into $`r+1`$ groups for which the asymptotic conversion cost from $`(S_r)_\pi`$ to $`Z_\pi`$ is strictly greater than $`1`$. In particular a single copy does not suffice even with an exactly returned nonzero catalyst. Nor can a one-for-one asymptotic protocol with subexponential common-diagonal assistance succeed. The same $`U,T,q`$ serve all adjacent levels.

*Proof uses an imported input. Proved in the section on Euclidean obstruction and exact hierarchy; depends on the imported Euclidean-price theorem.*

**Theorem** (Uniform fixed-alphabet crossover) · `thm:fixed`

> For every fixed integer $`q\ge2`$, as $`N=2h\to\infty`$ through even integers,
>
> ```math
> \mathsf C_r^*(N,q)=(1+o(1))\,\mathcal C_r(N,q)
>  =(1+o(1))\left(\frac1{r-1}+\frac{\log_2(N-1)}{hQ}\right)^{-1},
> ```
>
> uniformly for $`2\le r\le N`$ and over all fields. Here the lower estimates remain valid under the assistance specified in Theorem \[thm:large\]. In particular the path with $`q=2`$ satisfies
>
> ```math
> \mathsf c(U,T)=(1+o(1))\frac{N}{2\log_2 N}.
> ```
>
> For $`r-1\ll hQ/\log_2 N`$ the extremal cost is asymptotic to $`r-1`$; for $`r-1\gg hQ/\log_2 N`$ it is asymptotic to $`hQ/\log_2 N`$. In the transition the two rates, not the two costs, add.

*Proof uses an imported input. Proved in the fixed-alphabet crossover section; lower estimate uses the imported Euclidean-price theorem, upper estimate is elementary.*

**Corollary** (A simpler binary adjacent-level separation) · `cor:binary`

> For $`2\le r\lt N`$ put $`S=U^{\otimes(r-1)}`$ and use $`T`$ rather than $`T^h`$. These tensors pass every at-most-$`r`$ grouping exactly. If
>
> ```math
> h\gt \lfloor r^2/4\rfloor+\frac{r(r-1)\log_2 L}{Q},
> ```
>
> they fail the explicit $`(r+1)`$\-grouping even asymptotically one-for-one with returned catalysts and subexponential diagonal assistance. In particular this works at $`q=2`$ whenever $`r=o(\sqrt{N/\log N})`$ along $`N\to\infty`$.

<sub>Also in `paper.tex`, not listed: 3 lemmas, 1 remark.</sub>

### tensor_coarsening_hierarchy_2026-12-01

**A quantitative hierarchy for multipartite tensor conversion — Exact conversions after every grouping into a prescribed number of parties, with growing global cost and a sharp geometric obstruction** — [`paper.tex`](packages/theoretical-computer-science/tensor_coarsening_hierarchy_2026-12-01/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/tensor_coarsening_hierarchy_2026-12-01/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported Euclidean spectral point) `thm:EP`.

**Theorem** (Growing-group separation) · `thm:main`

> Let $`d\ge32`$ and $`r\ge2`$ be integers. Define
>
> ```math
> \ell=\ln(r+1),\quad D=\frac d\ell\ge16,\quad
>  k=2\left\lceil\frac{\sqrt D}{2}\right\rceil,\quad
>  N=k^d,\quad h=\frac N2,
> ```
>
> and
>
> ```math
> b=\left\lceil d\log_2(r+1)\right\rceil,\qquad q=2^b.
> ```
>
> Let
>
> ```math
> X=X_{d,k}=
>  \left\lbrace \left(\frac{i_1+1/2}{k},\ldots,\frac{i_d+1/2}{k}\right):
>                 i_j\in\lbrace 0,\ldots,k-1\rbrace \right\rbrace ,
> ```
>
> and let $`M_*`$ pair $`x`$ with $`\mathbf1-x`$. There is an explicitly specified list $`(M_\alpha)_{\alpha=1}^L`$ of perfect matchings, with
>
> ```math
> L=r^N+2\le(r+1)^N,
> ```
>
> such that the tensors
>
> ```math
> S=\bigoplus_{\alpha=1}^L P_{M_\alpha}(q),
>  \qquad T=P_{M_*}(q)
> ```
>
> have the following properties over every field.
>
> **(i)** For every $`\chi:X\to[r]`$, $`S_\chi\succeq T_\chi`$, exactly and using one copy.
>
> **(ii)** $`S^{\otimes 2k}\succeq T`$, by an explicit routing of independent wire labels.
>
> **(iii)** Using the imported Euclidean-price theorem,
>
> ```math
> \frac1{10}\sqrt D\le c(S,T)\le 3\sqrt D.
> ```
>
> **(iv)** For sequences of conversions
>
> ```math
> S^{\otimes m_n}\otimes C_n\otimes\Delta_X(R_n)
>        \succeq T^{\otimes n}\otimes C_n,
>  \qquad \log R_n=o(n),
> ```
>
> one has $`\liminf_{n\to\infty}m_n/n\ge\sqrt D/10`$. Every $`C_n\ne0`$ is returned exactly and may have arbitrary dimension, including finitely many additional catalyst-only parties. Here $`d,r,S,T`$ are fixed while $`n\to\infty`$; extra parties carry trivial factors of $`S,T`$.
>
> **(v)** Given an explicit grouping $`\chi`$, its source block and the local maps witnessing (i) admit a description computable in polynomial time in $`N,d,\log k,\log q`$.
>
> The local dimensions of $`S`$ and $`T`$ are respectively $`Lq`$ and $`q`$.

*Proof uses an imported input. Parts proved elementarily; cost bounds and catalyst obstruction use the imported Euclidean spectral point theorem, accepted as requested.*

**Theorem** (Preserving a group-pair table cheaply) · `thm:table`

> For any perfect matching $`M_0`$ and any coloring $`\chi`$, there is a perfect matching $`M_\chi`$ with exactly the same table $`t_{ab}`$. If the positive entries of that table are $`m_1,\ldots,m_J`$, and $`p_j=m_j/h`$, it can be chosen to satisfy
>
> ```math
> \frac{\mathop{\mathrm{len}}(M_\chi)}h
>  \le \sqrt{2\bigl(\ln2+\mathsf H(p)\bigr)}
>               +\frac{\sqrt d}{k},
>  \qquad \mathsf H(p)=-\sum_{j=1}^Jp_j\ln p_j.
> ```
>
> In particular,
>
> ```math
> \frac{\mathop{\mathrm{len}}(M_\chi)}h
>        \le\sqrt{2\ln(r(r+1))}+\frac{\sqrt d}{k}.
> ```

**Proposition** (Routing upper bound) · `prop:upper`

> For the source list just constructed,
>
> ```math
> S^{\otimes 2k}\succeq T.
> ```

**Proposition** (Finite assisted inequality) · `prop:assisted`

> If $`C\ne0`$ and
>
> ```math
> S^{\otimes m}\otimes C\otimes\Delta_X(R)
>                   \succeq T^{\otimes n}\otimes C,
> ```
>
> then
>
> ```math
> m\left(3\sqrt\ell+\frac{W\log_qL}{h}\right)
>        +\frac{W\log_qR}{h}\ \ge n\mu.
> ```

**Theorem** (Sharp order of the prescribed-table cost) · `thm:minimax`

> For $`2\le r\le2^d`$,
>
> ```math
> \frac12\sqrt{\lfloor\log_2r\rfloor}
>  \le\mathcal A_r(d,k)
>  \le\sqrt{2\ln(r(r+1))}+\frac{\sqrt d}{k}.
> ```
>
> For the specific coloring by the first $`t`$ coordinate halves, where $`1\le t\le d`$, the minimum is exactly $`\sqrt t/2`$.

**Theorem** (Coherent-source converse) · `thm:coherent`

> Fix an even $`k`$, a grid $`X_{d,k}`$ with $`N=2h`$, an alphabet $`q\ge2`$, and any list of $`L\ge1`$ perfect matchings $`M_1,\ldots,M_L`$. Put
>
> ```math
> U=\bigoplus_{\alpha=1}^LP_{M_\alpha}(q).
> ```
>
> Let $`\chi_t`$, $`1\le t\le d`$, be the coloring by the first $`t`$ coordinate halves. If
>
> ```math
> U_{\chi_t}\succeq T_{\chi_t},
> ```
>
> then, assuming Theorem \[thm:EP\], some source matching satisfies
>
> ```math
> \frac{\mathop{\mathrm{len}}(M_\alpha)}h
>        \ge\frac{\sqrt t}{2}-\frac{2t}{h}\log_qL.
> ```
>
> The maps realizing the grouped restriction may combine different source blocks; no block-selection assumption is made.

**Corollary** (Sharp order for the grid witness at finite alphabet) · `cor:witness`

> Use the parameters of Theorem \[thm:main\], and put $`t=\lfloor\log_2r\rfloor`$. Suppose an arbitrary source $`U=\bigoplus_{\alpha=1}^{L'}P_{M_\alpha}(q)`$, with $`L'\le(r+1)^N`$, passes every grouping into at most $`r`$ superparties. Then some matching in its list has mean original-grid length at least $`\sqrt t/4`$. In particular the original-grid Euclidean spectral witness obeys
>
> ```math
> \frac{\log F_X(T)}{\log F_X(U)}
>                   \le\frac{4\mu}{\sqrt t}
>                   \le4\sqrt{\frac dt}.
> ```

**Corollary** (All restriction-monotone tests on the permitted groupings pass) · `cor:tests`

> For the $`S,T`$ of Theorem \[thm:main\], every restriction-monotone scalar invariant of tensors with at most $`r`$ parties permits the comparison $`S_\chi\succeq T_\chi`$, for every $`\chi`$. The same is true of coordinatewise nondecreasing combinations of any finite collection of these comparisons.

**Corollary** (Any prescribed gap, with polynomially many allowed groups) · `cor:G`

> For every real $`G\ge1`$ and every integer $`r\ge2`$, choosing
>
> ```math
> d=\lceil100G^2\ln(r+1)\rceil
> ```
>
> in Theorem \[thm:main\] gives
>
> ```math
> G\le c(S,T)\le31G.
> ```
>
> For fixed $`G`$ and $`r\to\infty`$, the constructed party counts satisfy
>
> ```math
> r=N^{\Theta(1/(G^2\ln(G+2)))}.
> ```

Stated in the paper but not proved there:

**Theorem** (Imported Euclidean spectral point) · `thm:EP`

> Let $`X`$ be a finite set of distinct points of positive diameter in a real Euclidean space. Over any field there is a function $`F_X`$ on tensors with party set $`X`$, taking nonnegative real values, that is monotone under restrictions, multiplicative on partywise products, additive on direct sums, and normalized by $`F_X(0)=0,F_X(1)=1`$. Its wire and diagonal values are
>
> ```math
> F_X(E_{uv}(q))=q^{\lVert u-v\rVert_2/W(X)},\qquad
>  F_X(\Delta_X(q))=q,
> ```
>
> where
>
> ```math
> \Delta_X(q)=\sum_{j=1}^q\bigotimes_{x\in X}e_j^{(x)},\qquad
>  W(X)=\sqrt{2\pi}\,\mathbb E\max_{x\in X}\langle g,x\rangle
> ```
>
> and $`g`$ is standard Gaussian in the span of the placement.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 1 definition, 7 lemmas.</sub>

### tensor_dimension_hierarchies

**Dimension hierarchies for tensor conversion — Arbitrarily strong obstructions invisible to bounded coalitions and Euclidean tests, and exact wire-conversion rates** — [`paper.tex`](packages/theoretical-computer-science/tensor_dimension_hierarchies/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/tensor_dimension_hierarchies/README.md).

**Theorem** (Simultaneous blindness with arbitrary gap) · `thm:main`

> For every $`k\ge2`$, $`d\ge1`$, and real $`\varepsilon\gt 0`$, there are explicit nonzero tensors $`S,T`$ over every field on the same $`N`$ parties with these properties:
>
> **(i)** For every partition $`\pi`$ with at most $`k`$ blocks, $`T/\pi\preceq S/\pi`$ by one-copy local linear maps.
>
> **(ii)** For every placement in $`\mathbb R^d`$, including repeated sites, $`H_x(T)\le H_x(S)`$ for every compatible Euclidean price system. This includes every lower-dimensional placement.
>
> **(iii)** $`\mathcal R(S\to T)\lt \varepsilon`$. Every exact catalytic protocol has $`m/n\lt \varepsilon`$; the same rate bound holds asymptotically with subexponential diagonal assistance and for geometric border restrictions as in Remark \[rem:border\].
>
> One choice is
>
> ```math
> c=\max\lbrace k-1,\lceil\sqrt{2d}\rceil\rbrace ,\quad
>  D\gt (2c/\varepsilon)^2,\quad 2^D\gt k,\quad
>  N=2^D,\quad b\in\mathbb N,\ b\gt 2c/\varepsilon,\quad q=M^b.
> ```
>
> Use the tensors $`S,T`$ above. The rate upper bound is explicitly $`c/b+c/\sqrt D`$.

**Corollary** (No fixed grouping order or dimension is complete)

> No fixed $`k,d`$ give a complete test for multipartite asymptotic restriction by combining all groupings into at most $`k`$ parties with all Euclidean spectral prices of dimension at most $`d`$. Indeed all such grouped pairs in Theorem \[thm:main\] have exact unit-rate transformations, and all such price inequalities point in the direction of unit-rate conversion, whereas the actual full conversion rate can be smaller than any prescribed positive number.

*Proof uses an imported input. Immediate from the main separation theorem, which rests on the paper's imported theorem (accepted, not reproved).*

**Theorem** (Strict consecutive-dimensional hierarchy) · `thm:strict`

> For every $`d\ge1`$ there is an explicit pair $`S_d,T_d`$ on $`N=d+2`$ parties such that all compatible Euclidean spectral-price inequalities $`H_x(T_d)\le H_x(S_d)`$ hold in dimension at most $`d`$, and for every proper grouping $`\pi`$ (fewer than $`N`$ blocks), the grouped target is obtainable from the grouped source at unit asymptotic rate. But a regular simplex placement in dimension $`d+1`$ certifies $`\mathcal R(S_d\to T_d)\lt 1`$, even with catalysts and subexponential diagonal assistance, and for geometric border restrictions.
>
> Specifically, take $`M=\binom N2`$, $`\ell=2(N-1)`$, $`a=\ell M-1`$, $`q=M^N`$, and
>
> ```math
> S_d=\bigoplus_{u\lt v} E_{uv}(q^a),\qquad
>  T_d=\bigotimes_{u\lt v} E_{uv}(q^\ell).
> ```

**Theorem** (Exact finite-power wire extraction) · `thm:finite`

> For every field and every positive integer $`n`$,
>
> ```math
> L_n=\sum_{j_1,\ldots,j_n\in[J]}q^{\min_{U\in\mathcal C}\sum_{i=1}^n c_{j_i,U}}
>  =\sum_{\substack{n_1+\cdots+n_J=n\\n_j\ge0}}
>  \binom{n}{n_1,\ldots,n_J}\,q^{\min_U\sum_j n_j c_{j,U}}.
> ```

**Theorem** (Entropy–min-cut duality) · `thm:entropy`

> Let $`\mathcal P_J`$ be the probability simplex and $`\mathcal P_{\mathcal C}`$ the simplex of distributions on terminal cuts. With $`h_q(p)=-\sum_j p_j\log_q p_j`$ (zero terms omitted), the limit $`\lim_n n^{-1}\log_q L_n`$ exists and equals the exact asymptotic conversion rate to $`E_{st}(q)`$. It has the two equivalent expressions
>
> ```math
> \begin{aligned}
> r&=\max_{p\in\mathcal P_J}\left[h_q(p)+\min_{U\in\mathcal C}\sum_j p_j c_{j,U}\right]\\
>  &=\min_{\lambda\in\mathcal P_{\mathcal C}}
>  \log_q\left(\sum_{j=1}^J q^{\sum_U\lambda_U c_{j,U}}\right).
> \end{aligned}
> ```
>
> If $`J\ge2`$, even arbitrarily large exactly returned catalysts cannot increase this rate.

**Theorem** (Exact path hierarchy) · `thm:path`

> Over every field, $`B/\pi\preceq P/\pi`$ for every partition into at most $`s+1`$ blocks, whereas
>
> ```math
> \mathcal R(P\to B)=\frac{s}{m}+\log_q\binom ms.
> ```
>
> This rate remains exact with arbitrary catalysts, subexponential diagonal assistance, or geometric border restrictions. In particular, for fixed $`s`$ the rate can be arbitrarily small as $`m,q`$ grow. Choosing $`q=J^b`$ gives rate $`s/m+1/b`$ exactly.

<sub>Also in `paper.tex`, not listed: 1 definition, 3 lemmas, 4 remarks.</sub>

### tensor_geometry_results_2026-12-01

**An obstruction invisible to every growing-party coarsening — A sharp quantitative hierarchy for exact tensor conversion** — [`paper/coarsening_hierarchy.tex`](packages/theoretical-computer-science/tensor_geometry_results_2026-12-01/paper/coarsening_hierarchy.tex)

**Cyclic tensor conversion: planar optimization and sharp leading rates** — [`paper/cyclic_conversion.tex`](packages/theoretical-computer-science/tensor_geometry_results_2026-12-01/paper/cyclic_conversion.tex)

Package notes: [`README.txt`](packages/theoretical-computer-science/tensor_geometry_results_2026-12-01/README.txt).

#### `paper/coarsening_hierarchy.tex`

**Theorem** (Growing coarsening hierarchy) · `thm:main`

> Let $`r\geq2`$ be an integer, put $`t=\ln(r+1)`$, and let $`d`$ be an integer with $`d\geq\max\lbrace 2,t\rbrace`$. Set
>
> ```math
> k=2\left\lceil\frac12\sqrt{d/t}\right\rceil,\qquad
>  N=k^d,\quad h=N/2,\quad q=(r+1)^d.
> ```
>
> On the grid
>
> ```math
> X=\lbrace (i+\tfrac12)/k:0\leq i\lt k\rbrace ^{d}
> ```
>
> there is an explicit family $`\mathcal M`$ of perfect matchings, of cardinality $`L\leq r^N+2`$, such that the tensors
>
> ```math
> S=\bigoplus_{M\in\mathcal M}P_M(q),\qquad
>  T=P_{M_*}(q),\quad M_* = \lbrace \lbrace x,\mathbf1-x\rbrace :x\in X\rbrace ,
> ```
>
> where each target edge is counted once, satisfy the following.
>
> **1\.** For every partition $`\pi`$ into at most $`r`$ nonempty blocks, $`S_\pi\succeq T_\pi`$ exactly, using one copy. In fact a single matching summand of $`S_\pi`$ is locally isomorphic to $`T_\pi`$ by basis permutations.
>
> **2\.** Over every field, $`S^{\otimes 2k}\succeq T`$.
>
> **3\.** Assuming \[eq:EP\],
>
> ```math
> \frac1{20}\sqrt{\frac d{\ln(r+1)}}
>  \ \leq\ c(S,T)\ \leq\ 2k
>  \ \leq\ 6\sqrt{\frac d{\ln(r+1)}}.
> ```
>
> The lower bound continues to hold for asymptotic conversions using arbitrary exactly returned nonzero catalysts and assistance $`\Delta_X(R_n)`$ with $`\ln R_n=o(n)`$, with $`d,r`$ fixed while $`n\to\infty`$.
>
> The construction and the first two claims do not depend on the Euclidean spectral input.

*Proof uses an imported input. Proof closes the Euclidean obstruction section ("This proves the theorem"); cost bounds assume the supplied Euclidean-price theorem.*

**Corollary** (Every fixed coarsening depth)

> For every fixed integer $`r\geq2`$ there is an infinite sequence of party counts $`N`$ for which every grouping into at most $`r`$ superparties admits an exact one-copy conversion, while
>
> ```math
> c(S,T)=\Theta_r\!\left(\sqrt{\frac{\ln N}{\ln\ln N}}\right).
> ```

**Corollary** (Every polylogarithmic coarsening can miss an unbounded cost) · `cor:polylog`

> For every real $`A\gt 0`$ there is an infinite sequence of party counts $`N`$ and pairs of explicit $`N`$\-party tensors such that every coarsening into at most $`\lfloor(\ln N)^A\rfloor`$ superparties admits an exact one-copy conversion, whereas
>
> ```math
> c(S,T)=\Theta_A\left(\frac{\sqrt{\ln N}}{\ln\ln N}\right).
> ```
>
> The same order holds for the assisted cost of Theorem \[thm:main\].

**Corollary** (Polynomially many superparties can miss any fixed cost) · `cor:polynomial`

> For every fixed even integer $`K\geq2`$ there is an infinite sequence $`N=K^d`$ and examples admitting exact one-copy conversion after every grouping into at most
>
> ```math
> r_d=\left\lfloor\exp(d/K^2)\right\rfloor
>        =N^{1/(K^2\ln K)}(1+o(1))
> ```
>
> superparties, while their global cost satisfies
>
> ```math
> K/20-o(1)\leq c(S,T)\leq2K.
> ```
>
> In particular choosing $`K`$ sufficiently large makes the forced copy cost exceed any prescribed constant despite tests with a positive power of $`N`$ superparties.

<sub>Also in `paper/coarsening_hierarchy.tex`, not listed: 4 lemmas, 1 remark.</sub>

#### `paper/cyclic_conversion.tex`

**Theorem** (Exact leading cyclic conversion rate) · `thm:main`

> Assume the imported spectral-price results stated in Section \[sec:inputs\]. For every field, every choice in \[eq:tensors\], and every $`q\ge2`$,
>
> ```math
> \boxed{\quad
>  \frac1{C(b,a)}\le\mathcal R(U_q\to T_q)
>  \le\frac{1+\frac12(\sum_i b_i^{-1})\log_q n}{C(b,a)}.
>  \quad}
> ```
>
> Consequently, for fixed $`n,b,a`$,
>
> ```math
> \lim_{q\to\infty}\mathcal R(U_q\to T_q)=\frac1{C(b,a)}.
> ```
>
> Every rate strictly below the lower bound is attained by exact local maps on all sufficiently large powers without an external catalyst. The upper bound remains valid for exactly returned nonzero catalysts and a subexponential common-diagonal overhead.
>
> Moreover, the maximum in \[eq:C\] has an optimum in $`\mathbb R^2`$, with the vertices in their prescribed cyclic order on a convex polygon, allowing degeneracy. The semidefinite formulation in Section \[sec:sdp\] therefore always has an optimal Gram matrix of rank at most two.

**Corollary** (A linear loss in all flattening tests) · `cor:cutgap`

> Let $`b_i=1`$ and $`a_{ij}=1`$ for every pair. Then
>
> ```math
> \lim_{q\to\infty}\mathcal R(U_q\to T_q)
>  =\frac{4\sin^2(\pi/(2n))}{n}
>  \sim\frac{\pi^2}{n^3}\qquad(n\to\infty).
> ```
>
> If $`B_{n,q}`$ denotes the smallest rate upper bound supplied by a bipartite flattening, then
>
> ```math
> \lim_{q\to\infty}
>  \frac{B_{n,q}}{\mathcal R(U_q\to T_q)}
>  =\frac{n}{4\sin^2(\pi/(2n))\lfloor n^2/4\rfloor}
>  \sim\frac{4n}{\pi^2}.
> ```
>
> There is also a single joint limit: for any integers $`q_n\ge n^n`$,
>
> ```math
> \frac{B_{n,q_n}}{\mathcal R(U_{q_n}\to T_{q_n})}
>  \ge\frac{2}{3}\,
>  \frac{n}{4\sin^2(\pi/(2n))\lfloor n^2/4\rfloor}
>  =\Omega(n).
> ```
>
> The switch in all these examples has exactly $`n`$ branches.

*Proof uses an imported input. Proved in the section on a linear gap beyond flattenings, using the main rate theorem built on accepted imported spectral results from the Euclidean manuscript.*

**Theorem** (Primal and dual formulas) · `thm:sdp`

> The constant $`C=C(b,a)`$ is the optimal value of the semidefinite program
>
> ```math
> \begin{aligned}
>  \text{maximize}\quad &\sum_{p\in\mathcal D}a_p z_p\\
>  \text{subject to}\quad
>  &G\succeq0,\quad G\mathbf 1=0,\\
>  &\mathop{\mathrm{tr}}(L_{i,i+1}G)\le\ell_i^2\quad(0\le i\lt n),\\
>  &z_p\ge0,\qquad
>  \begin{pmatrix}\mathop{\mathrm{tr}}(L_pG)&z_p\\z_p&1\end{pmatrix}\succeq0
>  \quad(p\in\mathcal D).
> \end{aligned}
> ```
>
> An optimal $`G`$ has rank at most two. The exact dual formula is
>
> ```math
> \boxed{\quad
>  C=\min_{\substack{\mu_i\ge0,\ \lambda_p\gt 0\\
>  L_E(\mu)-L_D(\lambda)\succeq0}}
>  \left(\sum_i\mu_i\ell_i^2+
>        \sum_{p\in\mathcal D}\frac{a_p^2}{4\lambda_p}\right).
>  \quad}
> ```
>
> Both optima are attained. Positive semidefiniteness in the dual can equivalently be imposed only on $`\mathbf 1^\perp`$.

**Theorem** (Complete circulant formula) · `thm:circulant`

> For the preceding circulant demand,
>
> ```math
> \boxed{\qquad C(\mathbf 1,a)=\sum_{k=1}^{h}m_k a_k
>  \frac{\sin(k\pi/n)}{\sin(\pi/n)}.\qquad}
> ```
>
> The regular $`n`$\-gon of side one attains the maximum. If every source exponent is the same positive integer $`b`$, divide this value of $`C`$ by $`b`$.

**Corollary** (Binary demands with an obstruction invisible to every cut) · `cor:binary`

> Fix an integer $`q\ge2`$, put $`b_n=\lfloor n^2/4\rfloor`$, and define
>
> ```math
> \widehat U_{n,q}=\bigoplus_{i=0}^{n-1}E_{i,i+1}(q^{b_n}),\qquad
>  \widehat T_{n,q}=\bigotimes_{i\lt j}E_{ij}(q),\qquad
>  C_n=\frac{n}{4\sin^2(\pi/(2n))}.
> ```
>
> After every bipartite grouping of the parties there is an exact one-copy restriction from $`\widehat U_{n,q}`$ to $`\widehat T_{n,q}`$. Nevertheless their global rate and cost satisfy
>
> ```math
> \begin{aligned}
> \frac{b_n}{C_n}
>  &\le\mathcal R(\widehat U_{n,q}\to\widehat T_{n,q})
>  \le\frac{b_n+(n/2)\log_q n}{C_n},\\
>  \frac{C_n}{b_n+(n/2)\log_q n}
>  &\le c(\widehat U_{n,q},\widehat T_{n,q})
>  \le\frac{C_n}{b_n}.
> \end{aligned}
> ```
>
> For each fixed $`q`$, as $`n\to\infty`$,
>
> ```math
> \mathcal R(\widehat U_{n,q}\to\widehat T_{n,q})
>  =\frac{\pi^2}{4n}\left(1+O_q\!\left(\frac{\log n}{n}\right)\right),
>  \qquad
>  c(\widehat U_{n,q},\widehat T_{n,q})\sim\frac{4n}{\pi^2}.
> ```
>
> The best flattening rate bound is exactly
>
> ```math
> \widehat B_{n,q}
>  =\frac{\log_q(2q^{b_n}+n-2)}{b_n}
>  =1+O_q(n^{-2}),
>  \qquad
>  \frac{\widehat B_{n,q}}{
>  \mathcal R(\widehat U_{n,q}\to\widehat T_{n,q})}
>  \sim\frac{4n}{\pi^2}.
> ```
>
> The lower bound on the cost remains valid with exactly returned nonzero catalysts and subexponential common-diagonal assistance; the unassisted upper bound therefore gives the same leading cost even with these forms of assistance.

**Theorem** (Universal spanning-tree bound) · `thm:universal-linear`

> Over every field and for every $`q\ge2`$,
>
> ```math
> \mathcal R(U_q\to T_q)\ge\frac{\beta}{n-1}.
> ```
>
> For a fixed graph, budgets, and demands, $`B_q\to\beta`$ as $`q\to\infty`$, and consequently
>
> ```math
> \limsup_{q\to\infty}\frac{B_q}{\mathcal R(U_q\to T_q)}\le n-1.
> ```
>
> More quantitatively, with $`b_{\min}=\min_{e\in E}b_e`$,
>
> ```math
> \frac{B_q}{\mathcal R(U_q\to T_q)}
>  \le(n-1)\left(1+\frac{\log_q m}{b_{\min}}\right).
> ```
>
> If $`D(A)\le B(A)`$ for every cut, then already $`U_q^{\otimes(n-1)}\succeq T_q`$.

**Proposition** (An elementary sharpness benchmark) · `prop:path`

> For $`n=m+1\ge3`$ parties on a path, set
>
> ```math
> U_q^{\mathrm{path}}=\bigoplus_{i=0}^{m-1}E_{i,i+1}(q),\qquad
>  T_q^{\mathrm{end}}=E_{0,m}(q).
> ```
>
> Assuming the spectral inputs of Section \[sec:inputs\], the exact finite-$`q`$ rate and best flattening bound are
>
> ```math
> \mathcal R(U_q^{\mathrm{path}}\to T_q^{\mathrm{end}})
>  =\frac1m+\log_q m,\qquad
>  B_q^{\mathrm{path}}=\log_q(q+m-1).
> ```
>
> In particular their ratio tends to $`m=n-1`$ as $`q\to\infty`$.

<sub>Also in `paper/cyclic_conversion.tex`, not listed: 1 definition, 5 lemmas, 1 remark.</sub>

### tensor_order_universality

**Universal asymptotic tensor orders invisible under every proper grouping — An application of Euclidean spectral prices** — [`tensor_order_universality.tex`](packages/theoretical-computer-science/tensor_order_universality/tensor_order_universality.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/tensor_order_universality/README.md).

**Theorem** (Boolean-lattice universality) · `thm:main`

> Let $`\mathbb F`$ be any field, $`n\ge3`$, and $`m\ge1`$. There are explicit nonzero $`n`$\-tensors $`T_A`$, $`A\subseteq[m]`$, with entries in $`\lbrace 0,1\rbrace \subseteq\mathbb F`$ in standard bases, having the following properties.
>
> **1\.** All have the same local dimensions and are concise, i.e., their one-party flattening ranks equal those dimensions. Every proper grouping $`\pi`$ of $`[n]`$ yields linearly isomorphic tensors $`\pi(T_A)`$ for all $`A`$.
>
> **2\.** Write $`\mathcal R(U\to V)`$ for the unassisted asymptotic rate defined below. Then
>
> ```math
> \mathcal R(T_A\to T_B)=1\quad\Longleftrightarrow\quad A\supseteq B,
> ```
>
> while $`\mathcal R(T_A\to T_B)\lt 1`$ if $`A\not\supseteq B`$.
>
> **3\.** For distinct $`A,B`$, any integer $`a\ge1`$, and any nonzero $`n`$\-tensor $`C`$, there is no exact restriction
>
> ```math
> T_A^{\otimes a}\otimes C\ \succeq\ T_B^{\otimes a}\otimes C.
> ```
>
> **4\.** The strict rate obstructions in (2) survive arbitrary exactly returned catalysts, subexponential full-diagonal assistance, and geometric border restriction (also in combination).
>
> The claim uses the two cited results of \[euclid\] as input; its remaining proof is given here. A single construction, with integer multiplicities and binary wires, works in all characteristics.

**Corollary** (Arbitrary finite posets) · `cor:poset`

> At every fixed order $`n\ge3`$, every finite poset can be embedded in the rate-one asymptotic restriction order among tensors with isomorphic proper groupings. In particular there are arbitrarily large antichains of tensors with identical proper-grouping data and strict asymptotic rate loss in both directions.

**Corollary** (Quantum-state version) · `cor:quantum`

> Over $`\mathbb C`$ the family can be chosen to consist of unit vectors such that, for every proper grouping $`\pi`$, the states $`\pi(T_A)`$ are related by local unitaries on the grouped parties. The SLOCC restriction and rate conclusions of Theorem \[thm:main\] are unchanged. Consequently all spectra of reduced density matrices of every bipartition are identical.

**Proposition** (Positivity-to-conversion transfer) · `prop:transfer`

> Let $`h\in\mathbb Z[x_e]`$ be arbitrary and $`P=Dh`$. Define $`U=\mathsf T(2+P^+)`$ and $`V=\mathsf T(2+P^-)`$. These tensors have identical local dimensions and isomorphic proper groupings. Moreover
>
> ```math
> \mathcal R(U\to V)=1
>  \quad\Longleftrightarrow\quad
>  h(w)\ge0\ \text{for every spectral wire vector }w\text{ with all }w_e\gt 1.
> ```
>
> If the inequality fails at one such vector then $`\mathcal R(U\to V)\lt 1`$. Both tensors contain $`\Delta_n(2)`$ as a restriction.

<sub>Also in `tensor_order_universality.tex`, not listed: 5 lemmas.</sub>

### tensor_spectrum_conversion_gap

**An unbounded gap beyond non-crossing tensor spectra — Sharp-order multipartite conversion costs invisible to every tripartite coarsening** — [`paper.tex`](packages/theoretical-computer-science/tensor_spectrum_conversion_gap/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/tensor_spectrum_conversion_gap/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Input EP, OpenAI \[EP, Theorem 1.1\]) `inp:ep`.

**Theorem** (Main separation) · `thm:main`

> Let $`d\geq2`$, let $`k=2\lceil\sqrt d/2\rceil`$, $`N=k^d`$, $`h=N/2`$, and $`q=2^d`$. There exist a finite family $`\mathcal M`$ of perfect matchings on $`N`$ parties, with $`L=|\mathcal M|\leq 3^N+2`$, and an antipodal matching $`M_*`$, such that
>
> ```math
> S=\bigoplus_{M\in\mathcal M}P_M(q),\qquad T=P_{M_*}(q)
> ```
>
> satisfy the following over every field.
>
> **1\.** For every compatible family $`\mathcal B`$ of cuts, a *single* $`M\in\mathcal M`$ saturates every cut in the family, that is, $`\mathop{\mathrm{cut}}_M(A)=\min(|A|,N-|A|)`$ for each $`A\mid A^c`$ in $`\mathcal B`$. Hence $`\mathop{\mathrm{rank}}_A S\geq \mathop{\mathrm{rank}}_A T`$ for every cut and $`f(S)\geq f(T)`$ for every spectral point satisfying \[eq:tree\].
>
> **2\.** For every partition of the parties into at most three nonempty groups, after merging each group into a superparty the resulting tensors satisfy $`S_{\rm merged}\succeq T_{\rm merged}`$, exactly, without tensor powers.
>
> **3\.** $`S^{\otimes 2k}\succeq T`$. In particular $`c(S,T)\leq 2k`$.
>
> **4\.** Assuming Euclidean prices (Input \[inp:ep\]), if $`C`$ is any nonzero catalyst on these parties and $`R\geq1`$, then
>
> ```math
> S^{\otimes m}\otimes C\otimes\Delta_X(R)\succeq T^{\otimes n}\otimes C
>  \quad\Longrightarrow\quad
>  m(\log_2 L+dhC_0/W)+\log_2 R\geq ndh\mu/W,
> ```
>
> where $`W=d(1-1/k)`$, $`C_0=1+\sqrt{2\ln6}`$, and $`\mu`$ is the mean Euclidean length of the antipodal matching. In particular $`\mu\geq\sqrt d/4`$ and
>
> ```math
> \frac{\sqrt d}{4(C_0+2\log_2 3+1)}\ \leq\ c(S,T)\ \leq\ 2k.
> ```
>
> The same lower bound holds for asymptotic protocols with arbitrary exactly returned catalysts and $`\log R=o(n)`$, for each fixed $`d`$.
>
> Consequently $`c(S,T)=\Theta(\sqrt d)=\Theta(\sqrt{\ln N/\ln\ln N})`$ along these party counts, and the same order holds for the assisted cost described above.

**Proposition** (Uniform cut-compatible matching cost) · `prop:cheap`

> For any partition of the grid into two or three classes each of size at most $`h=N/2`$, there is a perfect matching using only interclass edges, with mean length at most
>
> ```math
> C(d,k)=\sqrt{2\ln6}+\sqrt d/k.
> ```
>
> In particular $`C(d,k)\leq C_0`$ when $`k\geq\sqrt d`$.

**Proposition** (Four-party crossing example) · `prop:square`

> Label the vertices of a unit square $`1,2,3,4`$ cyclically. Let
>
> ```math
> S=P_{\lbrace 12,34\rbrace }(q)\oplus P_{\lbrace 14,23\rbrace }(q),\qquad
>  T=P_{\lbrace 13,24\rbrace }(q).
> ```
>
> All compatible-cut tests and every grouping into at most three parties pass exactly as in Theorem \[thm:main\]. Under EP, every exact catalytic conversion $`S^{\otimes m}\to T^{\otimes n}`$ obeys
>
> ```math
> \frac mn\geq \frac{\sqrt2\log_2 q}{1+\log_2 q}.
> ```
>
> In particular one copy is insufficient for every integer $`q\geq6`$, and the bound tends to $`\sqrt2`$ as $`q\to\infty`$.

**Proposition** (Optimal geometric scale for the grid) · `prop:opt`

> Fix $`X_{d,k}`$ with even $`k`$, the antipodal target $`M_*`$, and a common integer $`q\gt 1`$. Suppose a finite direct sum of matching tensors dominates every flattening rank of the target at the exponent level as $`q\to\infty`$ (the family of matchings is fixed in this limit). Then at least one source matching has mean length at least $`1/2`$. Consequently for the grid Euclidean spectral witness the ratio $`\log F_X(T)/\log F_X(S)`$ is at most $`2\mu\leq2\sqrt d`$ for all $`q\gt 1`$.

Stated in the paper but not proved there:

**Theorem** (Input EP, OpenAI \[EP, Theorem 1.1\]) · `inp:ep`

> On any finite set of distinct points $`X`$ in a real Hilbert space, with positive diameter, over any field there is a spectral point $`F_X`$ on tensors with parties $`X`$. It is nonnegative, monotone under restrictions, multiplicative under partywise products, additive under direct sums, and normalized on the tensor unit and the zero tensor. For every pair of distinct sites $`u,v`$ and integer $`q\geq1`$,
>
> ```math
> F_X(E_{uv}(q))=q^{\lVert u-v\rVert_2/W(X)},\qquad F_X(\Delta_X(q))=q,
> ```
>
> where $`W(X)=\sqrt{2\pi}\,\mathbb E\max_{x\in X}\langle g,x\rangle`$ for standard Gaussian $`g`$ in the ambient finite-dimensional Euclidean space, and $`\Delta_X(q)=\sum_{j=1}^q\bigotimes_{x\in X}e_j`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 5 lemmas, 1 remark.</sub>

### three_player_equilibrium

**The Three-Player Threshold for Rational Symmetric Nash Equilibria — Undecidability in anonymous common-payoff games, with a known real equilibrium** — [`paper.tex`](packages/theoretical-computer-science/three_player_equilibrium/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/three_player_equilibrium/README.md).

**Theorem** (Three-player rational-equilibrium universality) · `thm:main`

> Given $`s\ge1`$ polynomials $`q_1,\ldots,q_s\in\mathbb Z[Y_1,\ldots,Y_n]`$ of degree at most two, $`n\ge1`$, and rational $`0\lt \epsilon\le1`$, $`0\lt \eta\le1/4`$, one can construct in polynomial time an anonymous three-player common-payoff game $`A`$ with
>
> ```math
> N=n+2s+18
> ```
>
> actions, satisfying the following properties.
>
> **1\.** All its pure payoffs are in $`[1/2-\eta,1/2+\eta]`$.
>
> **2\.** Every rational symmetric equilibrium $`p`$ has full support and $`\max_i|Np_i-1|\lt \epsilon`$. Every such equilibrium has expected payoff exactly $`1/2`$.
>
> **3\.** A symmetric real equilibrium $`p^*\in\mathbb Q(\sqrt2)^N`$ is supplied explicitly, with the same support, near-uniformity and payoff properties, independently of the coefficients of the $`q_i`$ (for fixed dimensions and $`\epsilon`$).
>
> **4\.** There is a rational decoding map on $`\mathcal E_{\mathbb Q}(A)`$ onto $`\lbrace Y\in\mathbb Q^n:q_1(Y)=\cdots=q_s(Y)=0\rbrace`$, with infinite fibers over every point. In particular the game has a rational symmetric equilibrium if and only if the input has a rational zero.
>
> The construction and these conclusions are unconditional.

**Corollary** (Sharp player threshold) · `cor:threshold`

> Accept OpenAI family 004, as recorded in the ProveIt web catalog \[h10\], including its quadratic feasibility degree theorem. Then, for any fixed rational $`\epsilon,\eta`$ in the indicated ranges, rational symmetric Nash equilibrium existence in rational anonymous three-player common-payoff games is undecidable, even on the promised family of Theorem \[thm:main\] with $`p^*`$ supplied. The problem has Turing degree $`0'`$ (on this promised family, in the promise-oracle sense, and without promises in the whole game class). In contrast every rational anonymous two-player common-payoff game has a rational symmetric equilibrium. Thus three is the smallest number of players for this decision problem.

**Corollary** (Height and approximation) · `cor:height`

> Under the same arithmetic input, no total computable function of the bit length of the explicit game tensor bounds the smallest common denominator of a rational symmetric equilibrium, even on soluble instances of the promised family. In contrast, given any positive rational $`\delta`$, a rational symmetric $`\delta`$\-equilibrium of any game in the promised family can be produced in polynomial time in the input length and $`\log(1/\delta)`$ for $`0\lt \delta\le1`$, using the supplied $`p^*`$.

**Theorem** (Guarded cubic classification) · `thm:class`

> The rational symmetric equilibria of the tensor polarized from $`P`$ are exactly
>
> ```math
> v_i=1/N,\quad T=M/N,\quad
>  \xi=(rX,0,0),\quad X\in C(\mathbb Q),
> ```
>
> where the $`u_j`$ are reconstructed from $`T`$ and $`\xi`$. At each such point $`P=0`$ and $`\nabla P=0`$. The same recipe produces a real equilibrium from any $`X\in C(\mathbb R)`$.

**Theorem** (Marked rational-locus universality) · `thm:marked`

> Let $`W\subseteq\mathbb Q^\ell`$ be Diophantine over $`\mathbb Q`$ with an existential polynomial presentation and the promise $`\lVert y\rVert\le1/4`$ for every $`y\in W`$. For any $`\epsilon,\eta`$ as above there is a three-player game satisfying the support, payoff and witness promises of Theorem \[thm:main\], with $`\ell`$ designated action coordinates and an explicit rational affine projection $`\pi`$, such that
>
> ```math
> \pi(\mathcal E_{\mathbb Q}(A))=W,\qquad
>  \pi(\overline{\mathcal E_{\mathbb Q}(A)})=\overline W.
> ```
>
> Every fiber above a rational point of $`W`$ is infinite.

**Corollary** (Fractal equilibrium closure, with additional catalog premise) · `cor:fractal`

> Accept also the fractal rational-point closure statement used in the four-player source \[four\], including its stated Diophantine integer-definability premise. Then there exists a single finite rational three-player anonymous common-payoff game with continuum-many connected components in the closure of its rational symmetric equilibrium vectors, and a designated action whose probability supremum over those vectors has Turing degree $`0'`$.

<sub>Also in `paper.tex`, not listed: 5 lemmas, 1 remark.</sub>

### three_player_team_games

**The Three-Player Threshold for Rational Symmetric Nash Equilibria — Cubic team-game universality with rational interiority and nearly uniform real equilibria** — [`paper.tex`](packages/theoretical-computer-science/three_player_team_games/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/three_player_team_games/README.md).

**Theorem** (Cubic equilibrium universality) · `main`

> Given a nonempty list of integral quadratics $`q_1,\ldots,q_h`$ in $`n\ge1`$ variables (degree at most two), and rational $`0\lt \epsilon\le1`$, $`0\lt \eta\le1/4`$, one can effectively construct an anonymous identical-payoff three-player game $`A`$ and an explicit interior symmetric equilibrium $`p^*\in\mathbb Q(\sqrt2)^N`$ such that:
>
> **1\.** All pure payoffs lie in $`[1/2-\eta,1/2+\eta]`$.
>
> **2\.** Every real symmetric equilibrium $`p`$ satisfies $`\mathop{\mathrm{TV}}(p,\bar p)\lt \epsilon`$ and has support of size at least $`(1-\epsilon/8)N`$, where $`\mathop{\mathrm{TV}}(p,q)=\tfrac12\lVert p-q\rVert_1`$.
>
> **3\.** Every rational symmetric equilibrium has full support, satisfies $`\max_i|Np_i-1|\lt \epsilon`$, and has expected payoff $`1/2`$.
>
> **4\.** There is an effective rational decoding map $`\mathcal E_{\mathbb Q}(A)\to\lbrace Y\in\mathbb Q^n:q_1(Y)=\cdots=q_h(Y)=0\rbrace`$ that is onto, with infinite fibers. In particular rational equilibrium existence is exactly equivalent to rational feasibility.
>
> **5\.** $`p^*`$ depends only on $`n,h,\epsilon`$ (not on the coefficients), has payoff $`1/2`$, and is irrational. The global symmetric welfare maximum is strictly greater than $`1/2`$; no rational symmetric equilibrium attains it.
>
> The construction has polynomial bit complexity in the explicit quadratic-list input for fixed $`\epsilon,\eta`$; more generally the cost is polynomial in the input bit length, tolerance bit lengths and $`1/\epsilon`$. The whole payoff tensor may be produced in this bound.

**Corollary** (Sharp player threshold and unbounded heights) · `undec`

> Accept OpenAI family 004 as catalogued in the ProveIt `web` directory \[h10\]. For any fixed tolerances as above, rational symmetric equilibrium existence in the promised three-player games is undecidable. Under the same source's degree refinement it has Turing degree $`0'`$ in the promise-oracle sense. No total computable function of the explicit game-description length bounds the smallest common denominator of a rational equilibrium on positive instances. In contrast every two-player symmetric rational game has a rational symmetric equilibrium. For all fixed player counts $`r\ge3`$, undecidability holds in anonymous identical-payoff games (with the analogous promises).

**Theorem** (Marked universality) · `marked`

> Suppose $`S\subseteq\mathbb Q^\ell\cap\lbrace z:\lVert z\rVert\le1/4\rbrace`$ is given by an existential rational polynomial presentation, with the indicated boundedness promise. The construction can preserve its marked coordinates: there exist a game with the preceding promises, a rational $`r_0\gt 0`$, and designated action indices $`J=(j_1,\ldots,j_\ell)`$ such that
>
> ```math
> \pi(p)=r_0^{-1}(p_{j_1}-1/N,\ldots,p_{j_\ell}-1/N),\qquad
> \pi(\mathcal E_{\mathbb Q}(A))=S,\quad
> \pi(\overline{\mathcal E_{\mathbb Q}(A)})=\overline S.
> ```
>
> Every nonempty rational fiber is infinite. The rational equilibrium closure is taken in the full simplex, not merely its interior.

**Proposition** · `locus`

> The rational constrained stationary points of $`F`$ on $`\Delta_N`$ are exactly the points in affine coordinates
>
> ```math
> \tau=0,\qquad g=0,\qquad x=r_0X,\quad X\in C(\mathbb Q).
> ```
>
> Every such point is interior and has $`F=0`$. The same formula with the explicit $`X^*`$ of Lemma \[compact\] gives an interior real constrained stationary point independent of the input coefficients.

**Corollary** (Fixed action count, under the stronger arithmetic input) · `fixed`

> Assume additionally the Diophantine definition of $`\mathbb Z`$ in $`\mathbb Q`$ cited by the octic package \[octic,BB\]. For any fixed $`\epsilon,\eta`$, there is a fixed action count $`N_0`$ and a computable sequence of three-player games with exactly $`N_0`$ actions, all satisfying Theorem \[main\], whose rational-symmetric-equilibrium existence index set is many-one equivalent to the halting set.

**Corollary** (Fractal rational equilibrium closure) · `fractal`

> Accept also the octic package's fractal rational-point theorem, including its extra Diophantine integer-definition premise \[octic,four\]. For any fixed tolerances, one finite three-player anonymous rational team game with the promises of Theorem \[main\] has a nonempty rational equilibrium closure with exactly continuum-many connected components and a coordinate supremum of Turing degree $`0'`$. The closure is not a computable compact set in the Hausdorff-net representation.

**Theorem** (Cubic maxima on a simplex) · `rigid`

> Let $`F`$ be a polynomial of degree at most three on a simplex. If all its first-order constrained stationary points are interior, its global maximizer is unique. More generally, if two distinct interior points are local maxima, the polynomial is constant on the line through them (restricted to the affine hyperplane). In particular two distinct interior global maxima force a boundary global maximum, which is itself a constrained stationary point.

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

### tree_tensor_activation

**Exact tensor extraction on trees** — [`paper.tex`](packages/theoretical-computer-science/tree_tensor_activation/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/tree_tensor_activation/README.md).

**Theorem** (Exact powers of a tree library) · `thm:tree-exact`

> For every integer $`n\ge1`$, put
>
> ```math
> B_n=
>  \sum_{\substack{n_1,\ldots,n_s\ge0\\n_1+\cdots+n_s=n}}
>  \binom{n}{n_1,\ldots,n_s}
>  \left(\prod_{j=1}^s a_j^{n_j}\right)
>  \min_{e\in E}\prod_{j=1}^s q_{je}^{n_j}.
> ```
>
> Then
>
> ```math
> Q(X^{\otimes n})=\mathop{\mathrm{PR}}(X^{\otimes n})=B_n.
> ```
>
> The restriction witnessing $`Q(X^{\otimes n})\ge B_n`$ uses only matrices with entries zero and one, and uses no limiting operation.

**Theorem** (Exact asymptotic rate and dual formula) · `thm:tree-rate`

> The asymptotic subrank of $`X`$ satisfies
>
> ```math
> \begin{aligned}
> \widetilde Q(X)
>  &=\lim_{n\to\infty}Q(X^{\otimes n})^{1/n}=e^\Phi\\
>  &=\min_{\lambda\in\Delta_E}
>        \sum_{j=1}^s a_j\prod_{e\in E}q_{je}^{\lambda_e}.
> \end{aligned}
> ```
>
> All extrema in these formulas are attained.

**Corollary** (All powers and the first activation) · `cor:tree-delay`

> For all $`n\ge1`$,
>
> ```math
> Q(X_{T,q}^{\otimes n})=
>  \sum_{n_1+\cdots+n_m=n}
>      \binom n{n_1,\ldots,n_m}q^{\min_i n_i}.
> ```
>
> In particular,
>
> ```math
> \begin{aligned}
> Q(X_{T,q})&=m &&(m\ge2),\\
>  Q(X_{T,q}^{\otimes n})&=m^n &&(1\le n\lt m),\\
>  Q(X_{T,q}^{\otimes m})&=m^m+m!(q-1),\\
>  \widetilde Q(X_{T,q})&=m q^{1/m}.
> \end{aligned}
> ```

**Theorem** (Periodic leading constant) · `thm:tree-prefactor`

> For every residue $`r\in\lbrace 0,\ldots,m-1\rbrace`$, as $`n\to\infty`$ with $`n\equiv r\pmod m`$,
>
> ```math
> Q_n\sim c_{m,q,r}\,n^{-(m-1)/2}C^n,
> ```
>
> where the positive constant is
>
> ```math
> c_{m,q,r}
>  =\frac{m^{m/2}}{(2\pi)^{(m-1)/2}}q^{-r/m}
>    \sum_{s=0}^{\infty}q^{-s}A_m(ms+r).
> ```
>
> Consequently $`Q_n/C^n\to0`$, although $`Q_n^{1/n}\to C`$.

**Proposition** (A quantitative catalyst interval) · `prop:catalyst-interval`

> Let $`Y`$ be any nonzero tensor with $`c=\widetilde Q(Y)\gt 1`$. Then every integer $`d\lt c`$ can be extracted with a catalyst, and every catalytically extractable integer satisfies $`d\le c`$. Thus if $`c`$ is not an integer, the maximum catalytically extractable integer is exactly $`\lfloor c\rfloor`$. If $`c`$ is an integer, the maximum lies in $`\lbrace c-1,c\rbrace`$.

**Corollary** (Exact catalytic subrank of every switch power) · `cor:tree-catalytic-exact`

> Let $`m\ge2`$ and $`q\ge2`$. Put $`c=mq^{1/m}`$. For every $`s\ge1`$, the largest integer $`d`$ such that a nonzero finite catalyst $`C`$ permits $`X_{T,q}^{\otimes s}\otimes C\ge\Delta_V(d)\otimes C`$ is
>
> ```math
> Q_{\mathrm{cat}}(X_{T,q}^{\otimes s})=\lceil c^s\rceil-1.
> ```
>
> Equivalently, a positive integer $`d`$ is catalytically attainable if and only if $`d^m\lt m^{sm}q^s`$, a criterion involving integer arithmetic only.

**Proposition** (Catalyst rank versus distance from the boundary)

> If a nonzero finite tensor $`K`$ catalyzes $`X^{\otimes s}\ge\Delta(D)`$, put $`\eta=\log(c^s/D)\gt 0`$, using natural logarithms. Then
>
> ```math
> \mathop{\mathrm{R}}(K)\ge
>  \frac{s^\beta}{B}\sup_{t\in\mathbb Z_{\ge1}}t^\beta e^{-\eta t}.
> ```
>
> If $`\eta\le\beta/2`$, this implies
>
> ```math
> \mathop{\mathrm{R}}(K)\ge
>  \frac{e^{-\beta}}{B}\left(\frac{s\beta}{2\eta}\right)^\beta.
> ```
>
> In particular, along sufficiently large positive multiples $`s`$ of $`m`$, every catalyst attaining the optimal integer $`D=c^s-1`$ has
>
> ```math
> \mathop{\mathrm{R}}(K)\ge b_{m,q}\,s^\beta c^{s\beta}
> ```
>
> for a constant $`b_{m,q}\gt 0`$ independent of $`s`$ and $`K`$.

**Theorem** (A complete flattening profile does not determine the rate) · `thm:identical-flattenings`

> For every integer $`n\ge1`$, the three nontrivial flattening ranks of both $`X_q^{\otimes n}`$ and $`Y_q^{\otimes n}`$ are
>
> ```math
> ((q+1)^n,(2q)^n,(q+1)^n).
> ```
>
> Nevertheless,
>
> ```math
> \begin{aligned}
> Q(X_q^{\otimes n})
>    &=\sum_{k=0}^n\binom nk q^{\min(k,n-k)},&
>  \widetilde Q(X_q)&=2\sqrt q,\\
>  Q(Y_q^{\otimes n})&=(q+1)^n,&
>  \widetilde Q(Y_q)&=q+1.
> \end{aligned}
> ```
>
> Moreover,
>
> ```math
> Q_{\rm cat}(X_q^{\otimes n})=\lceil(2\sqrt q)^n\rceil-1,
>  \qquad Q_{\rm cat}(Y_q^{\otimes n})=(q+1)^n.
> ```
>
> The ratio of the two asymptotic subranks tends to infinity as $`q`$ grows.

**Theorem** (Complete coordinatewise minimal boundary) · `thm:minimal-spectrum`

> For every tree $`T`$ and every field,
>
> ```math
> \mathcal E_T\subseteq
>  \lbrace \alpha\in[0,1]^E:\ \textstyle\sum_e\alpha_e\ge1\rbrace ,
>  \qquad
>  \lbrace \lambda\in[0,1]^E:\ \textstyle\sum_e\lambda_e=1\rbrace
>        \subseteq\mathcal E_T.
> ```
>
> Consequently the coordinatewise minimal elements of $`\mathcal E_T`$ are exactly the full edge simplex $`\lbrace \lambda\ge0:\sum_e\lambda_e=1\rbrace`$.

<sub>Also in `paper.tex`, not listed: 2 lemmas.</sub>

### universal_tensor_sources

**Universal under Every Coarse View — Quantitative obstructions to tensor conversion, an exact spectral optimum, and the size of universal matching libraries** — [`paper.tex`](packages/theoretical-computer-science/universal_tensor_sources/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/universal_tensor_sources/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Accepted input: Euclidean prices \[EP\]) `thm:EP`.

**Theorem** (Universal source and finite conversion obstruction) · `thm:finite`

> Let $`d\ge1`$, let $`k\ge2`$ be even, and let $`r,q\ge2`$ be integers. There is an explicitly specified list $`\mathcal M`$ of perfect matchings on $`X_{d,k}`$, with repetitions permitted, such that
>
> ```math
> L=|\mathcal M|\le r^{2N}+2,\qquad
>  S=\bigoplus_{M\in\mathcal M}P_M(q)
> ```
>
> has the following properties over every field $`\mathbb F`$.
>
> **(i)** **Universality after grouping.** For every perfect matching $`M`$ and every partition $`\pi`$ into at most $`r`$ nonempty groups,
>
> ```math
> \mathcal G_{\pi}(S)\succeq\mathcal G_{\pi}(P_M(q)).
> ```
>
> In fact, one component $`P_{M'}(q)`$ of $`S`$ becomes isomorphic to $`P_M(q)`$ after grouping, by permutations of the original factors within each group.
>
> **(ii)** **Exact global upper bound.** $`S^{\otimes 2k}\succeq T`$, using maps with entries zero or one over $`\mathbb F`$.
>
> **(iii)** **Finite lower bound with assistance.** Assume the Euclidean-price input in \[thm:EP\]. Let $`K`$ be an algebraic closure of $`\mathbb F`$, let $`Z`$ be any nonzero tensor on the same parties over $`K`$, and let $`m\ge0`$, $`n\ge1`$, $`R\ge1`$ be integers. If
>
> ```math
> S_K^{\otimes m}\otimes Z\otimes\Delta_X(R)
>        \succeq_{\mathrm b} T_K^{\otimes n}\otimes Z,
> ```
>
> then
>
> ```math
> m\left(C_{d,k,r}+\frac{W\log_2 L}{h\log_2 q}\right)
>        +\frac{W\log_2 R}{h\log_2 q}\ \ge\ n\mu.
> ```
>
> Here $`\Delta_X(R)=\sum_{j=1}^R\bigotimes_{x\in X}e_j`$ shares one common label among all parties. The same catalyst $`Z`$ is returned in \[eq:conversion\]; its dimension is unrestricted.
>
> The mean length of every source matching is at most $`C_{d,k,r}`$, and $`\mu\ge\sqrt d/2`$. The source has local dimension $`Lq`$ at each original party, while each target matching has local dimension $`q`$.

*Proof uses an imported input. Parts (i) and (ii) elementary; part (iii) lower bound completed in the evaluation subsection using the accepted Euclidean-price theorem.*

**Corollary** (Quantitative obstruction at growing arity) · `cor:main`

> For integers $`r\ge2`$ and $`d\ge4t`$, where $`t=\lceil\log_2r\rceil`$, set
>
> ```math
> \alpha=\sqrt{d/t},\qquad
>  k=2\left\lceil\alpha/2\right\rceil,\qquad
>  N=k^d,\qquad q=(2r)^{4d}.
> ```
>
> The tensors in \[thm:finite\] satisfy
>
> ```math
> \boxed{\quad
>   \frac18\sqrt{\frac d{\lceil\log_2r\rceil}}
>   \ \le\ c_{\mathrm{ab}}(S,T)\ \le\ c_{\mathrm{ex}}(S,T)
>   \ \le\ 2k\ \le\ 4\sqrt{\frac d{\lceil\log_2r\rceil}}.
>  \quad}
> ```
>
> Here $`c_{\mathrm{ex}}`$ is the asymptotic number of source copies per target copy under exact restrictions over $`\mathbb F`$. The smaller cost $`c_{\mathrm{ab}}`$ allows border restriction over $`K`$, arbitrary exactly returned catalysts depending on the number of target copies, and assistance $`\Delta_X(R_n)`$ with $`\log_2R_n=o(n)`$. Every grouping into at most $`r`$ parties still admits the one-copy conversions of \[thm:finite\]\(i).

*Proof uses an imported input. Proved by parameter substitution into the finite theorem, which relies on the accepted Euclidean-price input.*

**Corollary** (Polynomially many groups can miss any prescribed factor) · `cor:polynomial`

> Fix an even integer $`k\ge2`$. For each integer $`u\ge1`$, take
>
> ```math
> r=2^u,\qquad d=u k^2,\qquad N=k^{u k^2},\qquad
> \delta_k=\frac1{k^2\log_2 k},\qquad q=(2r)^{4d}.
> ```
>
> Use the tensors $`S,T`$ of \[cor:main\]. Then $`r=N^{\delta_k}`$ exactly, every grouping into at most $`N^{\delta_k}`$ groups admits all matching targets from one source copy, and
>
> ```math
> k/8\le c_{\mathrm{ab}}(S,T)\le c_{\mathrm{ex}}(S,T)\le2k.
> ```
>
> Consequently, for every $`A\gt 0`$, choosing an even $`k\gt 8A`$ gives infinitely many party counts for which all these grouped conversions exist but the true global cost exceeds $`A`$. The positive exponent $`\delta_k`$ depends on $`A`$.

*Proof uses an imported input. Proved by substitution into the growing-arity corollary; depends on the accepted Euclidean-price theorem.*

**Proposition** (Short realization of every color profile) · `prop:profile`

> Fix a coloring $`\sigma:X\to[r]`$ and any target perfect matching $`M`$. There is a perfect matching $`M'`$ with exactly the same numbers of edges of every unordered color type $`\lbrace a,b\rbrace`$, including $`a=b`$, such that
>
> ```math
> \mathop{\mathrm{len}}(M')/h\le C_{d,k,r}.
> ```
>
> The two matching tensors become isomorphic after grouping by $`\sigma`$.

**Corollary** (An exponential assistance cost below the bound) · `cor:tax`

> Under \[eq:parameters\], if a finite conversion \[eq:conversion\] uses $`m/n\le\alpha/16`$, then
>
> ```math
> \log_2R\ge\frac{nh\sqrt d\log_2q}{4W}
>              \ge\frac{nN\log_2q}{8\sqrt d}.
> ```
>
> Thus a protocol in this range cannot hide its deficit in a subexponential common-diagonal resource, regardless of the returned catalyst's size.

**Theorem** (Exact minimum fine-grid price under one coarse test) · `thm:sharp`

> Let $`k`$ be even, $`q\ge2`$, and $`W=d(1-1/k)\ge2s`$. Let $`T=P_{M_*}(q)`$ be the reflection target. Among all nonempty finite direct sums
>
> ```math
> U=\bigoplus_{M\in\mathcal F}P_M(q)
> ```
>
> whose grouped tensors satisfy $`\mathcal G_{\pi_s}(U)\succeq\mathcal G_{\pi_s}(T)`$, the exact minimum is
>
> ```math
> \min_U H_X(U)=\frac{h\sqrt s}{2}\log_2q.
> ```
>
> The same lower bound follows from only the corresponding coarse Euclidean spectral inequality, and therefore also holds for border or exactly catalytic grouped conversion. The minimum is attained by a single matching tensor.
>
> Consequently the original-grid Euclidean certificate for conversion to $`T`$ obeys
>
> ```math
> \frac{\log F_X(T)}{\log F_X(U)}
>  =\frac{H_X(T)}{H_X(U)}\le\frac{2\mu}{\sqrt s}.
> ```
>
> Equality is attained within the class passing this particular grouping.

**Corollary** (Optimal order of the matching-source witness) · `cor:witnessorder`

> Suppose a switched matching source on this grid passes every grouping into at most $`r`$ groups. If $`s=\lfloor\log_2r\rfloor\ge1`$ and $`d\ge4s`$, then
>
> ```math
> \frac{H_X(T)}{H_X(U)}\le2\sqrt{d/s}.
> ```
>
> Thus the $`\Theta(\sqrt{d/\log r})`$ strength achieved by the construction is optimal in order for the original-grid Euclidean certificate among such sources, independently of the alphabet and number of components.

**Theorem** (Exact counting lower bound for component universality) · `thm:count`

> Let $`N=2h`$, let $`r\ge2`$ be even with $`r\mid N`$, and put $`a=N/r`$. Suppose a family $`\mathcal F`$ of perfect matchings has the following property: for every grouping into $`r`$ groups of $`a`$ vertices and every matching target, some single tensor $`P_M(q)`$ with $`M\in\mathcal F`$ restricts to the target after grouping, for a fixed $`q\ge2`$. Then
>
> ```math
> |\mathcal F|\ge
>        \left\lceil\frac{(N-1)!!}{(a!)^{r/2}}\right\rceil.
> ```
>
> In particular,
>
> ```math
> \ln|\mathcal F|\ge\frac N2\ln r-O(r\ln(N+1)).
> ```
>
> When $`r\ln N=o(N\ln r)`$, the upper bound $`r^{2N}+2`$ from the construction and this lower bound have the same order in their logarithms: $`\ln|\mathcal F|=\Theta(N\ln r)`$ for a smallest such universal library.

Stated in the paper but not proved there:

**Theorem** (Accepted input: Euclidean prices \[EP\]) · `thm:EP`

> For every field and every finite set $`Y`$ of distinct Euclidean points with positive diameter, there is a spectral point $`F_Y`$ satisfying
>
> ```math
> F_Y(E_{xy}(q))=q^{\left\lVert x-y\right\rVert_2/W(Y)},\qquad
>  F_Y(\Delta_Y(q))=q,
> ```
>
> where a wire has one-dimensional factors at unused sites, and
>
> ```math
> W(Y)=\sqrt{2\pi}\,\mathbb E\max_{y\in Y}\langle g,y\rangle
> ```
>
> for a standard Gaussian $`g`$ in the affine span after a translation. Equivalently, $`H_Y(A)=W(Y)\log_2F_Y(A)`$ is an additive price on tensor products, and a $`q`$\-valued wire costs its Euclidean length times $`\log_2q`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

### weighted_counting_transfer

**Exact weighted counting without a weight-bit blowup — Digit-sum compilation, dense hard constraints, and postselected quantum simulation** — [`paper.tex`](packages/theoretical-computer-science/weighted_counting_transfer/paper.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/weighted_counting_transfer/README.md).

**Theorem** (Main weighted-counting transfer) · `thm:main`

> Assume the uniform exact counting theorem AF-E01 stated in Section \[sec:input\]. There is one deterministic algorithm, for each fixed $`k,r`$, computing \[eq:Z\] as an exact reduced rational in bit time
>
> ```math
> L^{O_{k,r}(1)}2^{O_{k,r}(U b_L^2\log\log U/\sqrt{\log U})}.
> ```
>
> The same algorithm handles arbitrary signed integer weights, with no lower bound on a nonzero value of $`Z`$. For $`L\le(n+s+16)^A`$ with fixed $`A`$, the bound becomes
>
> ```math
> L^{O_{k,r,A}(1)}2^{O_{k,r,A}((n+s+16)(\log\log(n+s+16))^3/\sqrt{\log(n+s+16)})}.
> ```

**Corollary** (Dense hard constraints with arbitrary fugacities) · `cor:hardcore`

> For any simple graph $`G=(V,E)`$ on $`n`$ vertices, with explicitly given rational $`u_v,v_v`$ (possibly negative or zero), the exact multivariate hard-core partition function
>
> ```math
> \sum_{S\subseteq V\ \mathrm{independent}}\prod_{v\in S}v_v\prod_{v\notin S}u_v
> ```
>
> is computable within \[eq:simple\] with $`s=n`$, if the encoding length is polynomial in $`n`$. The same holds for any fixed finite spin alphabet and arbitrary explicitly described bounded-arity hard constraints, with a linear number of arbitrary rational local soft factors. All one-site and pair marginals, when weights are nonnegative and the total is nonzero, and exact samples are obtainable within the same exponential factor; sampling is randomized with an expected polynomial additional cost.

**Corollary** (Exact profile with dense hard constraints) · `cor:profile`

> Under the same assumptions, let $`c_j(x|_{I_j})`$ be integer local statistics with absolute values bounded by $`P=\mathop{\mathrm{poly}}(n+s+L)`$ and let $`f_j`$ be signed rational local weights as above. The entire profile
>
> ```math
> A_t=\sum_{x:F(x),\ \sum_j c_j(x|_{I_j})=t}\prod_j f_j(x|_{I_j}),\qquad |t|\le sP,
> ```
>
> is computed within \[eq:main\] applied to a polynomially enlarged encoding. In the polynomial-length regime the simplified exponent \[eq:simple\] is unchanged up to constants. A fixed number of local statistics has an analogous joint profile if the product of their ranges is polynomially bounded.

**Corollary** (Weighted sums over explicitly presented finite fields) · `cor:finite`

> The same exponential bound holds over an explicitly presented finite field $`\mathbb F_p[T]/(h(T))`$, where $`p`$ is prime and $`h`$ is monic irreducible. The field characteristic and extension degree may vary with the input, provided all coefficients of $`h`$ and the factor entries are explicitly encoded in the power basis. The complete input length is enlarged polynomially, but the parameter $`n+s`$ is unchanged. In particular, $`L=\mathop{\mathrm{poly}}(n+s+16)`$ permits fields of exponentially large cardinality.

**Theorem** (Dense-projection simulation) · `thm:quantum`

> Assuming AF-E01, a deterministic classical algorithm computes exactly
>
> ```math
> W(a)=\sum_{y:y|_S=a}|\langle y|\psi\rangle|^2
> ```
>
> for any specified computational-basis output restriction $`a`$ on a subset $`S`$ of wires. It also computes any fixed-output amplitude exactly. If $`L\le(g+16)^A`$, for fixed $`A`$, the bit time is
>
> ```math
> L^{O(1)}2^{O_{A,r_0,k}( (g+16)(\log\log(g+16))^3/\sqrt{\log(g+16)})}.
> ```
>
> For general $`L`$ use \[eq:main\] with $`n+s=O(g)`$ and a polynomially enlarged description. If $`W(\varnothing)\gt 0`$, one can sample the normalized postselected output law exactly in expected time of the same exponential order and polynomial overhead. No multiplicative factor $`1/W(\varnothing)`$ is needed. For physical contractions $`W(\varnothing)`$ is the joint success probability of the designated outcomes. If it is zero, the algorithm detects that case exactly.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### weighted_range_quantile_research

**Exact All-Pairs Orthogonal Path Queries and Bottleneck Quantiles from Rectangular Matrix Multiplication** — [`manuscript.tex`](packages/theoretical-computer-science/weighted_range_quantile_research/manuscript.tex)

Package notes: [`README.md`](packages/theoretical-computer-science/weighted_range_quantile_research/README.md).

**Theorem** (Independent range-intersection oracle) · `thm:range`

> Assume the rectangular exponent theorem stated in Section \[sec:source\]. For every fixed rational $`r\in(0,1]`$ and every $`\varepsilon\gt 0`$, there is a uniform deterministic algorithm that preprocesses the input of \[eq:query\] in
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

> Under the same assumption, for fixed rational $`0\lt r\le1`$ one can preprocess either shared-threshold query family in $`O_\varepsilon(n^{13/4-r+\varepsilon})`$ time, retaining $`O(n^{3-r})`$ words, with peak space $`O_\varepsilon(n^{3-r+\varepsilon})`$. Each query is exact and takes $`O(n^r+\log(n+2))`$ worst-case time. The signed-weight setting is allowed.

*Proof uses an imported input. Same imported rectangular exponent theorem; "This proves Theorem threshold" in bucket section.*

**Corollary** (Bottleneck quantiles) · `cor:quantile`

> If the weights $`u_{ik}v_{kj}`$ are nonnegative integers (in particular if $`u,v`$ are nonnegative), an arbitrary valid descending rank of the bottleneck multiset can be selected for each pair $`(i,j)`$ in total time $`O_\varepsilon(n^{21/8+\varepsilon})`$ and peak space $`O_\varepsilon(n^{19/8+\varepsilon})`$. Multiplicities are the weights. The algorithm reports invalid ranks; it also handles ascending ranks for the corresponding max statistic. With additional fixed-dimensional orthogonal filters on both edges, all-pairs quantile selection is possible in $`O_\varepsilon(n^{8-2\sqrt7+\varepsilon})`$ time instead.

*Proof uses an imported input. Binary search over thm:threshold with r chosen to balance; conditional on imported rectangular exponent theorem.*

<sub>Also in `manuscript.tex`, not listed: 1 lemma.</sub>

## Dynamical systems and ergodic theory

### quadratic_dynamics_research

**Diophantine universality in reversible quadratic dynamics — One-translation families, smooth fixed schemes, and symplectic undecidability** — [`paper.tex`](packages/dynamical-systems-and-ergodic-theory/quadratic_dynamics_research/paper.tex)

Package notes: [`README.md`](packages/dynamical-systems-and-ergodic-theory/quadratic_dynamics_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Single-fold representation, assumed) `thm:sf`.

**Theorem** (Universal quadratic automorphisms) · `thm:main`

> Assume the single-fold theorem stated in Theorem \[thm:sf\]. Let $`S\subseteq\mathbb N\times\mathbb N^k`$, $`k\ge1`$, be computably enumerable. There are a fixed even dimension $`2D`$, an integer polynomial automorphism $`T_0`$ of $`\mathbb A^{2D}`$, an integer coordinate unit translation $`\tau`$, and a coordinate projection $`\pi`$ to $`k`$ coordinates such that, for $`n\in\mathbb N`$, the map
>
> ```math
> T_n=\tau^n\circ T_0
> ```
>
> has the following properties.
>
> **(i)** Both $`T_n`$ and $`T_n^{-1}`$ have total degree two and integer coefficients. They preserve volume, and the same linear involution reverses every $`T_n`$. The dimension and all coefficients except one constant coefficient are independent of $`n`$.
>
> **(ii)** Every bounded two-sided real orbit of $`T_n`$ is fixed. In particular $`\mathop{\mathrm{Per}}(T_n)(\mathbb R)=\mathop{\mathrm{Fix}}(T_n)(\mathbb R)`$ as sets, and every compact invariant real set consists of fixed points.
>
> **(iii)** The fixed scheme over $`\mathbb Q`$ is smooth, geometrically integral, and satisfies rational weak approximation. It has two polynomial rational sections over $`\mathbb Z[1/2]`$ and $`\mathbb Z[1/3]`$, respectively. For every prime $`p`$ one of them is a $`\mathbb Z_p`$\-point with smooth reduction on the fixed scheme over $`\mathbb Z_p`$. There is consequently a fixed point modulo every positive integer.
>
> **(iv)** In the signed-integer version, $`\pi(\mathop{\mathrm{Per}}(T_n)(\mathbb Z))=S_n=\lbrace b:(n,b)\in S\rbrace`$, and every fiber of this projection over $`S_n`$ is finite and nonempty. In the nonnegative-integer version, $`\pi(\mathop{\mathrm{Per}}(T_n)\cap\mathbb N^{2D})=S_n`$ and every fiber is a singleton. These are two possibly different families. In the latter version no uniqueness on the full signed lattice is claimed.
>
> The same conclusions concerning the periodic points hold for bounded forward integer orbits (with the initial point in the specified lattice). The map description has bit length $`O(\log(n+2))`$ in a fixed coordinate encoding. In particular the input $`n`$ can be viewed as the value of a conserved coordinate of a *single* reversible, volume-preserving quadratic polynomial automorphism of $`\mathbb A^{2D+1}`$ whose inverse is also quadratic.

*Proof uses an imported input. Proved in the paper's construction sections, assuming the single-fold Diophantine representation theorem, stated as assumed.*

**Theorem** (Symplectic version) · `thm:symplmain`

> There are families as in Theorem \[thm:main\]\(i), (ii), (iv) with $`T_n`$ symplectic for the standard form $`\sum_{i=1}^D dX_i\wedge dY_i`$. They again have the one-translation form and the two explicit local fixed sections, including fixed points modulo every positive integer. Their real fixed loci, as sets, are embedded smooth manifolds isomorphic to the real loci of the smooth varieties used in Theorem \[thm:main\]. In fact their sets of rational points correspond to those varieties and satisfy rational weak approximation on the indicated reduced real-algebraic locus. The full fixed scheme of this version is generally nonreduced; smoothness of that scheme, or equality of its complex or $`p`$\-adic points with the underlying arithmetic variety, is not asserted.

*Proof uses an imported input. Symplectic embedding proposition and completion section prove it, assuming the assumed single-fold representation theorem.*

**Theorem** (Arithmetic complexity of bounded lattice dynamics) · `thm:complex`

> For a suitable single fixed one-translation family from each theorem, parameterized by $`n\in\mathbb N`$, the following hold on the signed lattice (and, separately, on the nonnegative lattice using its own family).
>
> **(a)** Existence of a bounded forward orbit is $`\Sigma^0_1`$\-complete, even on inputs promised to have finitely many periodic points. In the nonnegative version it is hard even when at most one such point exists.
>
> **(b)** Finiteness of the set of bounded-orbit initial points is $`\Sigma^0_2`$\-complete. Infinitude is $`\Pi^0_2`$\-complete. Hardness persists when one fixed point is supplied with the input.
>
> **(c)** There is no total computable upper bound on the number of bounded-orbit initial points on inputs where that number is finite, even when an explicit fixed point is supplied. The same is true of their maximum coordinate height. In the finite-fiber existence reduction there is no computable upper bound on the minimum height of a fixed point when one exists.
>
> All instances have real, rational and everywhere-local integral fixed points. In the smooth-scheme version this remains true under all the geometric promises of Theorem \[thm:main\]\(iii).

*Proof uses an imported input. Section "Computability consequences" proves it from the main construction, which assumes the single-fold representation theorem.*

**Proposition** (Reversible quadratic embedding) · `prop:transfer`

> For every such $`P`$, $`T_G`$ is a volume-preserving quadratic polynomial automorphism over $`\mathbb Z`$ with quadratic inverse and common reversing involution $`I(X,Y)=(Y,X)`$. Its fixed scheme over $`\mathbb Z`$ is isomorphic to $`V(P)`$ by $`u\mapsto((u,0,0),(u,0,0))`$. Every bounded two-sided real orbit is fixed.

**Corollary** (Periodic and bounded lattice orbits) · `cor:bounded`

> The set of periodic real points is the fixed set. For a polynomial automorphism over $`\mathbb Z`$ with integer inverse, any bounded forward lattice orbit repeats a point and hence is periodic. In the above construction it is therefore fixed. Each nonfixed lattice orbit escapes every bounded set in both time directions: all its iterates are distinct, and a bounded set contains finitely many lattice points.

*Proof uses an imported input. Short argument given (bounded lattice orbit repeats hence periodic, so fixed), relying on the construction assuming single-fold theorem.*

**Proposition** (Symplectic embedding) · `prop:sympl`

> For the same quadratic system $`P`$, set
>
> ```math
> \Phi(u,v,t)=\sum_{i=1}^r v_iP_i(u)+t\sum_{i=1}^r v_i^2+t^3,
>  \qquad G^\mathrm{sp}=\nabla\Phi.
> ```
>
> The map $`T_{G^\mathrm{sp}}`$ given by \[eq:T\] is an integer symplectic polynomial automorphism with integer quadratic inverse, reversed by $`I`$. It has exactly the same real fixed and periodic point sets as $`T_G`$, and every bounded two-sided real orbit is fixed. The fixed points furnished by $`V(P)`$ are fixed over every ring, even though extra nonreal fixed points and scheme multiplicities are possible.

**Corollary** (No nonstationary recurrent real dynamics) · `cor:recurrence`

> For either family, every forward recurrent real point is fixed. Every invariant Borel probability measure is supported on the fixed-point set, and every compact invariant subsystem has zero topological entropy.

Stated in the paper but not proved there:

**Theorem** (Single-fold representation, assumed) · `thm:sf`

> For every computably enumerable relation $`E\subseteq\mathbb N^r`$ with $`r\ge1`$ there exist $`m\ge1`$ and an integer polynomial $`F(A_1,\ldots,A_r,W_1,\ldots,W_m)`$ such that for every $`a\in\mathbb N^r`$,
>
> ```math
> \#\lbrace w\in\mathbb N^m:F(a,w)=0\rbrace =\mathbf 1_E(a).
> ```
>
> The uniqueness concerns the entire auxiliary tuple.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 2 lemmas, 2 remarks.</sub>

### symplectic_periodic_points_research

**The quadratic threshold for rational periodic points — Undecidability in reversible symplectic dynamics with a spherical nonwandering set** — [`paper.tex`](packages/dynamical-systems-and-ergodic-theory/symplectic_periodic_points_research/paper.tex)

Package notes: [`README.md`](packages/dynamical-systems-and-ergodic-theory/symplectic_periodic_points_research/README.md).

**Theorem** (Compact transfer) · `thm:transfer`

> Suppose $`B(\mathbb R)`$ is nonempty and compact. The map $`F_h`$ has the following properties.
>
> **1\.** Both $`F_h`$ and $`F_h^{-1}`$ have degree exactly two, are exact symplectic, and are defined over $`\mathbb Q`$. If the $`q_i`$ have integer coefficients and $`h=1`$, both have integer coefficients. They are reversible by a linear anti-symplectic involution.
>
> **2\.** The embedding $`\iota(x)=(x,0,0;0,0,0)`$ identifies $`B(\mathbb R)`$ with $`\mathop{\mathrm{Fix}}(F_h)(\mathbb R)=\mathop{\mathrm{Per}}(F_h)(\mathbb R)=\mathop{\mathrm{NW}}(F_h)(\mathbb R)`$. The rational fixed and periodic points are exactly $`\iota(B(\mathbb Q))`$. Over every commutative $`\mathbb Q`$\-algebra the embedding sends every zero of $`q`$ to a fixed point; in the integral case the same is true over every commutative ring.
>
> **3\.** A real orbit is bounded in both time directions if and only if it is fixed. More strongly, every nonfixed point escapes in at least one time direction: along that direction there is an index $`j_0`$ such that its $`t`$\-coordinate obeys
>
> ```math
> t_{j_0\pm k}\ \ge\ h^{-2}2^{2^k}\qquad(k\ge0),
> ```
>
> with one choice of sign for that orbit.
>
> **4\.** Every invariant Borel probability measure on the real phase space is supported on $`\iota(B(\mathbb R))`$, and every Borel probability measure supported there is invariant. This set is also the maximal compact invariant set.
>
> **5\.** For any prescribed rational $`R\gt 0`$, rational $`\epsilon\gt 0`$ and nonnegative integer $`k`$, $`h\gt 0`$ can effectively be chosen rational so that both $`F_h`$ and its inverse differ from the identity by less than $`\epsilon`$ in $`C^k`$ norm on the radius-$`R`$ real ball. The fixed-point sets are unchanged.

**Proposition** (An obstruction to a reduced compact fixed scheme) · `prop:obstruction`

> Let $`F`$ be a $`C^1`$ symplectic diffeomorphism of a real symplectic vector space, and suppose a nonconstant real linear functional $`\ell`$ satisfies $`\ell(F(z))\ge\ell(z)`$ for every $`z`$. If the nonempty fixed set is a compact smooth submanifold, then at some fixed point its tangent space is strictly smaller than $`\ker(DF-I)`$. In particular a polynomial $`F`$ with this monotonicity cannot have a nonempty compact real fixed manifold that is everywhere scheme-smooth.

**Theorem** (Everywhere locally soluble spherical dynamics) · `thm:main`

> Assume H and S. On input an integral polynomial $`f`$, one can effectively construct an integral polynomial symplectic automorphism $`F`$ with quadratic inverse and degree two, together with its inverse and a description of its spherical real nonwandering set, such that
>
> **1\.** $`\mathop{\mathrm{NW}}(F)(\mathbb R)`$ is a nonempty smooth compact manifold diffeomorphic to a sphere, and all the conclusions of Theorem \[thm:transfer\] hold with $`h=1`$;
>
> **2\.** $`F`$ has a fixed point in $`\mathbb Z_p^{2(n+s+1)}`$ for every prime $`p`$;
>
> **3\.** $`F`$ has a rational periodic point if and only if $`f`$ has a rational zero.
>
> Consequently rational periodic-point existence, rational fixed-point existence, and whether there is a rational point in the nonwandering set are all undecidable on this promised class, with Turing degree $`0'`$ in the promise-oracle sense. The same is true if rational coefficients are allowed and the map and inverse are required to lie within any prescribed positive $`C^k`$ tolerance of the identity on a prescribed compact ball.

**Corollary** (Exact degree threshold) · `cor:threshold`

> Under H, rational periodic-point existence for polynomial symplectic automorphisms of arbitrary finite dimension is decidable in degree at most one and undecidable in degree at most two. This remains a sharp threshold if one imposes quadratic inverse and reversibility in the hard degree-two class.

**Corollary** (A supplied fixed point does not help) · `cor:known`

> Assume H and N. In the same compact, reversible degree-two class, with a supplied rational fixed point $`z_*`$, it is undecidable whether any other rational periodic point exists; indeed the alternatives can be restricted to exactly one rational periodic point or infinitely many. This problem also has promise Turing degree $`0'`$.

**Theorem** (Undecidable exact periods with a known fixed point) · `thm:exactperiod`

> Assume H and N. Fix an integer $`m\ge2`$. There is a computable family of reversible integral quadratic exact symplectic automorphisms $`G`$ with quadratic inverse and a supplied rational fixed point, for which the following hold.
>
> **1\.** The real nonwandering set is a compact connected smooth product of $`m`$ spheres. The map acts there by cyclic permutation of the factors, and all real periodic points belong to that set. The set of real exact periods is exactly the positive divisors of $`m`$.
>
> **2\.** Every finite prime has an integral $`p`$\-adic point of exact period $`m`$. The rational exact-period spectrum is either $`\lbrace 1\rbrace`$ or the full set of positive divisors of $`m`$.
>
> **3\.** Deciding which alternative holds, equivalently whether there is a rational point of exact period $`m`$, has promise Turing degree $`0'`$. This holds for every prescribed $`m\ge2`$ and uniformly with $`m`$ given as input.

**Corollary** (No computable rational denominator bound) · `cor:height`

> There is no total computable bound in the bit length of a promised input map in Theorem \[thm:main\] on the largest reduced denominator of the coordinates of *some* rational periodic point when one exists. The same holds for the least such bound among periodic points other than the supplied $`z_*`$ in Corollary \[cor:known\], with bit length including $`z_*`$. In particular, no computable height bound exists in either case.

**Corollary** (Optional fixed-dimension refinement) · `cor:fixed`

> Assume also the fixed-dimensional many-one completeness assertion `thm:fixed` of the spherical package \[spheres\], which there uses the additional Bhargava–Burungale Diophantine definition of $`\mathbb Z`$ in $`\mathbb Q`$ \[bb\]. Then there is a fixed even dimension in which the family of integral quadratic symplectic automorphisms of Theorem \[thm:main\] is already many-one hard for the halting problem, with all the stated real and local promises. On the computably indexed family of valid outputs, rational periodic-point existence is many-one complete among computably enumerable sets.

**Theorem** (Quadratic algebraic Hamiltonian flow) · `thm:shear`

> Let $`q=(q_1,\ldots,q_s)`$ be integral quadratic equations in $`x\in\mathbb A^n`$, with zero scheme $`Y`$ smooth geometrically integral and $`Dq`$ of row rank $`s`$ at all geometric zeros. On the phase space with positions $`(x,b)`$ and momenta $`(a,c)`$, where $`a`$ has dimension $`n`$ and $`b,c`$ have dimension $`s`$, define
>
> ```math
> T_\tau(x,b,a,c)=(x,b+\tau q(x),a-\tau Dq(x)^\mathsf T c,c).
> ```
>
> Then $`T_\tau`$ is a polynomial one-parameter Hamiltonian action, and $`T=T_1`$ is an integral exact symplectic automorphism with inverse $`T_{-1}`$. Every iterate $`T^j`$ has degree at most two. Over every characteristic-zero field, all periodic points are fixed; in fact the fixed scheme of $`T^m`$ equals that of $`T`$ for every $`m\ne0`$. This scheme is isomorphic to $`Y\times\mathbb A^{s+n}`$, and is smooth geometrically integral. Every nonfixed real orbit is an unbounded affine arithmetic progression in both directions, and the real nonwandering set equals the real fixed set.

**Corollary** (Undecidability at zero algebraic entropy) · `cor:shear`

> Assume H and P. There is a computable family of integral quadratic (degree at most two) symplectic automorphisms whose fixed schemes are smooth geometrically integral, locally soluble at every completion of $`\mathbb Q`$, and whose degrees of all forward and backward iterates are at most two. Rational periodic-point existence in this family has Turing degree $`0'`$. The maps are time-one maps of complete cubic polynomial Hamiltonians and have zero algebraic entropy (defined by $`\limsup_{m\to\infty}m^{-1}\log\deg(T^m)`$).

<sub>Also in `paper.tex`, not listed: 1 lemma, 1 remark.</sub>

## Combinatorics

### anchored_spherical_ramsey

**Three free vertices on algebraic spheres — A sharp anchored Euclidean Ramsey theorem, rigidity, and minimal obstructions** — [`paper.tex`](packages/combinatorics/anchored_spherical_ramsey/paper.tex)

Package notes: [`README.md`](packages/combinatorics/anchored_spherical_ramsey/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported tensor criterion, \[openai\]) `thm:criterion`.

**Theorem** (Universal three-point extension) · `thm:positive`

> Let $`A_0\subset\mathbb S^{d-1}`$ be any finite algebraic set, and let $`x_1,\dots,x_m\in\mathbb S^{d-1}`$ be arbitrary, where $`0\le m\le3`$. Then $`A_0\cup\lbrace x_1,\dots,x_m\rbrace`$ is Euclidean Ramsey.

**Theorem** (Sharp generic completion threshold) · `thm:negative`

> Let $`A_0\subset\mathbb S^{d-1}`$ be a quadratically spanning algebraic anchor set, and let $`K=\mathbb Q(a_j:a\in A_0,1\le j\le d)`$. If four additional sphere points have jointly algebraically independent stereographic parameters over $`K`$, their union with $`A_0`$ is not Euclidean Ramsey. In particular, almost every ordered four-tuple on the sphere destroys the Ramsey property of $`A_0`$. The same conclusion holds if further points are added.

**Theorem** (Anchored transcendence-degree rigidity) · `thm:rigidity`

> Let $`A=A_0\cup\lbrace x_1,\dots,x_m\rbrace`$ be Ramsey, with $`A_0`$ a quadratically spanning algebraic set and $`F`$ the field generated over $`\mathbb Q`$ by all coordinates of $`A`$. Then
>
> ```math
> \mathop{\mathrm{trdeg}}_{\mathbb Q}F\le G_d.
> ```
>
> If $`m\ge1`$ and the affine dimension of the additional vertices is $`r`$, then the stronger bound is
>
> ```math
> \mathop{\mathrm{trdeg}}_{\mathbb Q}F\le d+\binom r2+r(d-r).
> ```
>
> No independence of the additional coordinates is assumed. The first bound is sharp for every quadratically spanning algebraic anchor set: equality is attained by Ramsey extensions with arbitrarily many additional vertices.

**Theorem** (Minimal obstruction with four moving vertices) · `thm:minimal`

> For every $`d\ge3`$, there is a fixed set $`A_0`$ of exactly $`D_d-3`$ rational points of $`\mathbb S^{d-1}`$ such that, for every ordered four-tuple with jointly algebraically independent stereographic parameters over $`\mathbb Q`$, the union $`A`$ is non-Ramsey, whereas every proper subset of $`A`$ is Ramsey. Thus $`|A|=D_d+1=\binom{d+2}{2}`$. The same conclusion holds for almost every ordered four-tuple with respect to surface measure.

Stated in the paper but not proved there:

**Theorem** (Imported tensor criterion, \[openai\]) · `thm:criterion`

> Suppose $`A=\lbrace x_1,\ldots,x_n\rbrace \subset\mathbb R^d`$ is finite, consists of distinct points, and affinely spans $`\mathbb R^d`$. Let $`F=\mathbb Q((x_i)_j:i,j)`$, $`B=F\otimes_{\mathbb Q}F`$, and let $`\mu:B\to F`$ be multiplication. Write $`a^L=a\otimes1`$, $`a^R=1\otimes a`$. Then $`A`$ is Ramsey if and only if there exists $`P\in M_{d+1}(B)`$ such that
>
> ```math
> (p(x_i)^L)^T Pp(x_i)^R=0\quad(1\le i\le n),
>  \qquad \mu(P_{ab})=\delta_{ab}\quad(1\le a,b\le d).
> ```
>
> Here indices are $`0,\dots,d`$, and the entries involving index zero have no prescribed multiplication image.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 7 lemmas, 1 remark.</sub>

### boolean_cube_variance

**Prescribing Hamming weights in Boolean cube cells** — [`cube_variance.tex`](packages/combinatorics/boolean_cube_variance/cube_variance.tex)

Package notes: [`README.txt`](packages/combinatorics/boolean_cube_variance/README.txt).

**Theorem** (Variance under a Fourier-degree constraint) · `thm:main`

> For $`1\le k\le3`$, $`a_k(N)=k`$. For each fixed $`k\ge4`$,
>
> ```math
> a_k=3,\qquad a_k(N)\gt 3,\qquad a_k(N)=3+\Theta_k(N^{-1}).
> ```
>
> More precisely, $`a_4(N)=3+3/N+O(N^{-2})`$ and $`a_5(N)=3+6/N+O(N^{-2})`$ as $`N\to\infty`$.

**Theorem** (Realization) · `thm:lift`

> For any nonzero polynomial $`P\in\mathbb Z_{\ge0}[z]`$ and $`k\ge1`$, the following are equivalent.
>
> **1\.** $`(1+z)^k`$ divides $`P(z)`$.
>
> **2\.** There are $`N\ge k`$, $`C\subseteq Q_N`$ of degree at most $`N-k`$, and integers $`A\ge1`$, $`b\ge0`$ such that $`P_C(z)=Az^bP(z)`$.
>
> Equivalently, an integer law is a translate of a uniform cell's weight law with this degree constraint precisely when it has finite support, rational masses, and $`\mathbb E[(-1)^Y Y^j]=0`$ for $`0\le j\lt k`$.

**Theorem** (Optimal span and equality) · `thm:span`

> For integer $`D\ge4`$, among all integer laws of span at most $`D`$ that satisfy the first four alternating moment equations, $`\min 4\mathop{\mathrm{Var}}(Y)=F(R)`$. Up to integer translation and reflection the unique optimizer has support $`0,1,2,3,R`$ and masses proportional to the magnitudes of the five barycentric weights.

<sub>Also in `cube_variance.tex`, not listed: 1 lemma.</sub>

### cube_variance_asymptotics_2026-12-01

**All-order variance asymptotics on the Boolean cube — An exact polynomial duality, an algebraic six-level constant, and a sharp symmetry penalty** — [`cube_variance_asymptotics.tex`](packages/combinatorics/cube_variance_asymptotics_2026-12-01/cube_variance_asymptotics.tex)

Package notes: [`README.txt`](packages/combinatorics/cube_variance_asymptotics_2026-12-01/README.txt).

Imported inputs, stated below but not proved in the packet: Theorem (Kuperberg–Lovett–Peled; imported) `thm:KLP`.

**Theorem** (All orders and the leading constants) · `thm:main`

> For every fixed integer $`k\ge4`$,
>
> ```math
> \boxed{a_k(N)=3+\frac{3\Lambda_{k-3}}{N}
>                    +O_k\!\left(\frac{\log N}{N^2}\right)}
>  \qquad(N\longrightarrow\infty).
> ```
>
> More precisely, the lower error can be replaced by $`-O_k(N^{-2})`$. Thus the limit $`c_k=\lim_{N\to\infty}N(a_k(N)-3)`$ exists and equals $`3\Lambda_{k-3}`$. Each $`c_k`$ is real algebraic and can be specified effectively by a polynomial and a rational isolating interval. Furthermore,
>
> ```math
> c_k=6(k-3)+O(1),\qquad \lim_{k\to\infty}\frac{c_k}{k}=6.
> ```
>
> The upper bound is attained to the displayed accuracy by cells of cardinality $`N^{O_k(1)}`$.

*Proof uses an imported input. Proved via lower/upper bound sections; upper bound uses Kuperberg-Lovett-Peled theorem, labeled "imported" (published black box).*

**Theorem** (First new coefficient) · `thm:c6-main`

> Let $`r`$ be the unique root in $`(1/9,1/2)`$ of
>
> ```math
> 54r^5+81r^4-360r^3-682r^2-198r+81=0.
> ```
>
> Then
>
> ```math
> c_6=\frac{648\sqrt r\,(1-r)(1+r)^2(3r+5)}
>                  {(9r^2+14r+9)^2}
>        =12.7554372151503990197\ldots.
> ```

*Proof uses an imported input. C6 is the limit constant of thm:main (needs KLP imported); value follows from exact cubic constant thm:exact-cubic-constant.*

**Proposition** (Algebraic and effective specification) · `prop:algebraic`

> For every fixed $`m`$, the number $`\Lambda_m`$ is real algebraic and can be computed to any prescribed accuracy with a certified rational error bound.

**Theorem** (Lower bound for all parity-matched laws) · `thm:lower`

> Fix $`k\ge4`$ and write $`m=k-3`$. Every finite integer law of span at most $`N`$ satisfying \[eq:alternating\] obeys
>
> ```math
> 4\mathop{\mathrm{Var}}(Y)\ge3+\frac{3\Lambda_m}{N}-O_k(N^{-2}).
> ```
>
> The constant in the error is uniform over these laws.

**Theorem** (Exact cubic constant) · `thm:exact-cubic-constant`

> Let $`r_*`$ be the unique root in $`(1/9,1/2)`$ of
>
> ```math
> 54r^5+81r^4-360r^3-682r^2-198r+81=0.
> ```
>
> Then
>
> ```math
> \Lambda_3=
>  \frac{216\sqrt{r_*}(1-r_*)(1+r_*)^2(3r_*+5)}
>       {(9r_*^2+14r_*+9)^2}
>        =4.251812405050133\ldots.
> ```
>
> The only minimizing evaluation points in $`[-1,1]`$ are $`x=\pm\sqrt{r_*}`$. Thus the two minimizing intervals of length one are $`[-(1+x)/2,(1-x)/2]`$, with $`x=\pm\sqrt{r_*}`$. Consequently, whenever the variance constants are normalized by $`c_k=3\Lambda_{k-3}`$, one has
>
> ```math
> c_6=\frac{648\sqrt{r_*}(1-r_*)(1+r_*)^2(3r_*+5)}
>       {(9r_*^2+14r_*+9)^2}
>       =12.755437215150399\ldots.
> ```

**Theorem** (Growth of the extremal constants) · `thm:lambda-growth`

> For every $`m\geq1`$,
>
> ```math
> 2m-2\pi\leq\Lambda_m\leq
>  \begin{cases}
>   2m,&m\text{ odd},\\
>   2m-2,&m\text{ even}.
>  \end{cases}
> ```
>
> In particular, $`\Lambda_m=2m+O(1)`$ and $`\lim_{m\to\infty}\Lambda_m/m=2`$. Under the variance normalization $`c_k=3\Lambda_{k-3}`$, this yields $`c_k=6(k-3)+O(1)`$ and $`\lim_{k\to\infty}c_k/k=6`$.

**Theorem** (Symmetry penalty) · `thm:symmetry`

> Along odd dimensions,
>
> ```math
> \begin{aligned}
> a_6^{\mathrm{sym}}(N)
>      &=3+\frac{18}{N}+O\!\left(\frac{\log N}{N^2}\right),
>        \\
>  a_6^{\mathrm{sym}}(N)-a_6(N)
>      &=\frac{18-c_6}{N}+O\!\left(\frac{\log N}{N^2}\right).
> \end{aligned}
> ```
>
> The gap coefficient is $`18-c_6=5.24456278484960098\ldots\gt 0`$. For every even $`N\ge6`$, one instead has $`a_6^{\mathrm{sym}}(N)\gt 4`$.

Stated in the paper but not proved there:

**Theorem** (Kuperberg–Lovett–Peled; imported) · `thm:KLP`

> There is an absolute constant $`c`$ such that for every $`d\ge1`$ and $`1\le t\le d`$, a set $`T\subset S_d`$ exists with $`|T|\le(cd)^{ct}`$ and the following property: for any two ordered lists of distinct coordinates $`i_1,\ldots,i_t`$ and $`j_1,\ldots,j_t`$, exactly $`|T|/(d)_t`$ permutations in $`T`$ send every $`i_s`$ to $`j_s`$. Here $`(d)_t=d(d-1)\cdots(d-t+1)`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `cube_variance_asymptotics.tex`, not listed: 6 lemmas.</sub>

### elliptic_ramsey_and_related_results

**Elliptic Ramsey configurations, Fourier extrema, and structured permanents** — [`research_report.tex`](packages/combinatorics/elliptic_ramsey_and_related_results/research_report.tex)

**A fixed rank-one perturbation of symmetric circulants encodes the permanent** — [`circulant/circulant.tex`](packages/combinatorics/elliptic_ramsey_and_related_results/circulant/circulant.tex)

**Elliptic curves inside the moduli of Euclidean Ramsey sets** — [`elliptic/elliptic_ramsey.tex`](packages/combinatorics/elliptic_ramsey_and_related_results/elliptic/elliptic_ramsey.tex)

**Small primes with prescribed character values and Hamming errors** — [`primes/prime_signatures.tex`](packages/combinatorics/elliptic_ramsey_and_related_results/primes/prime_signatures.tex)

Package notes: [`README.txt`](packages/combinatorics/elliptic_ramsey_and_related_results/README.txt).

#### `circulant/circulant.tex`

**Theorem** · `t:main`

> For all $`N\ge3`$ there is an explicit $`u_N\in\lbrace 0,1\rbrace ^N`$ with the following property. Over any characteristic-zero field $`F`$, set
>
> ```math
> P_N(y)=\mathop{\mathrm{per}}(C_N(y)+u_Nu_N^{\mathsf T}),\qquad
> H_N(y)=\mathop{\mathrm{haf}}(C_N(y)+u_Nu_N^{\mathsf T})\quad (N\text{ even}).
> ```
>
> Assume the generic-permanent border lower bound in \[vp\]. For all sufficiently large admissible $`N`$, each of these polynomials has border circuit size at least $`\exp(a(\log N)^{4/3})`$ for an absolute $`a\gt 0`$. This also bounds the size of every exact circuit.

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

#### `elliptic/elliptic_ramsey.tex`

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

#### `primes/prime_signatures.tex`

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

> On a product $`G_1\times\cdots\times G_b`$, with $`G_i=(\mathbb Z/q_i\mathbb Z)^{r_i}`$, let $`D=\prod_i B_1^{(i)}`$. Write $`T_i`$ for the value in \[eq:exact\] on the $`i`$th factor. Then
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

### equitable_spectral_design

**Equitable spectral designs at every large scale — Sharp binary circulants with prescribed nullspaces, and globally optimal designs from disconnected blocks** — [`paper.tex`](packages/combinatorics/equitable_spectral_design/paper.tex)

Package notes: [`README.md`](packages/combinatorics/equitable_spectral_design/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported: all-length real ultraflatness, family 076) `thm:input`.

**Theorem** (Cyclic equitable designs) · `thm:cyclic`

> Assume Theorem \[thm:input\]. There is a function $`\eta(M)\to0`$ as $`M\to\infty`$ such that for every $`n=rm`$ with even $`m\ge M`$ and $`r\ge1`$, there exists a circulant sign matrix $`A`$ on $`\mathbb Z/n\mathbb Z`$, block balanced for the residue classes modulo $`r`$, satisfying
>
> ```math
> (1-\eta(M))^2 L^2Q\preceq AA^T\preceq(1+\eta(M))^2 L^2Q
> ```
>
> for all sufficiently large $`M`$ (so $`\eta(M)\lt 1`$). Consequently $`\ker A=\ker A^T=W`$ and every contrast singular value is $`(1+o(1))L`$, uniformly over $`r`$. The graph is a simple bipartite Cayley-type graph: $`B_{xy}`$ depends only on $`y-x\pmod n`$.

*Proof uses an imported input. Section "Proof of the two construction theorems", ending "This establishes Theorem thm:cyclic"; starts from ultraflat words of the imported family 076 theorem.*

**Theorem** (Rank-one blocks and macroscopic nullity) · `thm:had`

> Suppose there exists a real Hadamard matrix of order $`m\ge2`$ (for example $`m=2^a`$, $`a\ge1`$). For every $`r\ge m-1`$ there is a block-circulant block-balanced sign matrix $`A`$ of order $`n=rm`$ with every $`m\times m`$ block of rank one. Under Theorem \[thm:input\], it can be chosen so that \[eq:loewner\] holds with an error tending to zero as $`\lfloor r/(m-1)\rfloor\to\infty`$, uniformly over the admissible $`m`$. Each corresponding binary block of $`B`$ is the disjoint union of two $`K_{m/2,m/2}`$ graphs. In particular, for every fixed Hadamard order $`m`$, all sufficiently large $`r`$ are allowed, and exactly $`1/m`$ of the singular values of $`A`$ vanish, while the remainder are uniformly asymptotic to the optimum $`L`$.

*Proof uses an imported input. Section "Proof of the two construction theorems", ending "This proves Theorem thm:had"; uses ultraflat words of the imported family 076 theorem.*

**Corollary** (Balanced discrete ultraflat words) · `cor:balance`

> For every even $`m\to\infty`$ there exists a sign polynomial $`b_m(z)`$ of length $`m`$ with $`b_m(1)=0`$ and
>
> ```math
> \max_{1\le j\lt m}\left|\frac{|b_m(e^{2\pi ij/m})|}{\sqrt m}-1\right|
>  \le v(m),\qquad v(m)\to0.
> ```
>
> For sufficiently large $`m`$ one can take
>
> ```math
> v(m)=u(m)+\frac{(1+u(m))^2}{\sqrt m}
>  +8\sqrt{\frac{1+u(m)}2}\,m^{-1/4}\sqrt{\log(8m)}.
> ```

**Theorem** (Spectral-band multiplexing) · `thm:band`

> Fix even $`m`$. Suppose there are balanced length-$`m`$ sign words $`b_1,\ldots,b_h`$ whose discrete Fourier supports $`F_j`$ are nonempty, partition $`\lbrace 1,\ldots,m-1\rbrace`$, and have constant Fourier modulus on each individual support. Then, under Theorem \[thm:input\], scalar-circulant block-balanced sign matrices satisfying \[eq:loewner\] with $`\eta=o(1)`$ exist for every sufficiently large $`r`$ as $`r\to\infty`$. In particular, this holds for $`m=2`$ and $`m=4`$, without replacing ordinary circulancy by block circulancy.

**Corollary** (Exact designs at one ratio, without ultraflatness)

> For every Hadamard order $`m`$, the choice $`r=m-1`$ in the rank-one block construction achieves $`AA^T=m^2Q`$ exactly. Every pair of distinct vertices in the same left class has $`m(m-2)/4`$ common neighbors, and every pair in different left classes has $`m(m-1)/4`$ common neighbors, with the same formulas on the right. All the determinant and spectral upper bounds below are exact in this case.

**Theorem** (Optimal contrast mixing and singular spectrum) · `thm:mix`

> The singular values of $`B=(J_n+A)/2`$ consist of $`n/2`$, $`r-1`$ zeros, and the $`d`$ singular values of $`A_Q/2`$. In particular its centered spectral norm is asymptotic to the smallest possible value $`L/2`$ over all block-balanced designs in the regimes of Theorems \[thm:cyclic\], \[thm:had\], and \[thm:band\]. For subsets $`X,Y`$ of the opposite vertex sets put
>
> ```math
> V(X)=\sum_{a=1}^r |X\cap C_a|\left(1-\frac{|X\cap C_a|}{m}\right)
> ```
>
> (and use the right classes for $`Y`$). Then
>
> ```math
> \left|e_B(X,Y)-\frac{|X||Y|}{2}\right|
>  \le \frac{(1+\eta)L}{2}\sqrt{V(X)V(Y)}.
> ```
>
> The prefactor $`L/2`$ is an unavoidable lower bound in the stronger inequality for arbitrary real vectors in place of subset indicators, and the constructions attain it asymptotically.

**Theorem** (Sharp determinant and all maximal minors) · `thm:det`

> Every block-balanced sign matrix of order $`n`$ satisfies $`|\det A_Q|\le L^d`$. For the constructed matrices, if $`a=(1-\eta)^2\gt 0`$,
>
> ```math
> 0\le \log\frac{L^d}{|\det A_Q|}
>  \le \frac{d(2\eta+\eta^2)^2}{4a^2}.
> ```
>
> For any $`d`$ rows $`I`$ and $`d`$ columns $`J`$, the determinant of $`A[I,J]`$ is zero unless $`I`$ and $`J`$ each omit precisely one member of every class. In the latter case
>
> ```math
> |\det A[I,J]|=m^{-r}|\det A_Q|.
> ```
>
> Thus all $`m^{2r}`$ structurally admissible maximal minors simultaneously attain the sharp upper bound $`m^{-r}L^d`$ up to a factor $`\exp(-o(d))`$. In particular each is nonzero for sufficiently small error. These upper bounds also hold for arbitrary (not necessarily circulant) block-balanced sign matrices.

**Corollary** (Sharp second-moment incidence design) · `cor:codegrees`

> Let $`G=BB^T`$, the matrix of common-neighbor counts (including the degree on the diagonal). Then
>
> ```math
> G_*=\frac n4 J_n+\frac{L^2}{4}Q,\qquad
>  \lVert G-G_*\rVert_F^2\le\frac{d L^4}{16}(2\eta+\eta^2)^2.
> ```
>
> The diagonal of $`G_*`$ is exactly $`n/2`$. For different vertices in the same class its entries are $`n/4-n/[4(m-1)]`$, and for vertices in different classes they are $`n/4`$. In each asymptotic regime the mean squared discrepancy over ordered pairs of vertices is $`o(n)`$, and the maximum absolute discrepancy is $`o(n)`$. The Frobenius error bound follows even when the ideal common-neighbor counts are nonintegers.

Stated in the paper but not proved there:

**Theorem** (Imported: all-length real ultraflatness, family 076) · `thm:input`

> For each $`0\lt \varepsilon\lt 1`$ and all sufficiently large integers $`N`$, there are signs $`a_0,\dots,a_{N-1}\in\lbrace -1,1\rbrace`$ such that
>
> ```math
> (1-\varepsilon)\sqrt N\le\left|\sum_{j=0}^{N-1}a_jz^j\right|
>  \le(1+\varepsilon)\sqrt N\qquad (|z|=1).
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 1 lemma, 1 remark.</sub>

### ramsey-circle

**Quadratic images and sharp thresholds for Ramsey sets on a circle** — [`ramsey-circle.tex`](packages/combinatorics/ramsey-circle/ramsey-circle.tex)

Package notes: [`README.md`](packages/combinatorics/ramsey-circle/README.md).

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

> Any five prescribed algebraically independent real chart parameters occur in a dense set having all the properties of Corollary \[cor:fivewise\].

**Theorem** · `thm:translates`

> Let $`t`$ be a transcendental real number, $`d=\max(\deg P,\deg Q)`$, and $`n=|A|`$. Then $`\mathcal C(f,t,A)`$ is Euclidean Ramsey if and only if
>
> ```math
> d\le 2\qquad\text{or}\qquad n\le 8.
> ```
>
> If $`t`$ is real algebraic, the configuration is Ramsey for every $`d`$ and $`n`$, taking projective values at poles.

**Corollary** · `cor:algebraic-shifts`

> Theorem \[thm:translates\] holds for a real rational function with algebraic coefficients and distinct real algebraic shifts.

**Theorem** · `thm:seven-derivations`

> Suppose seven distinct finite parameters $`t_1,\ldots,t_7`$ give a Ramsey circle set. If $`F=\mathbb Q(t_1,\ldots,t_7)`$ has transcendence degree at least six, then four of the points have an algebraic cross-ratio.

**Corollary** · `cor:five-sharp`

> For each $`n\ge7`$, five is the greatest $`k`$ for which some $`n`$\-point Ramsey circle set has $`k`$\-wise algebraically independent stereographic parameters.

**Corollary** · `cor:moduli-upper`

> If a Ramsey circle set of size at least seven has transcendental cross-ratio on every quadruple, its cross-ratio field has transcendence degree at most two. The generic degree-two construction attains two.

**Theorem** · `thm:rigidity`

> A Ramsey circle set with $`n\ge7`$ has cross-ratio transcendence degree at most three. Among sets for which this degree is at least three, the Ramsey sets are precisely those covered by two Möbius images of algebraic sets. At degree three the partition of a Ramsey set into two such blocks is unique up to interchange. Its algebraic quartets are exactly the within-block quartets.

<sub>Also in `ramsey-circle.tex`, not listed: 3 lemmas.</sub>

### ramsey-multiplicity

**Ramsey multiplicity from the Sidorenko exponent** — [`paper.tex`](packages/combinatorics/ramsey-multiplicity/paper.tex)

Package notes: [`README.txt`](packages/combinatorics/ramsey-multiplicity/README.txt).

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
> For a diffuse prescribed palette the logarithm of the optimum is asymptotic to $`\log\sum_i\lambda_i^{66+\Delta}`$, even under the vertex degree condition of Theorem \[thm:weighted\].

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

### ramsey_frequency_threshold

**Exact Euclidean Ramsey thresholds for sampled trigonometric moment curves** — [`ramsey_frequency_threshold.tex`](packages/combinatorics/ramsey_frequency_threshold/ramsey_frequency_threshold.tex)

Package notes: [`README.md`](packages/combinatorics/ramsey_frequency_threshold/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (OpenAI tensor criterion \[openai\]) `thm:criterion`.

**Theorem** (Frequency-sumset threshold) · `thm:main`

> Let $`S\subset\mathbb Z`$ be finite and nonempty. If $`z`$ is transcendental and $`|z|=1`$, the points \[eq:points\] indexed by $`S`$ are distinct and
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

> For $`f_j=j`$ ($`1\le j\le k`$), the precise threshold is $`8k`$. In particular the $`8k+1`$ consecutive points of \[eq:points\] with $`z=e^i`$ form a non-Ramsey configuration all of whose proper nonempty subsets are Ramsey. The same holds for *any* sample of $`8k+1`$ distinct integer indices.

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

**Theorem** (OpenAI tensor criterion \[openai\]) · `thm:criterion`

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

### sharp_common_core_research_2026-11-28

**Sharp common-core stability — Optimal repair of near-extremal subspace arrangements** — [`sharp_common_core.tex`](packages/combinatorics/sharp_common_core_research_2026-11-28/sharp_common_core.tex)

Package notes: [`README.md`](packages/combinatorics/sharp_common_core_research_2026-11-28/README.md).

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
> The coefficient $`\mu_*`$ in \[eq:unbalanced\] is the smallest possible uniform coefficient, over every field.
>
> If the hypergraph is strictly $`a`$\-balanced, define the extremal slack $`S=\mu\Delta-R`$. Then $`S\ge0`$ and
>
> ```math
> \boxed{D\le \frac{\mu_*}{\mu-\mu_*}\,S.}
> ```
>
> The coefficient in \[eq:stability\] is optimal. It remains optimal when all $`H_e`$ are required to have the same positive dimension, with a common intersection of any prescribed finite dimension.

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

### sparse_szemeredi_research

**Quantitative Sparse Szemerédi Theorems — A two-scale transfer, supersaturation, and weighted random Erdős recurrence** — [`main.tex`](packages/combinatorics/sparse_szemeredi_research/main.tex)

Package notes: [`README.md`](packages/combinatorics/sparse_szemeredi_research/README.md).

**Theorem** (Uniform sparse supersaturation) · `thm:upper`

> Assume \[eq:dense\]. For every fixed $`0\lt \gamma\le1`$ there are constants $`a,c,L_0\gt 0`$ depending only on $`k,\gamma`$ and the constants in \[eq:dense\] such that, whenever $`L\ge L_0`$, with
>
> ```math
> \delta(L)=\exp[-a(\log(2+L))^\beta],
> ```
>
> we have
>
> ```math
> \mathbb P\left(\exists A\subseteq\mathcal R:\ |A|\ge\delta(L)W,\quad
>  \mathop{\mathrm{AP}}_k(A)\le L^{-\gamma}p^kN^2\right)
>  \le\exp[-c\delta(L)W].
> ```
>
> In particular, on the complementary event $`\alpha_k(\mathcal R)\lt \delta(L)W`$.

**Theorem** (Two-scale lower bound) · `thm:lower`

> There are $`B_k,K_k\gt 0`$, depending only on $`k`$, such that, for $`N\ge16`$ and $`0\lt p\le1`$, on an event of probability at least $`1-K_k/(b(L)W)`$,
>
> ```math
> \alpha_k(\mathcal R)\ge b(L)W,
>  \qquad b(L)=\exp[-B_k\sqrt{\log(2+L)}].
> ```
>
> This lower bound uses no new AI theorem. A more precise lower bound in terms of $`r_k`$ at a scale of order $`\max(1,L^{k-1})`$ is given in the proof.

**Corollary** (A two-sided sparse extremal profile) · `cor:sandwich`

> Under \[eq:dense\], if $`L\to\infty`$, then with probability tending to one,
>
> ```math
> e^{-B_k\sqrt{\log(2+L)}}\le \frac{\alpha_k(\mathcal R)}{pN}
>  \lt  e^{-a(\log(2+L))^\beta}.
> ```
>
> For bounded $`L`$ and $`pN\to\infty`$, the relative independence number stays bounded below by a positive constant with high probability. Thus the necessity of diverging $`L`$ for a vanishing independence ratio is quantitative.

**Corollary** (Sparse enumeration) · `cor:enum`

> Assume \[eq:dense\] and fix $`0\lt \gamma\le1`$. For integers $`1\le m\le N`$ put $`L=m/N^{1-1/(k-1)}`$. For sufficiently large $`L`$,
>
> ```math
> \#\lbrace A\subseteq[N]:\ |A|=m,\ \mathop{\mathrm{AP}}_k(A)\le L^{-\gamma}(m/N)^kN^2\rbrace
>  \le \binom Nm\exp[-c_1 m(\log(2+L))^\beta]
> ```
>
> for some $`c_1\gt 0`$ depending only on the fixed data. This counts not only independent sets but also sets with few progressions.

**Theorem** (Weighted random Erdős recurrence) · `thm:weighted`

> Suppose $`p_jN_j\ge 2^{\eta j}`$ eventually for some $`\eta\gt 0`$.
>
> **1\.** Under \[eq:dense\], if $`\sum_j \exp[-a(\log(2+L_j))^\beta]\lt \infty`$ for the constant $`a`$ in Theorem \[thm:upper\], then almost surely every $`A\subseteq R`$ with $`\mathcal M(A)=\infty`$ contains infinitely many $`k`$\-APs.
>
> **2\.** Without \[eq:dense\], if $`\sum_j \exp[-B_k\sqrt{\log(2+L_j)}]=\infty`$, then almost surely there exists a $`k`$\-AP-free $`A\subseteq R`$ with $`\mathcal M(A)=\infty`$.
>
> In both cases $`\mathcal M(R)=\infty`$ almost surely. All statements are simultaneous over the (uncountably many) subsets $`A`$ of the sampled set.

**Corollary** (Polylogarithmic oversampling is insufficient) · `cor:polylog`

> Fix $`k\ge3`$. At $`p_j=\min(1,2^{-j/(k-1)}(j+1)^D)`$, for any fixed $`D\ge0`$, almost surely there is a $`k`$\-AP-free set with divergent mass \[eq:mass\]. At $`p_j=\min(1,2^{-j/(k-1)}\exp[(\log(j+2))^t])`$ with $`t\gt 1/\beta`$, under \[eq:dense\] every divergent-mass subset almost surely has infinitely many $`k`$\-APs. The negative result also holds with $`0\lt t\lt 2`$ in the latter model. The intermediate range is not settled by these estimates.

**Corollary** (All progression lengths after subpolynomial thinning) · `cor:all`

> Assume \[eq:dense\] for every fixed $`k\ge3`$. If $`\log(1/p_j)=o(j)`$, then almost surely every $`A\subseteq R`$ with $`\mathcal M(A)=\infty`$ contains infinitely many APs of every finite length $`k\ge2`$.

<sub>Also in `main.tex`, not listed: 3 lemmas, 1 remark.</sub>

## Algebra

### hadamard_rank_allocation

**The exact Hadamard rank-budget frontier — A solution of the restricted-cut hierarchy for dyadic tensor products** — [`paper.tex`](packages/algebra/hadamard_rank_allocation/paper.tex)

Package notes: [`README.md`](packages/algebra/hadamard_rank_allocation/README.md).

**Theorem** (Exact Hadamard budget region) · `thm:hadamard`

> Let $`k=2^h`$, and index the wires by $`x\in\mathbb F_2^h`$. For $`y\in\mathbb F_2^h`$, let the sign pattern $`s_y(x)=(-1)^{x\cdot y}`$, with the wire $`x=0`$ as first wire. Let $`C`$ be any nonempty subset of the $`k`$ resulting cut types. If $`t_i=\tau\gt 0`$ for all $`i`$, then an arbitrary nonnegative budget profile $`a`$ on $`C`$ is attainable if and only if
>
> ```math
> \boxed{\ \sum_{s\in C}a_s^2\ge k^2\tau^2.\ }
> ```
>
> The region is identical for exact and algebraic border decompositions over every field.

*Proof uses an imported input. Sufficiency and necessity proved from the paper's lemmas, resting on two accepted inputs: Euclidean-price theorem and simultaneous-crossing theorem, not reverified.*

**Corollary** (The dyadic cut-count hierarchy) · `cor:hierarchy`

> For every $`k=2^h`$ and $`1\le M\le2^{k-1}`$,
>
> ```math
> \boxed{\gamma(k,M)=\frac{k}{\sqrt{\min(M,k)}}.}
> ```
>
> With $`t_i=\tau`$, multiply the right side by $`\tau`$. With $`M\le k`$, *every* $`M`$\-element subset of the Sylvester family attains the optimal common exponent; with $`M\ge k`$ the full family suffices. The conclusions also hold for border decompositions.

*Proof uses an imported input. Derived from the exact region theorem in the dyadic consequences section; depends on the accepted Euclidean-price and simultaneous-crossing inputs.*

**Corollary** (Vector obstruction) · `cor:vector`

> For any attainable budget $`a`$ and any unit vectors $`u_1,\ldots,u_k`$, at least one $`s\in C`$ obeys
>
> ```math
> a_s\ge\lVert \sum_i s_i t_i u_i\rVert.
> ```
>
> This includes algebraic border attainability.

**Theorem** (Universal squared-budget obstruction and rigidity) · `thm:lower`

> For every allowed family $`C`$, every exact or border attainable profile satisfies
>
> ```math
> \boxed{\sum_{s\in C}a_s^2\ge L^2,\qquad\max_{s\in C}a_s\ge\sqrt S.}
> ```
>
> If equality holds in the squared sum, the active rows $`C_+=\lbrace s:a_s\gt 0\rbrace`$ are pairwise orthogonal for the weighted inner product
>
> ```math
> \sum_i t_i s_i r_i=0\qquad(s\ne r\text{ in }C_+).
> ```
>
> In particular, there are at most as many active rows as positive-rate wires. If all $`t_i\gt 0`$ and exactly $`k`$ rows are active at equality, all rates are equal and their sign matrix is Hadamard.

**Corollary** (Finite-size form) · `cor:finite`

> For fixed dimensions $`d_i`$ and nonzero $`\ell=\sum\log_2d_i`$, put $`M=|C|`$, $`W_*=2\sqrt{\pi\ln(2k)}`$, and $`E=\sqrt{\ell W_*\log_2 M}`$. If the identity has a permitted exact or border decomposition with rank caps $`R_s`$ and $`b_s=\log_2\max(1,R_s)`$, then
>
> ```math
> \sum_s (b_s+E)^2\ge \ell^2,\quad
> \lVert b\rVert_2\ge\ell-\sqrt M\,E,\quad
> \max_s b_s\ge\max\lbrace \ell/\sqrt M,\sqrt{\sum_i\ell_i^2}\rbrace -E.
> ```

**Theorem** (Arbitrary budgets for a synchronized schedule) · `thm:upper`

> Let $`\mathcal C_{\rm sch}`$ be a schedule with $`r`$ rounds on weights $`t_i\ge0`$. For every nonempty subset $`C\subseteq\mathcal C_{\rm sch}`$, any nonnegative budgets on $`C`$ are attainable over every field provided
>
> ```math
> \boxed{\sum_{s\in C}a_s^2\ge 2^r S.}
> ```
>
> Cuts outside $`C`$ are genuinely omitted. The construction uses ordinary exact sums, so also proves border attainability.

**Theorem** (Grouped Hadamard frontier) · `thm:groups`

> Partition the wires into $`g=2^r`$ disjoint groups, each of positive total rate $`w_j=\sum_{i\text{ in group }j}t_i`$. Use a Hadamard cut on the group labels and expand it to the original wires by giving all wires in a group the same sign. For any nonempty subset $`C`$ of these $`g`$ types, budgets are attainable whenever
>
> ```math
> \sum_{s\in C}a_s^2\ge g\sum_{j=1}^g w_j^2.
> ```
>
> If all group totals are equal (not necessarily the individual rates), the exact and border allocation region is precisely $`\sum a_s^2\ge L^2`$.

**Corollary** (A quantitative non-dyadic approximation) · `cor:nondyadic`

> For equal rates $`1`$, let $`1\le M\le k`$, $`g=2^{\lceil\log_2 M\rceil}`$, and write $`k=ag+r_0`$ with $`0\le r_0\lt g`$. Then
>
> ```math
> \frac{k}{\sqrt M}\le\gamma(k,M)\le
> \sqrt{\frac{k^2+r_0(g-r_0)}{M}}.
> ```
>
> The same holds for border. In particular the ratio between the bounds is at most
>
> ```math
> \sqrt{1+g^2/(4k^2)}\le\sqrt{1+M^2/k^2}.
> ```
>
> It tends to one if $`M=o(k)`$ and equals one if $`g`$ divides $`k`$.

**Corollary** (Full family sufficient condition) · `cor:full`

> For any number of wires with arbitrary rates, any nonempty subset of all $`2^{k-1}`$ transversal types has its budgets attainable if
>
> ```math
> \sum_{s\in C}a_s^2\ge 2^{k-1}S.
> ```
>
> The other types may be forbidden, including at the boundary.

**Theorem** (Exact quadratic allocation region) · `thm:quadratic`

> Under \[eq:walsh\], the full-family budget profile $`a`$ is attainable if and only if $`\bar b\ge S`$, including in the border model. In particular for $`k=3`$ and positive $`t_i`$, put
>
> ```math
> c_{ij}=\tfrac14\sum_{s:s_1=1}b_s s_i s_j.
> ```
>
> Whenever the resulting $`3\times3`$ matrix $`G`$ in \[eq:walsh\] is positive semidefinite, the exact four-budget condition is $`\sum_s a_s^2\ge4S`$. This includes the entire neighborhood $`\max_s|b_s-\bar b|\le\min_i t_i^2`$.

<sub>Also in `paper.tex`, not listed: 2 definitions, 2 lemmas.</sub>

### partial_transpose_rank

**Sharp partial-transpose rank tradeoffs** — [`paper.tex`](packages/algebra/partial_transpose_rank/paper.tex)

Package notes: [`README.md`](packages/algebra/partial_transpose_rank/README.md).

**Theorem** (Exact asymmetric three-factor frontier) · `thm:ellipse`

> Under the two inputs of Section \[sec:inputs\], over every field,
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

> Under the real hypotheses of Theorem \[thm:cancel\],
>
> ```math
> \frac RD+\eta+\frac32\delta\ge1.
> ```
>
> The coefficients of $`\eta`$ and $`\delta`$ are separately sharp, and simultaneous equality occurs on grids dense in the triangle $`\eta,\delta\ge0`$, $`\eta+\delta\le1/2`$.

<sub>Also in `paper.tex`, not listed: 1 definition, 5 lemmas, 1 remark.</sub>

### restricted_crossing_research

**Restricted transversal decompositions of identity tensors — A sharp missing-cut theorem, rank-budget tradeoffs, and fusion laws** — [`paper.tex`](packages/algebra/restricted_crossing_research/paper.tex)

Package notes: [`README.md`](packages/algebra/restricted_crossing_research/README.md).

**Theorem** (Three-wire missing-cut theorem) · `thm:main`

> Suppose $`m=3`$, the weights are $`(a,b,b)`$, and $`0\lt a\le b`$. For any family of exactly three of the four transversal cuts, over every field,
>
> ```math
> \lim_{n\to\infty}\frac{\log_2\underline R_\mathcal C(d(n))}{n}
>  =\lim_{n\to\infty}\frac{\log_2 R_\mathcal C(d(n))}{n}
>  =\frac{a+\sqrt{a^2+8b^2}}{2}.
> ```
>
> In particular, for three equal dimensions $`N`$, the asymptotic exponents are as follows (independently of which cuts are selected):
>
> | Number of permitted cuts | Exact exponent in base $`N`$ | Approximation |
> | --- | --- | --- |
> | 1 | $`3`$ | $`3.0000`$ |
> | 2 | $`\sqrt5`$ | $`2.2361`$ |
> | 3 | $`2`$ | $`2.0000`$ |
> | 4 | $`\sqrt3`$ | $`1.7321`$ |

**Theorem** (Finite rank-budget certificate) · `thm:cert`

> Let $`\ell_i=\log_2 d_i\gt 0`$, $`A=\sum_i\ell_i`$, and choose arbitrary unit vectors $`u_i`$ in a real Euclidean space. Set $`S=\lbrace \pm u_i:1\le i\le m\rbrace`$ and
>
> ```math
> L_s=\left\lVert \sum_i s_i\ell_i u_i\right\rVert,\qquad K=\sqrt{A W(S)\log_2|\mathcal C|}.
> ```
>
> If $`I(d)`$ has a decomposition using $`\mathcal C`$ with integer caps $`B_s\ge1`$ (or belongs to the geometric border set with these caps), then for some $`s\in\mathcal C`$,
>
> ```math
> \log_2 B_s\ge L_s-K.
> ```
>
> Moreover $`W(S)\le\sqrt{4\pi\ln(2m)}`$.

**Corollary** (Semidefinite obstruction) · `cor:sdp`

> For weights $`a_i\gt 0`$, let
>
> ```math
> \mathcal E(a)=\lbrace G\in\mathbb R^{m\times m}:G=G^\mathsf T\succeq0,\ G_{ii}=a_i^2\rbrace .
> ```
>
> Every achievable budget vector, including in the border model, satisfies
>
> ```math
> \max_{G\in\mathcal E(a)}\min_{s\in\mathcal C}\big(s^\mathsf TGs-r_s^2\big)\le0.
> ```
>
> In particular the common exponent has lower limit at least
>
> ```math
> \Lambda(\mathcal C,a)=\sqrt{\max_{G\in\mathcal E(a)}\min_{s\in\mathcal C}s^\mathsf TGs}.
> ```
>
> The expression under the square root is a semidefinite program: maximize $`\lambda`$ subject to $`G\in\mathcal E(a)`$ and $`s^\mathsf TGs\ge\lambda`$ for every permitted $`s`$.

**Theorem** (Two permitted cuts) · `thm:two`

> For two distinct transversal cuts on any number of wires, partition the wires into two nonempty groups according to whether their signs in representatives of the two cuts agree or disagree. Let the two total weights be $`A_1,A_2\gt 0`$ and put $`S_0=A_1^2+A_2^2`$, $`M=A_1+A_2`$. A nonnegative budget pair $`(p,q)`$ is achievable, exactly or in the geometric border model, if and only if
>
> ```math
> p\ge M\quad\text{or}\quad q\ge M\quad\text{or}\quad p^2+q^2\ge2S_0.
> ```
>
> The optimal common exponent is $`\sqrt{A_1^2+A_2^2}`$.

**Theorem** (Exact portions of the symmetric three-cut budget region) · `thm:arc`

> For $`0\lt a\le b`$, define
>
> ```math
> f(r)=\sqrt{4b^2-r^2+2ar},\qquad M=a+2b.
> ```
>
> In both the exact and geometric border models, the least achievable budget $`s_*`$ for the last two cuts, with the first budget fixed at $`r`$, is
>
> ```math
> \begin{cases}
>  \sqrt{a^2+4b^2},&0\le r\le a,\\
>  f(r),&2a\le r\lt M,\\
>  0,&r\ge M.
>  \end{cases}
> ```
>
> On the intervening interval $`a\lt r\lt 2a`$, every achievable pair satisfies $`s_*\ge f(r)`$, while $`s_*=\sqrt{a^2+4b^2}`$ is achievable. No equality claim is made there.

**Corollary** (Quantitative deletion gap) · `cor:gap`

> For weights $`(a,b,b)`$, $`0\lt a\le b`$, the squared exponent rises from $`a^2+2b^2`$ with every cut available to $`R^2=aR+2b^2`$ with one cut deleted. The increase is $`a(R-a)\gt 0`$. In particular for dimensions all $`N`$, the ratio of restricted to unrestricted optimal ranks is $`N^{2-\sqrt3+o(1)}`$.

**Theorem** (Sharp fusion law) · `thm:fusion`

> Suppose each block has a common achievable exact rank budget $`R_j\gt 0`$ and a Euclidean Gram certificate with all its permitted signed sums of norm at least $`R_j`$. Then for the fused family the exact and border common exponents exist and both equal
>
> ```math
> R_{\mathrm{fused}}=\sqrt{\sum_{j=1}^k R_j^2}.
> ```
>
> The fused family also has a Gram certificate attaining this bound. More generally, common exact upper budgets always fuse according to \[eq:fuse\], and Gram lower certificates fuse by the same formula, whether or not they match.

**Corollary** (Exponentially sparse cut families) · `cor:sparse`

> For $`m=3k`$ equal wires of dimension $`N`$, divide them into $`k`$ triples and forbid one of the four cuts within each triple, allowing every relative orientation. Exactly $`6^k/2`$ global cuts are permitted out of $`8^k/2`$, and the restricted common rank exponent is $`2\sqrt{k}`$, versus $`\sqrt{3k}`$ without restrictions. The rank penalty is $`N^{(2-\sqrt3)\sqrt{k}+o(1)}`$ for every fixed $`k`$. If instead one fixes $`j`$ of the $`m`$ signs into a single rigid block (one cut), with all transversal choices allowed on the remaining $`m-j`$ singleton blocks and all relative orientations, the exact exponent is $`\sqrt{j^2+m-j}`$.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 2 remarks.</sub>

### simultaneous_crossing_law_2026-11-30

**Simultaneous Crossing Decompositions over Every Field — A restricted Fock construction and a sharp weighted rank law** — [`paper.tex`](packages/algebra/simultaneous_crossing_law_2026-11-30/paper.tex)

Package notes: [`README.txt`](packages/algebra/simultaneous_crossing_law_2026-11-30/README.txt).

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
> **(ii)** Assume the Euclidean-price package EP stated in Section \[sec:lower\]. Every finite decomposition satisfies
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

> Assume EP and use the dimensions in Theorem \[thm:main-result\]. Every decomposition into $`K_n=2^{o(n)}`$ nonzero pieces satisfies
>
> ```math
> \liminf_{n\to\infty}\frac1n
>        \log_2\max_s r(Q_s)c(Q_s)\ge2\sqrt{a^2+b^2}.
> ```
>
> The construction in this paper attains the reverse asymptotic inequality with $`K_n=O(n^2)`$. The conclusion remains true for border decompositions with specified per-piece rank budgets.

<sub>Also in `paper.tex`, not listed: 1 definition, 4 lemmas.</sub>

### tensor_rank_allocation_2026-12-01

**Sharp allocation laws for partial-transpose rank — Exact constrained frontiers, a Perron eigenvalue obstruction, and the limits of a two-stage construction** — [`paper.tex`](packages/algebra/tensor_rank_allocation_2026-12-01/paper.tex)

Package notes: [`README.md`](packages/algebra/tensor_rank_allocation_2026-12-01/README.md).

**Corollary** (Euclidean vector obstruction) · `cor:nf-obstruction`

> For every attainable allocation and every choice of unit vectors $`x_1,\ldots,x_m`$, at least one allowed cut satisfies
>
> ```math
> a_\epsilon\ge
>  \left\|\sum_i\epsilon_i t_i x_i\right\|.
> ```

**Theorem** (Three-type asymmetric frontier) · `thm:three-allocation`

> Assume the Euclidean spectral-price theorem and the integral shifted crossing theorem in the November 24, 2026 OpenAI manuscript. Over every field, the allocation $`(a,b)`$ is attainable if and only if
>
> ```math
> a\ge2u+v
>  \quad\hbox{or}\quad
>  (a-v)_+^2+b^2\ge4u^2+v^2.
> ```
>
> The same region holds for algebraic border decompositions over the algebraic closure of the field. Equivalently,
>
> ```math
> b_{\min}(a)=
>  \begin{cases}
>  \sqrt{4u^2+v^2},&0\le a\le v,\\
>  \sqrt{4u^2+v^2-(a-v)^2},&v\lt a\lt 2u+v,\\
>  0,&a\ge2u+v.
>  \end{cases}
> ```

**Theorem** (Two-class allocation theorem) · `thm:two-classes`

> Put
>
> ```math
> Q=\sum_{i=3}^m t_i^2,\qquad S=u^2+v^2+Q,\qquad
>  T=\sqrt{(u+v)^2+Q}.
> ```
>
> Assuming Euclidean spectral prices and integral shifted crossing, the budgets $`(a,b)`$ are attainable over every field if and only if
>
> ```math
> \boxed{\quad a\ge T\quad\text{or}\quad b\ge T
>              \quad\text{or}\quad a^2+b^2\ge2S.\quad}
> ```
>
> The same statement holds for algebraic border decompositions.

**Theorem** (Sharp Euclidean obstruction for three unequal wires) · `thm:perron`

> For vectors $`v_1,v_2,v_3`$ of lengths $`a,b,c`$, respectively, define
>
> ```math
> p_1=\|-v_1+v_2+v_3\|,\quad
>  p_2=\|v_1-v_2+v_3\|,\quad
>  p_3=\|v_1+v_2-v_3\|.
> ```
>
> Then
>
> ```math
> \max_{v_i:\,\|v_i\|=a_i}\min\lbrace p_1,p_2,p_3\rbrace =\rho,
>  \qquad (a_1,a_2,a_3)=(a,b,c).
> ```
>
> The maximizing Gram matrix is unique. It has diagonal $`(a^2,b^2,c^2)`$ and every off-diagonal entry equal to $`-q`$, where $`q\gt 0`$ is the unique solution of
>
> ```math
> 2q^3+Sq^2=a^2b^2c^2,
>  \qquad \rho^2=S+2q.
> ```
>
> It has rank two, so a planar placement suffices.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### uncrossing_few_cut_types

**Uncrossing wires with few cut types — Simultaneous pieces, a semidefinite bound and Hadamard families** — [`paper/paper.tex`](packages/algebra/uncrossing_few_cut_types/paper/paper.tex)

Package notes: [`README.md`](packages/algebra/uncrossing_few_cut_types/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (simultaneous crossing \[SC\], after \[AnthropicETH, App. B\]) `thm:S`; Theorem (Euclidean prices \[EG, Theorem 1.1 and Section 2\]) `thm:P`; Theorem (vector obstruction \[Peng,PT\]) `thm:B`.

**Theorem** (Hadamard families) · `thm:H`

> **(i)** For $`k=2^m`$ and every $`t\in[0,\infty)^k`$, $`\upsilon(\mathcal{H}_k,t)=\lVert t\rVert_2`$: the $`k`$ Sylvester types attain the optimum of all $`2^{k-1}`$ types.
>
> **(ii)** For every $`k`$ there is a family of at most $`2^{\lceil\log_2k\rceil}\lt 2k`$ cut types with $`\upsilon=\lVert t\rVert_2`$ for all $`t`$.
>
> **(iii)** For equal rates, a family with $`\upsilon=\lVert t\rVert_2`$ has at least $`k`$ cut types. More precisely, any family of $`m`$ cut types has $`\upsilon\ge\lVert t\rVert_1/\sqrt m`$.

**Theorem** (when is the lower bound the unrestricted one) · `thm:OA`

> Let $`t_i\gt 0`$ for all $`i`$ and let $`\mathcal{E}`$ be a family of cut types.
>
> **(i)** $`\Phi(\mathcal{E},t)=\lVert t\rVert_2^2`$ if and only if there is a probability vector $`\pi`$ on $`\mathcal{E}`$ with $`\sum_\varepsilon\pi_\varepsilon\varepsilon_i\varepsilon_j=0`$ for all $`i\ne j`$, that is, $`\mathcal{E}`$ carries a weighted orthogonal array of strength two. Such a family has at least $`k`$ elements, and exactly $`k`$ only if its patterns are the rows of a Hadamard matrix.
>
> **(ii)** If $`\mathcal{E}`$ consists of $`m`$ pairwise orthogonal patterns and all $`t_i=\tau`$, then $`\Phi(\mathcal{E},t)=k^2\tau^2/m`$, which equals the general bound $`\lVert t\rVert_1^2/m`$.
>
> **(iii)** $`\Phi(\mathcal{E}_A\star\mathcal{E}_B)=\Phi(\mathcal{E}_A)+\Phi(\mathcal{E}_B)`$ and $`\upsilon(\mathcal{E}_A\star\mathcal{E}_B)^2\le\upsilon(\mathcal{E}_A)^2+\upsilon(\mathcal{E}_B)^2`$ for families on disjoint sets of wires, where $`\mathcal{E}_A\star\mathcal{E}_B`$ consists of the patterns $`(\varepsilon_A,\pm\varepsilon_B)`$.

**Theorem** (four equal wires) · `thm:four`

> Let $`k=4`$ and $`t=(\tau,\tau,\tau,\tau)`$.
>
> **(i)** The least uncrossing exponent of a family of $`m`$ cut types is $`4\tau/\sqrt{\min(m,4)}`$, for every $`1\le m\le8`$.
>
> **(ii)** Up to permutations of the wires and reversals of their orientation there are $`15`$ nonempty families of cut types. For $`14`$ of them $`\upsilon^2=\Phi`$, with the values in Table \[tab:atlas\]; for the remaining one $`\tfrac12(1+\sqrt{13})\,\tau\le\upsilon\le4\tau/\sqrt3`$, an interval of relative width $`0.3\%`$. Fusion schemes attain the exact value in $`8`$ of the $`14`$ classes.

**Theorem** (planar cuts) · `thm:planar`

> Let $`\mathcal{P}_k`$ consist of the $`k`$ cut types $`(-,\dots,-,+,\dots,+)`$, the cuts of $`k`$ concurrent coplanar wires by lines through the common point, and let all $`t_i=\tau`$. Then $`\Phi(\mathcal{P}_k,t)=\tau^2/\sin^2(\pi/2k)`$,
>
> ```math
> \frac{\tau}{\sin(\pi/2k)}\ \le\ \upsilon(\mathcal{P}_k,t)\ \le\ \frac{\lceil k/4\rceil\,\tau}{\sin(\pi/8)},
>    \qquad\text{and}\quad \upsilon(\mathcal{P}_k,t)=\frac{\tau}{\sin(\pi/2k)}\quad\text{for }k=2,3,4 .
> ```
>
> For $`k`$ divisible by $`4`$, $`\upsilon(\mathcal{P}_k,t)/(k\tau)`$ lies between $`2/\pi\approx0.6366`$ and $`1/(4\sin(\pi/8))\approx0.6533`$.

**Proposition** (limit of the method) · `prop:limit`

> Let the terminals be placed at arbitrary points $`x_i^{\pm}`$ of a Hilbert space, let $`u_i`$ be the unit vector of $`x_i^+-x_i^-`$ (any unit vector if the two points coincide), and let $`c`$ be a cut with centres $`p`$ for $`L(c)`$ and $`q`$ for $`R(c)`$. Then
>
> ```math
> \sum_{x\in L(c)}t_x\lVert x-p\rVert+\sum_{x\in R(c)}t_x\lVert x-q\rVert+\rho_c\lVert p-q\rVert
>  -\sum_it_i\lVert x_i^+-x_i^-\rVert\ \ge\ \bigl(\rho_c-\lVert V_c(u)\rVert\bigr)\lVert p-q\rVert,
> ```
>
> where $`t_x=t_i`$ for a terminal of wire $`i`$. Consequently, if $`\rho`$ satisfies the conclusion of Theorem \[thm:B\] for all unit vectors, then at every placement and for every choice of centres some term has a two-centre bound at least the price of the target.

**Proposition** (semidefinite form) · `prop:sdp`

> Let $`\mathcal{C}`$ be a family of cuts, $`v_c=(\varepsilon_i(c)t_i)_i`$, and let $`\Phi(\mathcal{C},t)`$ be defined as in Section 1.3 with $`v_c`$ in place of $`v_\varepsilon`$.
>
> **(a)** $`\upsilon(\mathcal{C},t)^2\ge\Phi(\mathcal{C},t)`$; more precisely $`(\rho,\dots,\rho)`$ satisfies the conclusion of Theorem \[thm:B\] for all unit vectors if and only if $`\rho^2\ge\Phi(\mathcal{C},t)`$.
>
> **(b)** With $`\pi`$ ranging over probability vectors on $`\mathcal{C}`$ and $`M_\pi=\sum_c\pi_cv_cv_c^{\mathsf T}`$,
>
> ```math
> \Phi(\mathcal{C},t)=\min_{\pi}\ \max_{G}\ \langle G,M_\pi\rangle
>  =\min_{\pi,y}\Bigl\lbrace \sum_iy_i:\ \mathop{\mathrm{Diag}}(y)\succeq M_\pi\Bigr\rbrace .
> ```
>
> **(c)** For a family of $`m`$ cut types, $`\Phi\ge\max\bigl(\lVert t\rVert_2^2,\ \lVert t\rVert_1^2/m\bigr)`$.

**Proposition** · `prop:three`

> $`\upsilon(\lbrace ++++,\,++--,\,+-+-\rbrace )=4/\sqrt3`$.

**Proposition** · `prop:five`

> $`\upsilon(\lbrace ++++,\,+++-,\,++-+,\,++--,\,+-++\rbrace )=\sqrt{3+\sqrt5}`$.

Stated in the paper but not proved there:

**Theorem** (simultaneous crossing \[SC\], after \[AnthropicETH, App. B\]) · `thm:S`

> Let $`a,b\gt 0`$ and $`d_n=2^{an+o(n)}`$, $`e_n=2^{bn+o(n)}`$. For every $`n`$ there are $`O(n^2)`$ tensors $`A_{n,j}`$ and numbers $`\lambda_{n,j}\in[-1,1]`$ such that $`E_{X_+X_-}(d_n)\otimes E_{Y_+Y_-}(e_n)=\sum_jA_{n,j}`$ and, uniformly in $`j`$,
>
> ```math
> \begin{aligned}
> \log_2\mathop{\mathrm{rk}}_+(A_{n,j})&\le n\sqrt{(a^2+b^2)(1+\lambda_{n,j})}+o(n),\\
>  \log_2\mathop{\mathrm{rk}}_-(A_{n,j})&\le n\sqrt{(a^2+b^2)(1-\lambda_{n,j})}+o(n).
> \end{aligned}
> ```
>
> This holds over every field.

*Imported input: the packet assumes it and does not prove it.*

**Theorem** (Euclidean prices \[EG, Theorem 1.1 and Section 2\]) · `thm:P`

> Let $`K`$ be a real Hilbert space. There is an assignment of a number $`H(T;x)\ge0`$ to every nonzero tensor $`T`$ over $`\mathbb{F}`$ whose sites are placed at points $`x`$ of $`K`$, with the following properties for every finite set $`S'\subset K`$ of positive diameter.
>
> **(P1)** A wire of dimension $`d`$ between sites at $`p,q\in K`$ has price $`\lVert p-q\rVert\log_2d`$.
>
> **(P2)** There are a constant $`w(S')\gt 0`$ and a spectral point $`F_{S'}`$ on tensors with sites in $`S'`$, in the sense of Strassen \[Str\], such that $`H(T;x)=w(S')\log_2F_{S'}(T)`$. Thus $`F_{S'}`$ is monotone under restriction, multiplicative under tensor product and additive under direct sum, and the price does not change when unused sites are added.
>
> **(P3)** For an algebraically closed field, if $`H(U;x)\le B`$ for all nonzero $`U`$ in a set of tensors of a fixed format, then the same holds on its Zariski closure.

*Imported input: the packet assumes it and does not prove it.*

**Theorem** (vector obstruction \[Peng,PT\]) · `thm:B`

> Let $`\mathcal{C}`$ be any family of cuts, let $`\log_2d_i(n)\ge nt_i-o(n)`$, and let $`\rho\in[0,\infty)^{\mathcal{C}}`$. Suppose that for infinitely many $`n`$ the tensor $`W_n`$ is a sum $`\sum_{c\in\mathcal{C}}T_c`$ with $`\mathop{\mathrm{rk}}_c(T_c)\le2^{n\rho_c}`$, or, over the algebraic closure of $`\mathbb{F}`$, a limit of such sums in the Zariski topology. Then for all unit vectors $`u_1,\dots,u_k`$ in a real Hilbert space there is $`c\in\mathcal{C}`$ with $`\rho_c\ge\lVert V_c\rVert`$, where $`V_c=\sum_i\varepsilon_i(c)t_iu_i`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper/paper.tex`, not listed: 1 definition, 3 lemmas.</sub>

## Probability and statistical mechanics

### binary_convolution_research

**Binary convolution under arbitrary nuisance — Sharp noise loss, determinant asymptotics, and boundary estimates from real ultraflat polynomials** — [`binary_convolution.tex`](packages/probability-and-statistical-mechanics/binary_convolution_research/binary_convolution.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/binary_convolution_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported real-ultraflat existence theorem) `thm:input`.

**Theorem** (Simultaneous binary convolution theorem) · `thm:main`

> There are real sign polynomials $`p_n`$ through every sufficiently large integer length and numbers $`\varepsilon_n\to0`$ for which the following hold.
>
> **(i)** **All lengths and boundary phases.** Normalized full linear convolution by $`p_n/\sqrt n`$, on every finite input support, has all singular values in $`[1-\varepsilon_n,1+\varepsilon_n]`$. The same assertion holds for $`p_n(U_{M,\theta})/\sqrt n`$, simultaneously for every $`M\ge n`$ and every $`\theta\in\mathbb R`$, where $`U_{M,\theta}^M=e^{i\theta}\mathrm I`$ is the unitary cyclic shift.
>
> **(ii)** **Arbitrary nuisance.** Select finitely many target columns, indexed by $`S`$, and any disjoint nuisance columns, indexed by $`T`$. Infinite $`T`$ is allowed in bilateral linear convolution. Let $`H`$ be the Gram matrix of the target columns after orthogonal projection away from the closed span of the nuisance columns. Then, with $`r=|S|`$,
>
> ```math
> 1\le(H^{-1})_{jj}\le K(\varepsilon_n),\qquad
>  K(\varepsilon_n)^{-r}\le\det H\le1.
> ```
>
> In particular the individual variance penalty and the log-volume loss per target are $`O(\varepsilon_n^2)`$, uniformly in all choices of $`S,T,M,\theta`$.
>
> **(iii)** **Exact worst-case loss for linear convolution.** For bilateral convolution, $`K(\varepsilon_n)`$ in \[eq:main-nuisance\] can be replaced by
>
> ```math
> \nu_n=\int_0^{2\pi}\frac{1}{g_n(t)}\,\frac{dt}{2\pi}.
> ```
>
> This is the exact worst-case single-target factor, attained when every other bilateral coefficient is nuisance, and approached by finite nuisance sets. Moreover,
>
> ```math
> \frac1{b_nF(p_n)}\le\nu_n-1\le\frac1{a_nF(p_n)},
>  \qquad (\nu_n-1)F(p_n)\longrightarrow1.
> ```
>
> **(iv)** **Asymptotically maximal circulant determinants.** If $`D_{\rm circ}(n)`$ is the maximum absolute determinant of a real $`n\times n`$ sign circulant, then
>
> ```math
> \log D_{\rm circ}(n)=\frac n2\log n-o(n),\qquad
>  \frac{D_{\rm circ}(n)^{2/n}}n\longrightarrow1.
> ```
>
> The constructed circulants have condition number tending to one.

*Proof uses an imported input. Proved in paper; assumes imported real ultraflat existence theorem thm:input (explicitly "we assume this theorem is correct").*

**Theorem** (Sharp waveform-specific nuisance constant) · `thm:nu`

> Assume $`a\le g\le b`$ with $`a\gt 0`$. In bilateral convolution define $`\nu=\int g^{-1}\,\frac{dt}{2\pi}`$. Then
>
> ```math
> \sup_{\substack{J\subset\mathbb Z\text{ finite}\\0\in J}}
>  (G_J^{-1})_{00}=(G^{-1})_{00}=\nu.
> ```
>
> It is also the maximum when arbitrary nuisance subsets are permitted. For every finite target set $`S`$ and disjoint possibly infinite $`T`$,
>
> ```math
> 1\le(H^{-1})_{jj}\le\nu\le K(a,b),\qquad
>  \nu^{-|S|}\le\det H\le1.
> ```
>
> Finally,
>
> ```math
> \nu-1=\int\frac{(g-1)^2}{g}\,\frac{dt}{2\pi},
>  \qquad \frac1{bF}\le\nu-1\le\frac1{aF}.
> ```

**Proposition** (The determinant bound is the exact infimum) · `prop:sharp-volume`

> For a fixed word whose polynomial has no zero on the unit circle, and every positive integer $`s`$,
>
> ```math
> \inf_{\substack{S,T\subset\mathbb Z\text{ finite, disjoint}\\|S|=s}}
>  \det\bigl(G_{SS}-G_{ST}G_T^{-1}G_{TS}\bigr)=\nu^{-s}.
> ```
>
> Thus the waveform-specific volume bound is sharp at every target size, even when the infimum is restricted to finite nuisance sets.

**Proposition** (Local correlation-energy bounds) · `prop:local`

> Let $`J`$ be finite or countable and let $`E_J=G_J-\mathrm I`$. For $`j\in J`$,
>
> ```math
> \frac1b\sum_{k\in J\setminus\lbrace j\rbrace }|G_{jk}|^2
>  \le (G_J^{-1})_{jj}-1
>  \le\frac1a\sum_{k\in J\setminus\lbrace j\rbrace }|G_{jk}|^2.
> ```
>
> For finite $`J`$,
>
> ```math
> \frac{\mathop{\mathrm{tr}} E_J^2}{2b}\le-\log\det G_J
>  \le\frac{\mathop{\mathrm{tr}} E_J^2}{2a}.
> ```

**Theorem** (Uniform cyclic determinant and inverse formulas) · `thm:cycle`

> For $`M\ge2n-1`$ and every $`\theta`$,
>
> ```math
> \begin{aligned}
> \frac1{4bF}&\le
>  -\frac1M\log|\det A_{M,\theta}|\le\frac1{4aF},\\
>  \frac1{bF}&\le\nu_{M,\theta}-1\le\frac1{aF},\qquad
>  \nu_{M,\theta}:=\frac1M\sum_{k=0}^{M-1}g_k^{-1}.
> \end{aligned}
> ```
>
> Every diagonal entry of $`(A_{M,\theta}^*A_{M,\theta})^{-1}`$ equals $`\nu_{M,\theta}`$. All principal-column nuisance bounds hold with this number in place of $`K(a,b)`$.

**Corollary** (A uniform Gaussian information formula) · `cor:info`

> Define
>
> ```math
> I_{M,\theta}(\rho)=\frac1{2M}\log\det(\mathrm I+\rho A_{M,\theta}^*A_{M,\theta}),
>  \qquad I_0(\rho)=\tfrac12\log(1+\rho).
> ```
>
> For $`M\ge2n-1`$, $`\rho\ge0`$, and $`t=\rho/(1+\rho)`$, put $`a_\rho=1+t(a-1)`$ and $`b_\rho=1+t(b-1)`$. Then
>
> ```math
> \frac{t^2}{4b_\rho F}
>  \le I_0(\rho)-I_{M,\theta}(\rho)
>  \le\frac{t^2}{4a_\rho F}.
> ```
>
> For the real cyclic/negacyclic models this is the per-coordinate mutual information loss for an isotropic Gaussian input with signal-to-noise ratio $`\rho`$. It is not a claim about optimized power allocation.

**Theorem** (Uniform boundary convergence) · `thm:boundary`

> For every $`M\ge n`$ and every $`\theta`$,
>
> ```math
> |\nu_{M,\theta}-\nu|\le Bq^{\lceil M/d\rceil}.
> ```
>
> For $`J=\lbrace 0,\ldots,m-1\rbrace`$, $`j\in J`$, and $`D=\min(j+1,m-j)`$, the distance to the omitted coordinates,
>
> ```math
> 0\le\nu-(G_J^{-1})_{jj}
>  \le Bq^{2\lceil D/d\rceil}.
> ```

Stated in the paper but not proved there:

**Theorem** (Imported real-ultraflat existence theorem) · `thm:input`

> For every $`\varepsilon\in(0,1)`$ there is $`n_0`$ such that every integer $`n\ge n_0`$ admits a polynomial
>
> ```math
> p(z)=\sum_{j=0}^{n-1}s_jz^j,\qquad s_j\in\lbrace -1,1\rbrace ,
>  \qquad
>  (1-\varepsilon)\sqrt n\le |p(z)|\le(1+\varepsilon)\sqrt n\quad(|z|=1).
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `binary_convolution.tex`, not listed: 2 lemmas, 1 remark.</sub>

### bipartite_tempering_research

**Uniform entropy barriers for graph-pattern penalties — A bipartite first-order transition that survives replica exchange** — [`article.tex`](packages/probability-and-statistical-mechanics/bipartite_tempering_research/article.tex)

Package notes: [`README.txt`](packages/probability-and-statistical-mechanics/bipartite_tempering_research/README.txt).

Imported inputs, stated below but not proved in the packet: Theorem (Source input: OpenAI family 161) `thm:source`.

**Corollary** · `cor:smallp`

> There are a rational $`p\in(0,1/2)`$ and a finite step graphon $`W_0`$ of mean $`p`$ for which $`\Delta_H(W_0)\gt 0`$.

**Theorem** (Weighted cubic bound) · `thm:cubic`

> Let $`H`$ be a finite simple graph, $`m=e(H)`$, and let $`W`$ be a graphon with mean $`0\lt p\le1/2`$. Then
>
> ```math
> t(H,W)\ge p^m-\frac{\|W-p\|_2^3}{(1-p)^3}.
> ```

**Proposition** (Entropy cost) · `prop:entropy`

> Under the same assumptions,
>
> ```math
> D_p(W)\ge\|W-p\|_2^2
>  \ge(1-p)^2\bigl(\Delta_H(W)_+\bigr)^{2/3}.
> ```
>
> Moreover, $`D_p(W)=0`$ if and only if $`W=p`$ almost everywhere.

**Proposition** (Common barrier) · `prop:barrier`

> For every $`\theta\in\Theta_B`$ and every mean-$`p`$ graphon,
>
> ```math
> F_\theta(W)\le f_B(q(W)),\qquad
>  f_B(x)=Bx-M^2x^{2/3}.
> ```
>
> The function $`f_B`$ has its unique minimum on $`[0,\infty)`$ at $`a_B=8M^6/(27B^3)`$, with value $`-b_B=-4M^6/(27B^2)`$. On the region $`q(W)\le a_B`$, the constant graphon is the unique maximizer of $`F_\theta`$, with maximum zero.

**Theorem** (Threshold, coexistence, and jump) · `thm:transition`

> The critical parameter is finite and positive, and satisfies
>
> ```math
> (1-p)^2p^{-m/3}\le\beta_c
>  \le\frac{D_p(W_0)}{\Delta(W_0)}.
> ```
>
> The following statements hold.
>
> **(i)** For $`0\le\beta\lt \beta_c`$, the constant graphon is the unique maximizer and $`\Psi(\beta)=0`$.
>
> **(ii)** At $`\beta_c`$, the maximum is zero and is attained both by the constant graphon and by at least one nonconstant graphon $`W_*`$. Every nonconstant maximizing graphon at this point has
>
> ```math
> \Delta(W_*)\ge\frac{(1-p)^6}{\beta_c^3},\qquad
>  \delta_\square(W_*,p)\ge\frac{(1-p)^6}{4m\beta_c^3}.
> ```
>
> **(iii)** For $`\beta\gt \beta_c`$, $`\Psi(\beta)\gt 0`$ and every maximizer has
>
> ```math
> \Delta(W)\gt \frac{(1-p)^6}{\beta^3}.
> ```
>
> **(iv)** If $`\mathcal M_c`$ is the set of maximizers at $`\beta_c`$, then
>
> ```math
> \Psi'_-(\beta_c)=0,\qquad
>  \Psi'_+(\beta_c)=\max_{W\in\mathcal M_c}\Delta(W)
>  \ge\frac{(1-p)^6}{\beta_c^3}\gt 0.
> ```

**Theorem** (Repulsive pattern bridges cannot remove the barrier) · `thm:replicas`

> Fix $`p\in(0,1/2]`$ and $`B\gt 0`$, with $`\Theta_B`$ indexing all finitely supported nonnegative pattern penalties as above. Suppose some fixed $`\theta^\star\in\Theta_B`$ has $`\Psi(\theta^\star)\gt 0`$.
>
> For each $`n`$, choose $`L_n\ge1`$ with
>
> ```math
> \log L_n=o(n^2),
> ```
>
> and coefficient vectors $`\theta_{n,1},\ldots,\theta_{n,L_n}\in\Theta_B`$, at least one of which equals $`\theta^\star`$. Their finite supports may depend arbitrarily on $`n`$ and on the replica; there is no uniform bound on pattern number or size. Let $`K_n`$ be any time-homogeneous Markov chain on $`\Omega_n^{L_n}`$ with stationary distribution
>
> ```math
> \pi_n=\bigotimes_{j=1}^{L_n}\mu_{n,\theta_{n,j}}.
> ```
>
> Assume there is one bound $`k_n=o(n^2)`$, uniform over all replicas, such that every possible transition $`\mathbf G=(G_1,\ldots,G_{L_n})\to \mathbf G'=(G'_1,\ldots,G'_{L_n})`$ admits a permutation $`\sigma`$ for which
>
> ```math
> |E(G_i)\mathbin{\triangle}E(G'_{\sigma(i)})|
>  \le k_n\qquad\text{for every }i.
> ```
>
> Then
>
> ```math
> \boxed{\displaystyle
>  \liminf_{n\to\infty}\frac{\log t_{\rm mix}^{(n)}(1/4)}{n^2}
>  \ge b_B=\frac{4(1-p)^6}{27B^2}\ge\frac1{432B^2}.}
> ```
>
> More precisely, with $`\mathcal A_n=A_n^{L_n}`$ and $`\nu_n=\pi_n(\,\cdot\mid\mathcal A_n)`$, for every $`0\lt \gamma\lt b_B`$,
>
> ```math
> \begin{aligned}
> \mathbb P_{\nu_n}\!\left(\tau_{\mathcal A_n^c}
>        \le\lfloor e^{\gamma n^2}\rfloor\right)&\longrightarrow0,
>        \\
>  \left\|\nu_nK_n^{\lfloor e^{\gamma n^2}\rfloor}-\pi_n\right\|_{\mathrm{TV}}
>        &\longrightarrow1.
> \end{aligned}
> ```

**Corollary** (Bipartite instance) · `cor:maininstance`

> Accept Theorem \[thm:source\]. There is a fixed rational $`p\in(0,1/2)`$ such that Theorem \[thm:replicas\] applies to the single bipartite pattern $`H`$ in that theorem, for every $`B\ge\beta_\star\gt \beta_c`$. It continues to apply to arbitrary auxiliary simple-pattern penalties of total strength at most $`B`$, even if their finite families depend on $`n`$ and the replica with unbounded number and size, provided the fixed single-pattern target remains in the ladder.

*Proof uses an imported input. Follows from Theorem replicas and cor:smallp; begins "Accept Theorem source" (imported OpenAI family 161 bipartite counterexample).*

**Corollary** · `cor:uniformstart`

> Let $`\theta^\star\in\Theta_B`$ have $`\Psi(\theta^\star)\gt 0`$, and let $`K_n`$ preserve $`\mu_{n,\theta^\star}`$, with a uniform worst-case bound $`k_n=o(n^2)`$ on the number of edge edits per step. Start from $`G_0\sim\mu_{n,0}=G(n,N_n)`$. For every $`0\lt \gamma\lt b_B`$, the probability of leaving $`A_n`$ by time $`\lfloor e^{\gamma n^2}\rfloor`$ tends to zero, and the total-variation distance from $`\mu_{n,\theta^\star}`$ at that time tends to one.

Stated in the paper but not proved there:

**Theorem** (Source input: OpenAI family 161) · `thm:source`

> Let $`H`$ be the incidence graph of the $`22`$ triples on $`13`$ points listed in Appendix \[app:pattern\]. Then $`H`$ is connected and bipartite, has $`35`$ vertices and $`66`$ edges, and there exists a finite simple graph $`G_0`$ with at least one edge such that
>
> ```math
> \frac{\hom(H,G_0)}{|V(G_0)|^{35}}
>  \lt \left(\frac{2|E(G_0)|}{|V(G_0)|^2}\right)^{66}.
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `article.tex`, not listed: 3 lemmas, 2 remarks.</sub>

### critical_stick_intersections

**Critical intersections of random stick sums — A complete boundary theorem, common divisor exponents, and rare macroscopic coincidences in random permutations** — [`critical_stick_intersections.tex`](packages/probability-and-statistical-mechanics/critical_stick_intersections/critical_stick_intersections.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/critical_stick_intersections/README.md).

**Theorem** (Complete intersection and measure classification) · `thm:main`

> For the fixed parameters above, almost surely all the following hold.
>
> **(i)** If $`D\le0`$, then
>
> ```math
> \boxed{J=A.}
> ```
>
> In particular this conclusion includes the exact critical boundary $`D=0`$.
>
> **(ii)** If $`D\gt 0`$, then $`\mathop{\mathrm{dim_{\mathrm H}}} J=D`$. For every $`b\in A`$, the intersection has dimension $`D`$ in every right neighborhood of $`b`$ inside $`(b,1)`$, and in every left neighborhood inside $`(0,b)`$, whenever that side is nonempty.
>
> **(iii)** If $`D\gt 0`$ and $`L\ne\varnothing`$, then $`\mathcal H^D(J)=0`$. More strongly, for every $`0\le c\lt a\sqrt{2\Theta}`$, the gauge
>
> ```math
> h_c(r)=r^D
>  \exp\!\left(c\sqrt{\log(1/r)\log\log\log(1/r)}\right)
> ```
>
> defined for sufficiently small $`r\gt 0`$ satisfies $`\mathcal H^{h_c}(J)=0`$.
>
> **(iv)** The intersection has positive Lebesgue measure if and only if $`a\theta_i\gt 1`$ for every $`i`$. In that case it has positive Lebesgue measure in each of the one-sided neighborhoods in (ii).

**Theorem** (Quantitative avoidance at and below criticality) · `thm:avoidance`

> If $`D=0`$, there is a finite deterministic constant $`C`$, depending on $`A,\boldsymbol\theta,I`$, such that
>
> ```math
> \mathbb P({\cal E}_I(\varepsilon))
>        \le\frac{C}{\sqrt{1+\log(1/\varepsilon)}}
>        \qquad(0\lt \varepsilon\lt \varepsilon_0).
> ```
>
> If $`D\lt 0`$, put $`\beta=\ell-1`$. Then
>
> ```math
> \mathbb P({\cal E}_I(\varepsilon))\le C\varepsilon^\kappa,\qquad
>  \kappa=\max_{0\le z\le1}
>        \lbrace \beta z-\Theta(M^z-1)\rbrace \gt 0.
> ```
>
> These are upper bounds. No matching lower bound for the geometric event is asserted.

**Proposition** (Null measure at the product dimension) · `prop:product-null`

> If $`L\ne\varnothing`$, then
>
> ```math
> \mathcal H^d\left(\prod_iK_i\right)=0
>                   \quad\hbox{almost surely}.
> ```
>
> If $`D\le0`$, then $`\mathcal H^{k-1}(\prod_iK_i)=0`$ almost surely.

**Theorem** (Positive-dimensional accumulation at every digit) · `thm:positive-dimension`

> If $`D\gt 0`$, then almost surely $`\dim_{\rm H}J=D`$. More precisely, for every $`b\in A`$ and every $`\eta\gt 0`$,
>
> ```math
> \dim_{\rm H}\bigl(J\cap(b,\min\lbrace 1,b+\eta\rbrace )\bigr)=D
>        \quad\text{if }b\lt 1,
> ```
>
> and
>
> ```math
> \dim_{\rm H}\bigl(J\cap(\max\lbrace 0,b-\eta\rbrace ,b)\bigr)=D
>        \quad\text{if }b\gt 0.
> ```

**Theorem** (A family of null gauges) · `thm:gauge`

> Suppose $`D\gt 0`$ and $`L\ne\varnothing`$, and set $`v=a^2\Theta`$. For every $`0\le c\lt \sqrt{2v}`$, almost surely
>
> ```math
> \mathcal H^{h_c}(J)=0,\qquad
>  h_c(r)=r^D
>    \exp\!\left(c\sqrt{\log(1/r)\log\log\log(1/r)}\right)
> ```
>
> for all sufficiently small $`r`$. In particular $`\mathcal H^D(J)=0`$.

**Theorem** (Exact threshold for positive intersection measure)

> Almost surely,
>
> ```math
> \mathop{\mathrm{Leb}}(J)\gt 0
>  \quad\Longleftrightarrow\quad
>  \theta_i\log M\gt 1\quad\text{for every }i.
> ```
>
> In the strict regime, the intersection has positive Lebesgue measure in every right neighborhood of each digit $`b\lt 1`$ in $`A`$, and every left neighborhood of each digit $`b\gt 0`$ in $`A`$.

**Theorem** (The sharp first-power versus second-power transition)

> Assume the accepted prime-predecessor partition theorem catalogued in OpenAI family 011 \[WebPD\]: for a uniformly sampled prime $`3\le p\le X`$, $`W(p-1)`$ converges in distribution to $`\mathop{\mathrm{PD}}(1)`$. Choose any fixed number $`k\ge2`$ of primes independently at each cutoff. Then the random compact sets
>
> ```math
> (\mathcal D_q(p_1-1),\ldots,\mathcal D_q(p_k-1))
> ```
>
> converge jointly in Hausdorff metric to independent finite-alphabet stick sets $`K_{1,q},\ldots,K_{k,q}`$ with alphabet $`A_q`$ and parameter one. For their common limiting set $`J_q=\bigcap_iK_{i,q}`$:
>
> **1\.** If $`q=1`$ and $`k\ge4`$, then $`J_q=\lbrace 0,1\rbrace`$ almost surely.
>
> **2\.** If $`q\ge2`$, then $`J_q`$ has positive Lebesgue measure almost surely, for every fixed $`k`$. It has positive measure in every one-sided neighborhood of every applicable digit $`j/q`$.
>
> Thus passing from each integer to its square is already sufficient to change the limiting common-exponent set from its two forced endpoints to a set of positive length, however large the fixed number of independently sampled integers.

**Theorem** (Finite intersections and their countable limit) · `thm:finite-countable`

> Let $`K_1,K_2,\ldots`$ be independent digit-sum sets with the same finite alphabet $`A\subset[0,1]`$, containing $`0,1`$, and the same parameter $`\theta\gt 0`$. Put $`J_k=\bigcap_{i=1}^kK_i`$ and $`J_\infty=\bigcap_{i=1}^{\infty}K_i`$. Then, almost surely,
>
> ```math
> J_\infty=A.
> ```
>
> For every $`k\ge1`$ and $`0\le r\le1`$,
>
> ```math
> \mathbb P\lbrace d_{\rm H}(J_k,A)\gt r\rbrace
>        \le(1-r^\theta)^k\le e^{-kr^\theta},
> ```
>
> and
>
> ```math
> \mathbb E\,d_{\rm H}(J_k,A)
>  \le
>  \frac{\Gamma(1+1/\theta)\Gamma(k+1)}
>       {\Gamma(k+1+1/\theta)}
>  \sim\Gamma(1+1/\theta)k^{-1/\theta}.
> ```
>
> The asymptotic in \[eq:finite-countable-mean\] is for its displayed upper bound, not an asserted equivalent for the expected distance. If additionally $`\theta\log|A|\gt 1`$, then on one event of probability one every finite $`J_k`$ has positive Lebesgue measure in every available one-sided neighborhood of every digit of $`A`$, even though $`J_\infty=A`$.

**Theorem** (Finite-sample transfer with an explicit error) · `thm:ewens-transfer`

> Let $`\sigma_i`$ be independent Ewens permutations of sizes $`n_i`$ and parameters $`\theta_i\gt 0`$. For every $`\varepsilon\geq0`$ and $`\eta\gt 0`$,
>
> ```math
> \begin{aligned}
> &\mathbb P\left\lbrace \exists t\in I:
>    \max_i\mathop{\mathrm{dist}}
>        \bigl(t,\mathcal I_{n_i}(\sigma_i)\bigr)\leq\varepsilon\right\rbrace
>  \\
>  &\hspace{12mm}\leq
>  q_{I,\boldsymbol\theta}(\varepsilon+\eta)
>   +\frac1{2\eta}\sum_{i=1}^k\frac{c_{\theta_i}}{\sqrt{n_i}}.
>  \qquad(E6)
> \end{aligned}
> ```

**Corollary** (Critical macroscopic invariant sizes) · `cor:critical-ewens`

> Assume the critical balance below. The estimate for $`q_{I,\boldsymbol\theta}`$ is supplied by Theorem \[thm:avoidance\]:
>
> ```math
> \begin{aligned}
>  \sum_{i=1}^k\min\lbrace 1,\theta_i\log2\rbrace &=k-1,\\
>  q_{I,\boldsymbol\theta}(r)
>  &\leq\frac{C_{I,\boldsymbol\theta}}
>              {\sqrt{1+\log(1/r)}}
>  \quad(0\lt r\lt r_0).
>  \end{aligned}
>  \qquad(E7)
> ```
>
> For independent Ewens permutations $`\sigma_1,\ldots,\sigma_k`$ of the same size $`n`$ and these parameters, and every $`0\lt \delta\lt 1/2`$,
>
> ```math
> \begin{aligned}
>  &\mathbb P\left\lbrace
>    \begin{gathered}
>    \exists m\in\mathbb Z\cap[\delta n,(1-\delta)n]:\\
>    \text{each }\sigma_i\text{ has an invariant set of size }m
>    \end{gathered}
>    \right\rbrace \\
>  &\hspace{12mm}=O_{\delta,\boldsymbol\theta}
>                          \bigl((\log n)^{-1/2}\bigr).
>  \end{aligned}
>  \qquad(E8)
> ```
>
> More generally, for every fixed $`a\gt 0`$, the same bound holds for the existence of a common $`t\in[\delta,1-\delta]`$ whose distance from each normalized invariant-size set is at most $`n^{-a}`$. For every deterministic sequence $`\varepsilon_n\downarrow0`$, that probability tends to zero. The statements remain valid for unequal sizes with $`n`$ replaced by $`\min_i n_i`$ in their rate conditions.

**Theorem** (Rare clusters of common invariant subsets) · `thm:ewens-clusters`

> Let $`0\lt \delta\lt 1/2`$ and $`\theta_i\gt 0`$ be fixed. Put $`s=\sum_i\theta_i`$ and
>
> ```math
> C_{\delta,\boldsymbol\theta}
>  =\frac{1}{\prod_i\Gamma(\theta_i)}
>       \int_\delta^{1-\delta}[t(1-t)]^{s-k}\,dt\gt 0.
> ```
>
> For independent Ewens permutations of size $`n`$,
>
> ```math
> \mathbb E X_n
>  \sim C_{\delta,\boldsymbol\theta}\,n^{1+s-k}.
>  \qquad(E9)
> ```
>
> If the critical balance in (E7) holds, then
>
> ```math
> \begin{aligned}
>  \mathbb P(X_n\gt 0)&=O((\log n)^{-1/2}),\\
>  \mathbb E(X_n\mid X_n\gt 0)
>        &\gg n^{1+s-k}\sqrt{\log n}.
>  \end{aligned}
>  \qquad(E10)
> ```
>
> and
>
> ```math
> \frac{\mathbb E X_n^2}{(\mathbb E X_n)^2}
>        \gg\sqrt{\log n}.
>  \qquad(E11)
> ```
>
> In the unsaturated critical case $`\theta_i\log2\lt 1`$ for every $`i`$, the mean exponent is
>
> ```math
> 1+s-k=(k-1)\left(\frac1{\log2}-1\right)\gt 0.
> ```
>
> Hence $`X_n`$ tends to zero in probability although its expectation diverges as a positive power of $`n`$.

**Theorem** (Exact finite common core) · `thm:heterogeneous`

> If $`D\le0`$, then almost surely
>
> ```math
> \boxed{\displaystyle
>  \bigcap_{i=1}^k K_i=A_*\cap\bigcap_{i\in S}K_i.}
> ```
>
> Thus, if every factor is active, the intersection is exactly $`\bigcap_iA_i`$. If every alphabet equals the same $`A`$, the answer is exactly $`A`$, regardless of the saturated factors.

**Proposition** (Critical avoidance for unequal alphabets) · `prop:heterogeneous-avoidance`

> Suppose $`D=0`$ and let $`I\subset[0,1]\setminus A_{\mathrm{all}}`$ be nonempty and compact. There are finite deterministic constants $`C,\varepsilon_0\gt 0`$ such that
>
> ```math
> \mathbb P\left\lbrace \exists x\in I:
>        \max_i\mathop{\mathrm{dist}}(x,K_i)\le\varepsilon\right\rbrace
>  \le\frac{C}{\sqrt{1+\log(1/\varepsilon)}}
>  \qquad(0\lt \varepsilon\lt \varepsilon_0).
> ```
>
> The restriction is away from the union of all alphabets, not merely from $`A_*`$, and no matching lower bound is asserted.

<sub>Also in `critical_stick_intersections.tex`, not listed: 7 lemmas, 1 remark.</sub>

### four_state_critical_scaling_2026-11-30

**Finite-size Gaussian laws and sharp repetition costs for four-state tree broadcasting** — [`main.tex`](packages/probability-and-statistical-mechanics/four_state_critical_scaling_2026-11-30/main.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/four_state_critical_scaling_2026-11-30/README.md).

Imported inputs, stated below but not proved in the packet: Proposition (Accepted repository input) `prop:input`.

**Theorem** (Two-parameter finite-depth Gaussian law) · `thm:main`

> Accept the input in \[prop:input\]. Fix $`d\ge2`$, $`\alpha\in\mathbb R`$, and, for sufficiently large $`N`$, use
>
> ```math
> d\lambda_N^2=1+\frac{\alpha}{N},\qquad
>  3\sqrt N\,\eta_N^2\longrightarrow b\in(0,\infty].
> ```
>
> Then
>
> ```math
> \sqrt N\,m_N\longrightarrow\rho_d(\alpha,b).
> ```
>
> For independent standard normal $`Z_1,\ldots,Z_4`$, with $`\bar Z=(Z_1+\cdots+Z_4)/4`$,
>
> ```math
> N^{1/4}(p_N-\mathsf u)
>  \ \Longrightarrow\
>  \sqrt{\frac{\rho_d(\alpha,b)}{12}}\,
>  (Z_1-\bar Z,\ldots,Z_4-\bar Z).
> ```
>
> This distributional limit also holds conditional on any fixed root spin. Moreover,
>
> ```math
> \begin{aligned}
> N^{1/4}V_N&\longrightarrow
>        \sqrt{\frac{\rho_d(\alpha,b)}{2\pi}},\\
>  N^{1/4}\bigl(B_N(1)-1/4\bigr)&\longrightarrow
>        \frac{\mu_4}{\sqrt{12}}\sqrt{\rho_d(\alpha,b)},\\
>  \sqrt N\,I_N&\longrightarrow \frac12\rho_d(\alpha,b),
> \end{aligned}
> ```
>
> where
>
> ```math
> \mu_4=\mathbb E\max_i Z_i
>  =\frac{3}{2\sqrt\pi}+\frac{3}{\pi^{3/2}}\arcsin(1/3)
>  \simeq1.029375373 .
> ```

*Proof uses an imported input. Accept the input in prop:input (OpenAI Potts moment-saving proposition); remaining proof in sections 02-04.*

**Theorem** (Sharp repetition complexity) · `thm:repetition-main`

> Under \[thm:main\], write $`\rho=\rho_d(\alpha,b)`$. If $`k_N/\sqrt N\to a\in[0,\infty)`$, then
>
> ```math
> B_N(k_N)\longrightarrow\mathcal A(a\rho).
> ```
>
> If $`k_N/\sqrt N\to\infty`$, then
>
> ```math
> \frac{-\log(1-B_N(k_N))}{k_N/\sqrt N}
>  \longrightarrow\frac{\rho}{3}.
> ```
>
> For fixed target success $`s\in(1/4,1)`$, the minimum number $`K_N(s)`$ satisfies
>
> ```math
> \frac{K_N(s)}{\sqrt N}\longrightarrow
>        \frac{\mathcal A^{-1}(s)}{\rho}.
> ```
>
> For any target errors $`\varepsilon_N\downarrow0`$, the minimum number giving error at most $`\varepsilon_N`$ satisfies
>
> ```math
> K_N^{\rm err}(\varepsilon_N)
>  =\left(\frac3{\rho}+o(1)\right)
>      \sqrt N\log\frac1{\varepsilon_N}.
> ```

**Theorem** (Repeated weak symmetric experiments) · `thm:repeated-weak`

> For each $`n`$, let $`Q_{n,1},\ldots,Q_{n,4}`$ be the conditional observation laws of an experiment with a uniform four-valued input. Suppose the experiment is invariant under relabeling the four input states. Write
>
> ```math
> Q_n=\frac14\sum_{a=1}^4Q_{n,a},\qquad
>  p_{n,i}=\frac14\frac{dQ_{n,i}}{dQ_n},\qquad
>  S_{n,i}=4p_{n,i}-1,
>  \qquad m_n=\frac14\mathbb E_{Q_n}|S_n|^2.
> ```
>
> Precisely, the symmetry hypothesis means that the law of the posterior vector $`p_n`$ under $`Q_n`$ is invariant under every permutation of its four coordinates. Assume $`m_n\gt 0`$, $`m_n\to0`$, and, for fixed constants $`c\gt 0`$ and $`C\lt \infty`$,
>
> ```math
> 4p_{n,i}\ge c\quad Q_n\text{-almost surely for all }i,
>  \qquad \mathbb E_{Q_n}|S_n|^4\le C m_n^2.
> ```
>
> Let $`B_n(k)`$ be the optimal probability of recovering the input from $`k`$ observations which are independent conditional on that same input. Define
>
> ```math
> \mathcal A(t)=\int_{-\infty}^{\infty}
>        \phi(z)\Phi\!\left(z+\sqrt{4t/3}\right)^3\,dz,
>  \qquad t\ge0,
> ```
>
> where $`\phi`$ and $`\Phi`$ are the standard normal density and distribution function. For any sequence of positive integers $`k_n`$:
>
> **1\.** If $`k_nm_n\to t\in[0,\infty)`$, then $`B_n(k_n)\to\mathcal A(t)`$.
>
> **2\.** If $`k_nm_n\to\infty`$, then $`B_n(k_n)\to1`$ and, more precisely,
>
> ```math
> \frac{-\log\bigl(1-B_n(k_n)\bigr)}{k_nm_n}\longrightarrow\frac13.
> ```
>
> For $`t\gt 0`$, the limiting posterior experiment, conditional on input $`a`$, has scores equivalent up to a common additive constant to
>
> ```math
> \sqrt{4t/3}\,(Z_1,Z_2,Z_3,Z_4)+\frac{4t}{3}e_a,
>  \qquad Z_1,\ldots,Z_4\ \text{independent }N(0,1).
> ```
>
> The limiting posterior is the softmax of these scores.

Stated in the paper but not proved there:

**Proposition** (Accepted repository input) · `prop:input`

> There is a class $`\mathcal C`$ of symmetric posterior laws containing the fully revealing and uninformative experiments, closed under channel steps with parameters in $`[0,1]`$ and under products of observations independent conditional on the input. For $`\mu,\nu\in\mathcal C`$,
>
> ```math
> m(\mu\star\nu)\le m(\mu)+m(\nu)
>  -\frac{F_4(\mu)m(\nu)+m(\mu)F_4(\nu)}{1000}.
> ```

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `main.tex`, not listed: 7 lemmas, 1 remark.</sub>

### hidden_common_noise_research

**Sharp One-Bit Information Bounds for Hidden Common Noise — Convex entropy radii, equality cases, and fractional resampling** — [`paper.tex`](packages/probability-and-statistical-mechanics/hidden_common_noise_research/paper.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/hidden_common_noise_research/README.md).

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

> In Theorem \[thm:main\] the following are all equality cases.
>
> **1\.** If $`\mu((0,1))\gt 0`$, equality holds exactly for soft coordinates $`u(x)=a x_i`$, including $`a=0`$.
>
> **2\.** If $`\mu=(1-q)\delta_0+q\delta_1`$ with $`0\lt q\lt 1`$, equality holds exactly when $`\left\lvert u(x)\right\rvert`$ is constant. Equivalently, $`u=a f`$ for a balanced Boolean $`f`$ and $`0\lt a\le1`$, or $`u=0`$.
>
> **3\.** If $`\mu=\delta_0`$ or $`\mu=\delta_1`$, every balanced $`u`$ is an equality case.

**Proposition** (Quantitative radial stability) · `prop:radial-stability`

> Let $`u`$ be a nonzero real field on any finite probability space, with $`\left\lvert u\right\rvert\le1`$, and put $`M=\mathcal R(u)`$. For every $`0\lt c\lt 1`$,
>
> ```math
> c\mathcal R(u)-\mathcal R(cu)\ge
>  \frac{c(1-c)}{256\mathcal R(u)}\mathop{\mathrm{Var}}(u^2).
> ```
>
> No balance hypothesis is required for this analytic inequality. The constant $`1/256`$ is explicit; no optimality of that constant is claimed.

**Corollary** (An explicit information deficit) · `cor:reset-stability`

> For balanced $`u`$ and $`\mu=(1-q)\delta_0+q\delta_1`$, $`0\lt q\lt 1`$,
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

> For $`0\lt \alpha\lt 1`$, define $`N^\alpha`$ by $`N^\alpha\chi_S=|S|^\alpha\chi_S`$, with $`0^\alpha=0`$. For every balanced interior $`u`$,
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
> These bounds are exact, independently of $`n`$ and $`\alpha`$. For interior nonzero $`u`$, equality in \[eq:fractionalD\] forces $`u`$ to be a soft coordinate.

**Corollary** (Several stages with dependent environmental qualities) · `cor:stages`

> Consider finitely many successive stages. Their quality vector $`(R_1,\ldots,R_m)\in[0,1]^m`$ may have arbitrary dependence but is independent of the input and summary. Conditional on this entire vector, the stage and coordinate errors are independent. Then the sharp bound \[eq:main\] holds with
>
> ```math
> \bar\rho=\mathbb E\left[\prod_{j=1}^mR_j\right].
> ```
>
> If the qualities are independent, this equals $`\prod_j\mathbb E R_j`$.

<sub>Also in `paper.tex`, not listed: 2 lemmas, 3 remarks.</sub>

### ising_locality_and_smooth_volume_2026-11-30

**An inverse-radius obstruction to local sampling at the tree Ising reconstruction threshold** — [`critical_ising_locality.tex`](packages/probability-and-statistical-mechanics/ising_locality_and_smooth_volume_2026-11-30/critical_ising_locality.tex)

**Exact Volume Complexity Arbitrarily Close to a Euclidean Ball — A direct permanent encoding in analytic strictly convex bodies** — [`smooth_volume_complexity.tex`](packages/probability-and-statistical-mechanics/ising_locality_and_smooth_volume_2026-11-30/smooth_volume_complexity.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/ising_locality_and_smooth_volume_2026-11-30/README.md).

#### `critical_ising_locality.tex`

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
> \mathbb P(\mathcal R\gt R)\ge K_d(R),\qquad R=0,1,2,\ldots.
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
> Only the covariance identities \[eq:isingcov\], not the other features of the Ising law, are needed for \[eq:criticalmse\].

**Theorem** (Below-threshold formula) · `thm:general`

> Let $`0\le\theta\le b^{-1/2}`$ and set $`q=b\theta^2\in[0,1]`$. For an integer $`n\gt 2R`$, define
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
> Every exact determining radius satisfies the same lower bounds for $`\mathbb P(\mathcal R\gt R)`$.

**Corollary** (Diverging expected radius) · `cor:mean`

> For $`0\lt q\lt 1`$, every exact determining radius obeys
>
> ```math
> \mathbb E\mathcal R\ge
>  \frac{d\eta_*}{2(d-1)q}
>  \log\frac1{1-q^2}.
> ```
>
> More precisely, there is a constant $`C_d\lt \infty`$, independent of the coding and of $`q`$ sufficiently close to one, such that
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
> \mathop{\mathrm{Cov}}(Y_o,Y_v)=0\qquad\text{whenever }\mathop{\mathrm{dist}}(o,v)\gt 2R.
> ```
>
> Then every invariant joining of $`X`$ and $`Y`$ satisfies \[eq:exactroot\] for every $`n\gt 2R`$, and therefore \[eq:strongsimple\] and \[eq:uniformsimple\]. At criticality the squared error is at least $`K_d(R)`$. This includes every field whose random variables on sets separated by distance greater than $`2R`$ are independent, whether or not that field is an IID factor.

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

#### `smooth_volume_complexity.tex`

**Theorem** (Near-sphere volume encoding) · `thm:main`

> Let $`n\ge1`$ and $`0\lt \delta\le(112n^2M_n)^{-1}`$. Define
>
> ```math
> K_{X,\delta}=\left\lbrace (x,y)\in\mathbb R^n\times\mathbb R:
>  \left\lVert x\right\rVert^2\le1,\quad
>  y^2\le(1-\left\lVert x\right\rVert^2)(1+\delta P_X(x))^2\right\rbrace .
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
> For an integer $`k\ge2`$ and rational $`0\lt \varepsilon\le1/2`$, the explicit choice
>
> ```math
> \delta=\delta_{n,k,\varepsilon}:=
>  \frac{\varepsilon}{112(2n+1)^{k+2}(4n)^n}
> ```
>
> makes the boundary an $`\varepsilon`$\-small $`C^k`$ perturbation of the sphere, in the extension norm specified in Section \[sec:regularity\], and puts every principal curvature in $`[1-\varepsilon,1+\varepsilon]`$.

**Corollary** (Arithmetic and border lower bounds) · `cor:lower`

> Accept the repository theorem \[eq:input-lower\]. For any allowed nonzero choice of $`\delta`$ depending only on $`n`$, each arithmetic circuit computing $`V_{n,\delta}(X)`$ on a nonempty real open subset of $`(-1,1)^{n^2}`$ has more than $`L(n)-4`$ gates for all sufficiently large $`n`$. The identical conclusion holds for formal border circuits computing the polynomial $`V_{n,\delta}`$. In particular it holds with $`\delta=\delta_{n,k,\varepsilon}`$, for every prescribed $`k`$ and $`\varepsilon`$ as above, even when $`\varepsilon`$ decreases with $`n`$.

*Proof uses an imported input. Accept the repository theorem (input-lower); exact part proved from it (s+4&gt;L(n)).*

<sub>Also in `smooth_volume_complexity.tex`, not listed: 1 definition, 2 lemmas.</sub>

### proveit_memory_and_intermittency_2026-12-01

**Two extensions of the ProveIt theorem collection — Random-density intermittency and a hierarchy of graph memory times** — [`overview.tex`](packages/probability-and-statistical-mechanics/proveit_memory_and_intermittency_2026-12-01/overview.tex)

**A saturation transition for arithmetic collisions — Exact environment moments, heavy tails of random density norms, and a two-branch large-deviation law** — [`papers/intermittency_collision.tex`](packages/probability-and-statistical-mechanics/proveit_memory_and_intermittency_2026-12-01/papers/intermittency_collision.tex)

**A hierarchy of noise scales for minimally sensitive graph and hypergraph properties** — [`papers/noise_hierarchy.tex`](packages/probability-and-statistical-mechanics/proveit_memory_and_intermittency_2026-12-01/papers/noise_hierarchy.tex)

Package notes: [`README.txt`](packages/probability-and-statistical-mechanics/proveit_memory_and_intermittency_2026-12-01/README.txt).

#### `papers/intermittency_collision.tex`

**Theorem** (Exact moment spectrum and typical exponent) · `thm:moments`

> For every nondegenerate finite digit law as above and every real $`q\gt 0`$,
>
> ```math
> \lim_{t\to\infty}\frac1t\log\mathbb E F_U(t)^q
>        =-\tau(q),\qquad
>  \tau(q)=\min\lbrace q,1-a^q\rbrace .
> ```
>
> Almost surely,
>
> ```math
> \lim_{t\to\infty}\frac{-\log F_U(t)}t=\min\lbrace h,1\rbrace .
> ```
>
> For $`0\lt q\le1`$, an upper bound with exponent $`\tau(q)`$ has a constant prefactor unless $`q=1-a^q`$, in which case a prefactor $`C_q(1+t)`$ suffices. For $`q\gt 1`$, the prefactor $`C_q(1+t)^{q-1}`$ suffices.

**Theorem** (Density norms with an exact heavy-tail exponent) · `thm:density`

> Suppose $`h\gt 1`$, equivalently $`a\lt e^{-1}`$, and let $`\kappa`$ be given by \[eq:kappa\]. Almost surely $`\mu_U`$ has a density $`f_U\in L^2(\mathbb R)`$. With
>
> ```math
> Z_U=\int_{\mathbb R}f_U(x)^2\,\mathrm d x,
> ```
>
> one has
>
> ```math
> \begin{aligned}
> \lim_{t\to\infty}\frac{e^t}{2}F_U(t)&=Z_U
>                     &&\text{almost surely},\\
>  \lim_{t\to\infty}e^{qt}\mathbb E F_U(t)^q&=2^q\mathbb E Z_U^q
>                     &&(0\lt q\lt \kappa),\\
>  \mathbb E Z_U^q\lt \infty&\quad\Longleftrightarrow\quad 0\lt q\lt \kappa
>                     &&(q\gt 0),\\
>  \mathbb P(Z_U\gt z)&\ge(1-\kappa)z^{-\kappa}
>                     &&(z\ge1),\\
>  \lim_{z\to\infty}\frac{\log\mathbb P(Z_U\gt z)}{\log z}&=-\kappa.
> \end{aligned}
> ```
>
> In particular $`Z_U`$ is finite almost surely and has infinite mean. The density $`f_U`$ is only asserted to belong to $`L^2`$; no differentiability is claimed. Its autocorrelation is continuous. Theorem \[thm:Pareto\] below strengthens \[eq:log-tail\] to $`\mathbb P(Z_U\gt z)\sim C_{A,w}z^{-\kappa}`$ and identifies its finite, strictly positive constant.

**Theorem** (Complete large deviations in the saturation regime) · `thm:ldp`

> Suppose $`h\ge1`$, and put $`V_t=-t^{-1}\log F_U(t)`$ for $`t\gt 0`$. If $`h\gt 1`$, let
>
> ```math
> x_*=h(1-\kappa)\in(0,1),\qquad I(r)=r\log r-r+1,
>  \quad I(0)=1,
> ```
>
> and define
>
> ```math
> J_h(x)=
>  \begin{cases}
>   I(x/h),&0\le x\le x_*,\\
>   \kappa(1-x),&x_*\le x\le1,\\
>   +\infty,&x\notin[0,1].
>  \end{cases}
> ```
>
> At $`h=1`$ define $`J_1(x)=I(x)`$ on $`[0,1]`$ and $`+\infty`$ elsewhere. Then $`V_t`$ satisfies a large-deviation principle on $`\mathbb R`$ with speed $`t`$ and good rate function $`J_h`$. In particular, for every fixed $`0\lt x\lt 1`$,
>
> ```math
> \lim_{t\to\infty}\frac1t\log\mathbb P(V_t\le x)=-J_h(x).
> ```
>
> No assertion of \[eq:leftldp\] at $`x=0`$ is intended: a point event is different from the neighborhoods used in the large-deviation principle.

**Proposition** (The critical moment has a logarithmic factor) · `prop:critical-prefactor`

> If $`h\gt 1`$ and $`\kappa\in(0,1)`$ solves $`a^\kappa=1-\kappa`$, then there are constants $`0\lt c\lt C\lt \infty`$ such that, for all $`t\ge1`$,
>
> ```math
> c\,t e^{-\kappa t}\le\mathbb E F_U(t)^\kappa
>       \le C\,t e^{-\kappa t}.
> ```
>
> Equivalently, at $`\varepsilon=e^{-t}`$ the critical moment is comparable to $`\varepsilon^\kappa\log(1/\varepsilon)`$.

**Theorem** (Regular variation of the density energy) · `thm:Pareto`

> Suppose $`a\lt e^{-1}`$, let $`h=-\log a`$, and let $`\kappa\in(0,1)`$ solve $`a^\kappa=1-\kappa`$. Write $`Z=\left\lVert f_U\right\rVert_2^2`$, $`Z'=\left\lVert f_{\sigma U}\right\rVert_2^2`$, and $`M=a/U_1`$. Then
>
> ```math
> \mathbb P(Z\gt z)\sim C_{A,w}\,z^{-\kappa}\qquad(z\to\infty),
> ```
>
> where the finite, strictly positive constant is
>
> ```math
> C_{A,w}=\frac{\mathbb E\bigl[Z^\kappa-(MZ')^\kappa\bigr]}
>  {\kappa\bigl((1-\kappa)^{-1}-h\bigr)}.
> ```
>
> The difference inside the expectation is nonnegative and integrable, even though both individual $`\kappa`$th moments are infinite. In particular, if
>
> ```math
> B_{A,w}=\sum_{b\lt c\,;\,b,c\in A}\frac{w_bw_c}{c-b},
>  \qquad m_\kappa=(1-\kappa)^{-1}-h,
> ```
>
> then
>
> ```math
> 1-\kappa\le C_{A,w}\le
>  \frac{B_{A,w}^{\kappa}}{\kappa m_\kappa}\lt \infty.
> ```

**Theorem** (Arithmetic collision intermittency) · `thm:arithmetic`

> Assume the arithmetic input in Definition \[def:input\]. For every fixed integer $`k\ge1`$, real $`q\gt 0`$, and fixed $`t\gt 0`$,
>
> ```math
> \lim_{X\to\infty}\mathbb E_{3\le p\le X}F_{k,p}(t)^q
>           =\mathbb E F_{k,U}(t)^q.
> ```
>
> Consequently
>
> ```math
> \lim_{t\to\infty}\frac1t\log\!\left(
>     \lim_{X\to\infty}\mathbb E_{3\le p\le X}F_{k,p}(t)^q\right)
>        =-\min\lbrace q,1-a_k^q\rbrace .
> ```
>
> For $`k=1,2`$, the almost-sure limiting collision exponents are $`\log2`$ and $`\log(8/3)`$, respectively. For every $`k\ge3`$ the exponent is one, the limiting average-logarithm measure has an $`L^2`$ density $`f_{k,U}`$, and
>
> ```math
> F_{k,U}(t)=2Z_{k,U}e^{-t}+o_U(e^{-t}),\qquad
>  Z_{k,U}=\left\lVert f_{k,U}\right\rVert_2^2.
> ```
>
> For $`k\ge3`$, if $`\kappa_k\in(0,1)`$ solves $`1-\kappa_k=a_k^{\kappa_k}`$, then
>
> ```math
> \mathbb E Z_{k,U}^q\lt \infty\ \Longleftrightarrow\ 0\lt q\lt \kappa_k,
>  \qquad
>  \mathbb P(Z_{k,U}\gt z)\sim C_k z^{-\kappa_k},
> ```
>
> where $`C_k\in(0,\infty)`$ is given by \[eq:Pareto-constant\] for the binomial digit law. Also $`\mathbb P(Z_{k,U}\gt z)\ge(1-\kappa_k)z^{-\kappa_k}`$ for $`z\ge1`$. At $`q=\kappa_k`$, the inner prime average in \[eq:arithmoments\] is comparable to $`t e^{-\kappa_k t}`$ for $`t\ge1`$. For $`0\lt q\lt \kappa_k`$, it is asymptotic to $`2^q\mathbb E Z_{k,U}^q e^{-qt}`$. The rate in Theorem \[thm:ldp\], with $`h=-\log a_k`$, describes the corresponding limiting environment collision probabilities. All arithmetic limits here take $`X\to\infty`$ before $`t\to\infty`$.

**Corollary** (An arithmetic form of the deviation rate) · `cor:arithmetic-LDP`

> Assume Definition \[def:input\], fix $`k\ge3`$, and write $`h_k=-\log a_k`$. For $`0\lt x\lt 1`$, define
>
> ```math
> P_{k,X}(t,x)=\mathbb P_{3\le p\le X}
>                   \lbrace F_{k,p}(t)\ge e^{-xt}\rbrace .
> ```
>
> Then
>
> ```math
> \begin{aligned}
> \lim_{t\to\infty}\frac1t\log
>        \left(\liminf_{X\to\infty}P_{k,X}(t,x)\right)
>  &=-J_{h_k}(x),\\
>  \lim_{t\to\infty}\frac1t\log
>        \left(\limsup_{X\to\infty}P_{k,X}(t,x)\right)
>  &=-J_{h_k}(x).
> \end{aligned}
> ```
>
> Using both inner envelopes avoids a continuity assumption on the distribution of the conditional collision mass itself.

<sub>Also in `papers/intermittency_collision.tex`, not listed: 1 definition, 6 lemmas, 1 remark.</sub>

#### `papers/noise_hierarchy.tex`

**Theorem** (Universal hierarchy and mixed-noise transition) · `thm:main`

> Fix $`r\ge2`$, $`0\lt \eta\lt 1/2`$, $`v_0\gt 0`$ and $`A_0\lt \infty`$. There are positive constants $`c,C,D`$, depending only on these four parameters, such that the following holds for all sufficiently large $`n`$. Suppose
>
> ```math
> p\in[\eta,1-\eta],\qquad V\ge v_0,\qquad
>  I(f)\le A_0\ell^\alpha.
> ```
>
> Then, with $`\varepsilon_n=D n^{-1/5}\ell^\alpha`$, every $`\mathbf t\ge0`$ satisfies
>
> ```math
> \begin{aligned}
> \left(\frac12-\varepsilon_n\right)e^{-C U_n(\mathbf t)}
>  &\le R_f(\mathbf t)
>  \le e^{-c U_n(\mathbf t)}
>        +\varepsilon_n e^{-\sum_jt_j},\\
>  1-R_f(\mathbf t)
>  &\le\varepsilon_n+
>  C\left[\sum_{j=1}^{r-1}
>           \bigl(t_j\ell^{j\beta}\bigr)^{1/j}
>              +t_r\ell^\alpha\right].
> \end{aligned}
> ```
>
> Consequently, for any sequence obeying \[eq:assumptions\],
>
> ```math
> \begin{aligned}
> \mathbb P\lbrace f(X)\ne f(X^{\mathbf t_n})\rbrace \longrightarrow0
>  &\quad\Longleftrightarrow\quad U_n(\mathbf t_n)\longrightarrow0,\\
>  \bigl\|\mathcal L(f(X),f(X^{\mathbf t_n}))
>        -\mathcal L(f(X))^{\otimes2}\bigr\|_{\mathrm{TV}}\longrightarrow0
>  &\quad\Longleftrightarrow\quad U_n(\mathbf t_n)\longrightarrow\infty.
> \end{aligned}
> ```
>
> If $`U_n`$ is bounded above and bounded away from zero, neither conclusion holds: normalized covariance stays bounded away from both zero and one.

**Corollary** (Two clocks for ordinary graphs) · `cor:graph`

> For $`r=2`$, every property satisfying \[eq:assumptions\] has independent-edge noise scale $`(\log n)^{-2}`$ and vertex-star noise scale $`(\log n)^{-1}`$. With the above normalization, a single edge has correlation $`e^{-t}`$ under either process. The two observation scales differ by a factor of order $`\log n`$.

**Theorem** (Dense spectral supports) · `thm:geometry`

> Under \[eq:assumptions\], the event $`d_*(\mathcal S)\gt \kappa\log n`$ has probability $`1-O(n^{-1/5}\ell^\alpha)`$. For every $`K\gt 0`$, with probability at least $`1-\delta-B_0/K`$ one has simultaneously
>
> ```math
> b_0\ell^\alpha\lt s(\mathcal S)\le K\ell^\alpha,
>  \qquad c_0\ell^\beta\lt v(\mathcal S)\le{rK\over\kappa}\ell^\beta,
> ```
>
> where $`c_0=((r-1)!\kappa)^\beta`$. On the same event the edge density inside the support's own vertex set is at least
>
> ```math
> \frac{s(\mathcal S)}{\binom{v(\mathcal S)}r}
>  \ge\frac{(r-1)!\,\kappa^r}{(rK)^{r-1}}.
> ```

**Proposition** (Exact ordering of the resampling models) · `prop:ordering`

> For every nonempty $`r`$\-uniform support $`S`$,
>
> ```math
> 1\le\lambda_1(S)\le\lambda_2(S)\le\cdots\le\lambda_r(S).
> ```
>
> Consequently $`R_{f,1}(t)\ge R_{f,2}(t)\ge\cdots\ge R_{f,r}(t)`$ for every Boolean function of positive variance, without any symmetry or influence assumption.

**Corollary** (All integrated correlation scales) · `cor:integrated`

> Let $`R_{f,j}(t)`$ mean that only the $`j`$\-set process runs. For every fixed real $`q\gt 0`$,
>
> ```math
> \int_0^\infty t^{q-1}R_{f,j}(t)\,\mathrm d t
>  =\Gamma(q)\mathbb E\lambda_j(\mathcal S)^{-q}
>  =\Theta\bigl((\log n)^{-qj/(r-1)}\bigr).
> ```
>
> In particular its integrated correlation time is $`\Theta((\log n)^{-j/(r-1)})`$.

**Theorem** (Clique examples and critical profiles) · `thm:profile`

> Along \[eq:nk\], the two properties
>
> ```math
> f_k^{\rm pres}=\boldsymbol1_{\lbrace Z_k\gt 0\rbrace },\qquad
>  f_k^{\rm par}=Z_k\pmod2
> ```
>
> satisfy \[eq:assumptions\] for suitable fixed $`v_0,A_0`$. Run the normalized resampling processes for times $`t_j=\theta_j/k^j`$, where $`\theta_j\ge0`$ are fixed. Put
>
> ```math
> b(\boldsymbol\theta)=
>  \exp\left[-\sum_{j=1}^{r-1}{\theta_j\over j!\binom rj}
>                  -{(1-p)\theta_r\over r!}\right].
> ```
>
> Their normalized covariances converge respectively to
>
> ```math
> {e^{\lambda b}-1\over e^\lambda-1},
>  \qquad
>  {e^{4\lambda b}-1\over e^{4\lambda}-1}.
> ```

<sub>Also in `papers/noise_hierarchy.tex`, not listed: 5 lemmas, 2 remarks.</sub>

### reconstruction_and_bath_research_2026-12-01

**Gamma universality and infinite mean observation cost in disordered tree reconstruction — A weak-disorder theorem for four-state broadcasting** — [`disordered_tree_reconstruction.tex`](packages/probability-and-statistical-mechanics/reconstruction_and_bath_research_2026-12-01/disordered_tree_reconstruction.tex)

**A sharp correlation threshold for communication through thermal qubit baths** — [`companion/correlated_baths.tex`](packages/probability-and-statistical-mechanics/reconstruction_and_bath_research_2026-12-01/companion/correlated_baths.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/reconstruction_and_bath_research_2026-12-01/README.md).

#### `disordered_tree_reconstruction.tex`

**Theorem** (Universal random information law) · `thm:main`

> Accept the repository inputs stated in Section \[sec:inputs\]. For the model \[eq:xi\]–\[eq:information\]:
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

> Under the positive-drift assumptions of Theorem \[thm:main\], let $`Z_1,\ldots,Z_4`$ be independent standard normals, $`\bar Z=\frac14\sum Z_a`$, independent of $`G_\theta`$. Under the joint law of the environment and the limiting observation,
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

#### `companion/correlated_baths.tex`

**Theorem** (Exact correlation-budget dichotomy) · `thm:dichotomy`

> Let $`0\lt \nu\lt 1`$, $`0\le\gamma\le1`$, and $`\Delta_n\ge0`$. The deterministic average-error and maximal-error capacities for \[eq:admissible\] coincide and equal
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

### research_theorems_2026-11-30

**Integer Structure Makes Gaussian Causality Identifiable — Exact polynomial-time discovery, lattice unmixing, and a sharp stability gap** — [`causal_lattice/causal_lattice.tex`](packages/probability-and-statistical-mechanics/research_theorems_2026-11-30/causal_lattice/causal_lattice.tex)

**Computably Enumerable Degrees in Finite-Mode Thermal Equilibrium — A degree-seven polynomial realization with a fixed vacuum, fixed energy levels, and unit spectral gap** — [`thermal_degrees/thermal_degrees.tex`](packages/probability-and-statistical-mechanics/research_theorems_2026-11-30/thermal_degrees/thermal_degrees.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/research_theorems_2026-11-30/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported single-fold representation theorem, SF) `thm:sf`.

#### `causal_lattice/causal_lattice.tex`

**Theorem** (Exact discovery and recognition) · `thm:main`

> For every positive definite real covariance matrix $`\Sigma`$, there is at most one pair $`(B,D)`$ satisfying \[eq:model\]–\[eq:A\]. For rational positive definite $`\Sigma`$, a deterministic classical algorithm recognizes whether such a pair exists and, if it does, returns it exactly. The algorithm uses $`O(n^3)`$ rational arithmetic operations and has polynomial bit complexity in the binary length of $`\Sigma`$.

**Theorem** (Covariance unmixing for unimodular mixtures) · `thm:ica`

> Let $`X=AZ`$, with $`A\in\mathrm{GL}_n(\mathbb Z)`$ and positive diagonal $`\mathop{\mathrm{Cov}}(Z)`$. The covariance of $`X`$ identifies $`A`$ up to signed permutation of its columns. If that covariance is rational, the imported orthogonal decomposition theorem recovers such a matrix $`A`$ within \[eq:quantum\] quantum time, with success probability at least $`1-\eta`$. Gaussian sources are allowed.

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

> Under the assumptions of Theorem \[thm:gap\], suppose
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
> Then the minimizers of $`\prod_i(W\widehat\Sigma W^{\mathsf T})_{ii}`$ over $`W\in\mathrm{GL}_n(\mathbb Z)`$ are exactly $`W=PA^{-1}`$ for signed permutation matrices $`P`$. The sufficient choice $`\alpha\le1/(8n\kappa)`$ satisfies \[eq:condition\].

**Corollary** (Statistical identification without a covariance grid) · `cor:sample-score`

> In the Gaussian mixture model of Theorem \[thm:ica\], the correct source basis is the unique product-variance minimizer up to signed permutation, with probability at least $`1-\delta`$, if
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
> then rounding every entry of $`q\widehat\Sigma`$ to the nearest integer recovers $`q\Sigma`$ with probability at least $`1-\delta`$. The algorithm of Theorem \[thm:main\] then recovers $`(B,D)`$ exactly in polynomial time after the empirical covariance has been computed.

<sub>Also in `causal_lattice/causal_lattice.tex`, not listed: 4 lemmas, 1 remark.</sub>

#### `thermal_degrees/thermal_degrees.tex`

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

> If $`(w_x)`$ is a uniformly computable sequence of nonnegative real weights on a computable countable set and $`\sum_x w_x\lt \infty`$, then the total sum has the Turing degree of a computably enumerable set. Consequently the family in Theorem \[thm:main\] realizes exactly all degrees possible for finite-valued partition functions of this kind.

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

### sharp_reverse_entropy_research_2026-12-01

**Sharp Finite-Sum Reverse Entropy Power — Exact asymptotics and the structure of extremizing arrays** — [`sharp_reverse_entropy.tex`](packages/probability-and-statistical-mechanics/sharp_reverse_entropy_research_2026-12-01/sharp_reverse_entropy.tex)

Package notes: [`README.txt`](packages/probability-and-statistical-mechanics/sharp_reverse_entropy_research_2026-12-01/README.txt).

**Theorem** (Exact finite-sum correction) · `thm:main`

> Under Accepted input \[input:entropy\], for every fixed $`n\ge1`$,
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
> For every finite $`m`$, the supremum in \[eq:constant\] is attained and $`1\le C_{n,m}\lt 2\pi/e`$. Moreover, there exists $`b_n\gt 0`$ such that every admissible family satisfies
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

> There is $`b_n\gt 0`$ for which \[eq:coarse-main\] holds.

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
> Consequently the constant $`nc`$ in \[eq:capacity-chain\] is asymptotically sharp along every fixed positive-definite budget direction $`tK`$.

<sub>Also in `sharp_reverse_entropy.tex`, not listed: 1 accepted input, 1 definition, 7 lemmas.</sub>

### sparse_reconstruction_2026-11-30

**Sparse observations on noisy trees — Sharp budgets, exact capacity selection, and an iterated-logarithm phase boundary** — [`paper.tex`](packages/probability-and-statistical-mechanics/sparse_reconstruction_2026-11-30/paper.tex)

Package notes: [`README.md`](packages/probability-and-statistical-mechanics/sparse_reconstruction_2026-11-30/README.md).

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

> Under Assumption \[ass:repository\], suppose $`R_b=A\in(0,1]`$ for every $`b\in B`$. For each integer $`k\ge1`$,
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

> Under Assumption \[ass:repository\], fix any $`c,b\in\mathbb R`$. For the model \[eq:environment-channel\], reconstruction holds for almost every environment if and only if
>
> ```math
> c\gt \frac32
>  \quad\hbox{or}\quad
>  \left(c=\frac32\ \hbox{and}\ b\gt 1\right).
> ```
>
> For every other pair $`(c,b)`$ it fails for almost every environment. In particular, both equality cases are resolved: $`c=3/2,b=1`$ belongs to the nonreconstruction phase.

**Corollary** (Critical observation cost) · `cor:environment-sensors`

> In the reconstruction region of Theorem \[thm:environment-phase\], the optimal nonadaptive observation count for preserving some fixed positive posterior information is, for almost every fixed environment,
>
> ```math
> \Theta_{\rm env}\!\left(A_n^{-1}\right)
>  =\Theta_{\rm env}\!\left(
>  d^n e^{-h(n)-\sigma S_n}\right).
> ```
>
> More precisely, the finite-budget theorem of this paper gives $`\mathcal I_n^*(k)\asymp\min\lbrace \mathcal I_n^{\rm full},kA_n\rbrace`$, with the universal constants of Theorem \[thm:sensor-law\]. Hence a sequence of budgets has a positive limiting lower bound on achievable information exactly when $`\liminf_n k_nA_n\gt 0`$. Any budget $`o(A_n^{-1})`$ gives information tending to zero.

<sub>Also in `paper.tex`, not listed: 1 assumption.</sub>

### transport_regularity_research

**A sharp temporal regularity threshold** — [`transport_regularity.tex`](packages/probability-and-statistical-mechanics/transport_regularity_research/transport_regularity.tex)

Package notes: [`README.txt`](packages/probability-and-statistical-mechanics/transport_regularity_research/README.txt).

Imported inputs, stated below but not proved in the packet: Theorem (Accepted uniform stability input) `thm:input`.

**Theorem** (Smooth input, cubic roughness, and a sharp accuracy threshold) · `thm:main`

> For every $`d\ge2`$ there are $`X\in C^1([0,1];\mathcal H)`$ and a nonnegative $`\eta\in C^1([0,1])`$ with the following properties. Write $`\mu_t=(X_t)_\#\rho`$ and $`T_t=T_{\mu_t}`$.
>
> **(i)** $`X_0=X_1=0`$, every $`\mu_t`$ has barycenter zero and at most two atoms in $`K`$, and
>
> ```math
> \sup_t\left\lVert \dot X_t\right\rVert_\mathcal H\le\frac34,
>  \qquad
>  \int_0^1\left\lVert \dot X_t\right\rVert_\mathcal H^2\,\mathrm d t\lt \frac16.
> ```
>
> Consequently $`t\mapsto\mu_t`$ is $`3/4`$\-Lipschitz in $`W_2`$ and has finite quadratic metric action.
>
> **(ii)** $`T`$ is $`1/3`$\-Hölder continuous, $`V_3(T)\lt \infty`$, and
>
> ```math
> V_p(T)=\infty\qquad\text{for every }0\lt p\lt 3.
> ```
>
> No increasing homeomorphism of $`[0,1]`$ makes $`T`$ Hölder continuous with exponent greater than $`1/3`$.
>
> **(iii)** For every $`1\le r\lt \infty`$,
>
> ```math
> T\in W^{s,r}([0,1];\mathcal H)\quad(0\lt s\lt 1/3),
>  \qquad
>  T\notin W^{s,r}([0,1];\mathcal H)\quad(1/3\lt s\lt 1).
> ```
>
> No assertion is made here at $`s=1/3`$.
>
> **(iv)** Fix $`0\le\kappa\lt 1/24`$. If $`Z_t\in\mathcal H`$ is any family with
>
> ```math
> (Z_t)_\#\rho=\mu_t,
>  \qquad
>  \mathcal E_{\mu_t}(Z_t)\le\kappa\eta(t)\quad\text{for all }t,
> ```
>
> then $`V_p(Z)=\infty`$ for every $`0\lt p\lt 3`$. If $`Z`$ is strongly measurable, it also lies in none of the spaces $`W^{s,r}`$ with $`1/3\lt s\lt 1`$ and $`1\le r\lt \infty`$. At the critical value $`\kappa=1/24`$, the constructed $`C^1`$ family $`X`$ itself satisfies the accuracy bound for every $`t`$.
>
> The same construction can be started at an arbitrarily late level, making $`\sup_t\eta(t)`$ arbitrarily small while retaining all the roughness conclusions.

*Proof uses an imported input. Holder and Sobolev parts rest on accepted OpenAI 1/3-stability (thm:input); only V\_3 finiteness has a direct check.*

**Proposition** (Exact distances) · `prop:distances`

> For $`0\le b,c\le a`$,
>
> ```math
> \begin{aligned}
> \rho(H_b\mathbin{\triangle} H_c)&=\frac{|b-c|}{4},\\
>  W_2(\mu_a^b,\mu_a^c)^2&=a(1-a)(b-c)^2,\\
>  \left\lVert T_a^b-T_a^c\right\rVert_\mathcal H^2
>  &=(1+bc)\frac{|b-c|}{4}+a(1-a)(b-c)^2.
> \end{aligned}
> ```
>
> In particular,
>
> ```math
> D_a^2:=\left\lVert T_a^a-T_a^0\right\rVert_\mathcal H^2
>  =\frac a4+a^3(1-a),\qquad
>  W_2(\mu_a^a,\mu_a^0)=a^{3/2}\sqrt{1-a}.
> ```

**Theorem** (Exact frontier) · `thm:frontier`

> For $`0\le m\le a/4`$, define
>
> ```math
> F_a(m)=\frac{a^2}{24}-\frac{am}{2}
>                 +\frac23\sqrt a\,m^{3/2}.
> ```
>
> Then
>
> ```math
> \min_{\substack{\rho(A)=\rho(B)=a\\\rho(A\mathbin{\triangle} B)\le m}}
>        \max\lbrace E_0(A),E_a(B)\rbrace =F_a(m).
> ```
>
> The minimum is attained. For $`m\ge a/4`$, the corresponding minimum is zero.

**Corollary** (Exact budget and distance) · `cor:budget`

> For $`0\le\kappa\le1/24`$, let $`\tau_\kappa\in[0,1]`$ be the unique solution of
>
> ```math
> \tau_\kappa^2(3-2\tau_\kappa)=24\kappa.
> ```
>
> If $`E_0(A),E_a(B)\le\kappa a^2`$, then
>
> ```math
> \begin{aligned}
> \rho(A\mathbin{\triangle} B)&\ge\frac a4(1-\tau_\kappa)^2,\\
>  \left\lVert S_A^0-S_B^a\right\rVert_\mathcal H^2
>  &\ge\frac a4(1-\tau_\kappa)^2+a^3(1-a).
> \end{aligned}
> ```
>
> Both bounds are sharp. In particular, the budget $`a^2/48`$ forces disagreement at least $`a/16`$ and map distance at least $`\sqrt a/4`$.

**Theorem** (Exact factor three) · `thm:allq`

> Fix $`q\ge1`$ and $`d\ge2`$. There is a continuous path of centered probability measures with at most two atoms in $`[-1,1]^d`$ such that
>
> ```math
> V_q(\mu)\lt \infty,\qquad V_r(\mu)=\infty\quad(0\lt r\lt q),
> ```
>
> and
>
> ```math
> V_{3q}(T_{\mu_\bullet})\lt \infty,\qquad
>  V_p(T_{\mu_\bullet})=\infty\quad(0\lt p\lt 3q).
> ```
>
> For $`q=1`$ the stronger $`C^1`$\-realization theorem above applies.

Stated in the paper but not proved there:

**Theorem** (Accepted uniform stability input) · `thm:input`

> If $`\rho`$ is uniform on a compact convex body with nonempty interior in $`\mathbb R^d`$, $`d\ge2`$, and all targets are supported in a fixed compact set $`Y`$, then there is a constant $`C=C(\rho,Y)\lt \infty`$ such that
>
> ```math
> \left\lVert T_\mu-T_\nu\right\rVert_{L^2(\rho)}\le C W_2(\mu,\nu)^{1/3}
>  \qquad(\mu,\nu\in\mathcal P(Y)).
> ```
>
> The estimate includes atomic targets and has a constant independent of their masses.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `transport_regularity.tex`, not listed: 1 lemma, 1 remark.</sub>

## Group theory

### nilpotent_representation_gap

**The undecidable three–four gap in nilpotent representation theory — Integral Heisenberg retracts, profinite local–global failure, and rank-one matrix spaces** — [`paper.tex`](packages/group-theory/nilpotent_representation_gap/paper.tex)

Package notes: [`README.md`](packages/group-theory/nilpotent_representation_gap/README.md).

**Theorem** (Exact rational representation gap) · `main`

> There is an effective construction from each polynomial $`f\in\mathbb Z[X_1,\ldots,X_n]`$ of a finite presentation of a torsion-free group $`G_f`$ of class exactly two, and two distinguished generators $`U_0,V_0`$. It has the following properties.
>
> **1\.** $`G_f/[G_f,G_f]`$ is free abelian and the commutator subgroup is free abelian. The word problem is uniformly decidable from the supplied integral structure constants. The element $`[U_0,V_0]`$ is primitive in the commutator subgroup.
>
> **2\.** There is an explicit homomorphism $`G_f\to\mathcal H_2(\mathbb Z)`$ with $`[U_0,V_0]\mapsto I+E_{14}`$. In particular $`d_\mathbb Q(G_f)\le4`$.
>
> **3\.** Over $`\mathbb Q`$ the following are equivalent: $`f`$ has a rational zero; $`d_\mathbb Q(G_f)=3`$; there is a nonabelian homomorphism $`G_f\to\mathcal H_1(\mathbb Q)`$; $`G_f`$ surjects onto $`\mathcal H_1(\mathbb Z)`$; $`G_f`$ contains a retract isomorphic to $`\mathcal H_1(\mathbb Z)`$. If these conditions fail, $`d_\mathbb Q(G_f)=4`$.
>
> **4\.** $`d_\mathbb R(G_f)=d_{\mathbb Q_p}(G_f)=3`$ for every prime $`p`$. Moreover $`G_f`$ maps to $`\mathcal H_1(\mathbb Z_p)`$, with $`U_0,V_0`$ sent to the two standard elementary generators; hence it surjects onto $`\mathcal H_1(\mathbb Z/m\mathbb Z)`$ for every $`m\ge1`$.
>
> **5\.** The marked subgroup $`B_f=\langle U_0,V_0\rangle`$ is isomorphic to $`\mathcal H_1(\mathbb Z)`$, and the induced map $`\widehat B_f\to\widehat G_f`$ of profinite completions is a split injection. The same holds for every pro-$`p`$ completion.

**Corollary** (Uniform undecidability) · `und`

> Assume the claimed theorem and Turing-degree corollary of OpenAI family 004 \[h10\]. On the family of presentations in Theorem \[main\], distinguishing $`d_\mathbb Q=3`$ from $`d_\mathbb Q=4`$ has Turing degree $`0'`$. So do the unmarked Heisenberg quotient and retract existence problems, even with the uniform promises in parts 1, 2, 4 and 5. The claims are in the effective indexed-family or oracle-promise sense; no recognition algorithm for the promise class is required.

*Proof uses an imported input. Proof section "Decision-theoretic consequences" derives it from the assumed rational Hilbert tenth theorem Turing-degree result (OpenAI family 004).*

**Theorem** (An unconditional marked local–global obstruction) · `marked`

> There is a second effective family of finitely presented torsion-free class-two groups $`J_f`$ with free abelian abelianization and marked subgroups $`B_f\cong\mathcal H_1(\mathbb Z)`$, such that
>
> ```math
> B_f\text{ is a retract of }J_f\quad\Longleftrightarrow\quad f\text{ has an integral zero}.
> ```
>
> For every input, the inclusion splits after passage to rational Malcev completions, after passage to profinite completions, and after passage to every pro-$`p`$ completion. The marked commutator is primitive. Consequently the discrete marked retract problem under these simultaneous promises is many-one complete for the halting set, using only the classical Davis–Putnam–Robinson–Matiyasevich theorem (DPRM).

**Proposition** (A one–two rank gap) · `rankgap`

> The smallest rank of a nonzero member of $`\mathcal L_f(\mathbb Q)`$ is one if $`f`$ has a rational zero, and two otherwise. There is an explicit integral rank-two member $`M_*`$ with $`M_{*,00}=1`$, and a rank-one member with pivot $`1`$ over every $`\mathbb Z_p`$ and $`\mathbb R`$.

**Corollary** (No computable witness height bound) · `height`

> Under the same arithmetic premise there is no total computable bound in the binary presentation length for the least maximum numerator/denominator height of generator matrices in a non-virtually-abelian rational three-dimensional representation of positive instances. There is also no total computable bound for the least maximum absolute entry of a surjection to $`\mathcal H_1(\mathbb Z)`$.

<sub>Also in `paper.tex`, not listed: 6 lemmas, 1 remark.</sub>

### simple_group_dichotomy_research

**A single simple group with a sharp characteristic dichotomy — Universal embeddings, local shift absorption, and a quantitative support bound** — [`paper.tex`](packages/group-theory/simple_group_dichotomy_research/paper.tex)

Package notes: [`README.md`](packages/group-theory/simple_group_dichotomy_research/README.md).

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

> Assume the source theorem that every finitely generated group with decidable word problem embeds in a nontrivial simple group of type $`F_\infty`$ \[OpenAISimpleFInfinity, Theorem 1.1\]. Every uniformly computable family as in Lemma \[lem:computable-free-product\] embeds in one simple group $`S`$ of type $`F_\infty`$.

**Corollary** (A simple group containing every hyperbolic group) · `cor:universal-hyperbolic-simple`

> Under the same source theorem, there is one infinite simple group $`S`$ of type $`F_\infty`$ containing an isomorphic copy of every finitely generated word-hyperbolic group.

**Proposition** (All positive characteristics on one group) · `prop:positive`

> Let $`S`$ be the simple $`F_{\!\infty}`$ group of Corollary \[cor:universal-hyperbolic-simple\]. For every prime $`p`$ choose an embedding $`G_p\hookrightarrow S`$ using part (i). Then there are $`\alpha_p,\beta_p\in\mathbb F_p[S]`$ with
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

> Under the hypotheses of Theorem \[thm:full-shift-absorption\], put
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

## Mathematical physics

### arithmetically_universal_relaxation_spectra

**Arithmetically universal relaxation spectra — Exact low-energy multiplicities, second-level gap undecidability, and computable equilibrium on a fixed decorated lattice** — [`paper.tex`](packages/mathematical-physics/arithmetically_universal_relaxation_spectra/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/arithmetically_universal_relaxation_spectra/README.md).

**Theorem** (Local spectral universality) · `thm:main`

> Assume the single-fold theorem. There exist a fixed integer $`d\ge 2`$, a fixed integer polynomial $`Q(e,a,w)`$ of degree at most four, with $`w\in\mathbb N^{d-1}`$ and $`Q`$ a sum of squares of quadratic polynomials, and a family of reversible generators $`-L_e`$ on
>
> ```math
> \Omega=\mathbb N^d\times\lbrace 0,1,2\rbrace ,\qquad
>  \pi(x,b)=\frac{1}{3}\left(\frac34\right)^d4^{-|x|_1},
>  \quad x=(a,w),
> ```
>
> with the following properties.
>
> **1\.** The graph is independent of $`e`$, connected, and of maximum degree $`2d+2`$. Rates on its edges are strictly positive and at most one, with fixed degree-five rational formulas. The generator is bounded and self-adjoint on $`L^2(\pi)`$ and its negative generates a conservative Markov semigroup. Its unitarily conjugate Hamiltonian $`H_e`$ on $`\ell^2(\Omega)`$ has rational entries, nonpositive off-diagonal entries, and the common normalized simple ground state $`\psi=\sqrt\pi`$ of energy zero.
>
> **2\.** $`\mathop{\mathrm{spec}}(H_e)\cap(3/100,1/20)=\varnothing`$, and the exact census is
>
> ```math
> \mathop{\mathrm{rank}}\mathbf 1_{(0,1/25)}(H_e)=2|W_e|.
> ```
>
> For every $`a\in W_e`$ there is an explicit eigenvector supported on two leaves, with eigenvalue $`1/(100(a+1))`$.
>
> **3\.** Every positive spectral value below $`1/20`$ is an isolated eigenvalue of finite multiplicity. If $`W_e`$ is infinite, zero is an essential spectral point and an accumulation point of positive eigenvalues. If $`W_e`$ is finite, the spectrum has a positive gap above zero. More precisely, with
>
> ```math
> M_e=\max(\lbrace 1\rbrace \cup\lbrace a+1:a\in W_e\rbrace )\quad(\max=\infty\text{ if unbounded}),
> ```
>
> we have $`\mathop{\mathrm{gap}}(H_e)\ge \min\lbrace 1/20,1/(200M_e)\rbrace`$, and if $`W_e\ne\varnothing`$ then $`\mathop{\mathrm{gap}}(H_e)\le 1/(100M_e)`$ (with $`1/\infty=0`$). For the empty set the gap is at least $`1/20`$.
>
> **4\.** The same band exclusion and exact census hold on every reflecting box $`\lbrace 0,\ldots,R\rbrace ^d\times\lbrace 0,1,2\rbrace`$, replacing $`|W_e|`$ by the number of complete representing tuples inside that box and normalizing the restricted stationary law.

*Proof uses an imported input. Proved in sections on band separation and exact count; depends on assumed single-fold Diophantine representation theorem (OpenAI family 242).*

**Theorem** (Effective and statistical consequences) · `thm:effective`

> For this one family the index sets for positive gap and for infinite low-energy rank are respectively $`\Sigma^0_2`$\-complete and $`\Pi^0_2`$\-complete. For every fixed integer $`k\ge1`$, low-energy rank at least $`2k`$ is $`\Sigma^0_1`$\-complete, rank at most $`2k`$ is $`\Pi^0_1`$\-complete, and rank exactly $`2k`$ is complete for differences of two c.e. sets. Rank zero is $`\Pi^0_1`$\-complete.
>
> There is no uniform algorithm approximating the gap to absolute error $`1/100`$ even on a computably parametrized subfamily with a known gap lower bound $`1/200`$ and low-energy rank either zero or two. Nor is there a uniform computable box size at which the exact low-energy count stabilizes on that subfamily. Nevertheless, the low-energy projection, the ground-state projection, and the bounded-time evolution act uniformly computably on computable Hilbert-space vectors. The low-energy projection is computable in the strong-action sense, not necessarily in a computable finite-rank or trace-norm representation.

*Proof uses an imported input. Proved in computability classifications section from the main theorem; rests on the assumed single-fold Diophantine representation theorem.*

**Proposition** (Robustness of the band count) · `prop:robust`

> If $`T`$ is any bounded self-adjoint perturbation with $`\|T\|\lt 1/100`$, then
>
> ```math
> \mathop{\mathrm{rank}}\mathbf 1_{(-\infty,1/25)}(H_e+T)=1+2|W_e|.
> ```
>
> If additionally $`T\ge0`$ and $`T\psi=0`$, the ground state is still simple at zero and the count on $`(0,1/25)`$ is unchanged.

**Theorem** (Uniform stationary covariance bound) · `thm:mix`

> For every member of the local family, every bounded centered $`f`$, and $`t\ge1`$,
>
> ```math
> \|e^{-tL_e}f\|_\pi^2\le \frac{19}{3}\|f\|_\infty^2e^{-\sqrt t/200}.
> ```
>
> In particular for bounded centered $`f,g`$ and $`t\ge2`$,
>
> ```math
> |\langle f,e^{-tL_e}g\rangle_\pi|
>  \le \frac{19}{3}\|f\|_\infty\|g\|_\infty e^{-\sqrt{t/2}/200}.
> ```
>
> Among chains of the same residual construction (even explicit decidable residuals of degree two), the exponent $`1/2`$ cannot be replaced uniformly by any larger power of $`t`$ in an estimate with positive exponential rate. This sharpness claim is about the construction class, not about a specified numerical universal polynomial.

**Theorem** (Exact right-c.e. gap realization) · `thm:dense`

> Assume the single-fold theorem. There is a fixed polynomial-template family of bounded irreducible reversible continuous-time Markov generators on $`\mathbb N^D\times\lbrace 1,2,3,4\rbrace`$, with the common explicitly known probability law
>
> ```math
> \pi'(y,j)=\frac14(3/4)^D4^{-|y|_1},
> ```
>
> whose entries are rational and uniformly computable. Every right-c.e. real $`\alpha\in[0,1]`$ is the exact spectral gap of a member. Conversely, every member's spectral gap is right-c.e. The indices realizing the prescribed value can be chosen from indices enumerating the strict upper rational cut of $`\alpha`$.

<sub>Also in `paper.tex`, not listed: 4 lemmas.</sub>

### chern_computability

**The computability hierarchy of gapped ground-state topology — A universal degree-five bosonic realization of limit-computable Chern numbers** — [`chern_computability.tex`](packages/mathematical-physics/chern_computability/chern_computability.tex)

Package notes: [`README.md`](packages/mathematical-physics/chern_computability/README.md).

**Theorem** (Universal exact-gap realization) · `thm:main`

> Assume the single-fold representation theorem stated in Section \[sec:arithmetic\]. There exists an integer $`m`$ and a single Hermitian matrix-valued polynomial template
>
> ```math
> H_{e,a}(k)=H(e,a,N_1,\ldots,N_m;k)
> ```
>
> on $`\ell^2(\mathbb N^m)\otimes\mathbb C^5`$. Its occupation degree is at most five, its dependence on $`k`$ is a matrix trigonometric polynomial with only constant and first-coordinate harmonics, and its coefficients are computable integers (or Gaussian integers in the Hermitian off-diagonal entries) in the algebra generated by $`\sin k_i,\cos k_i`$. Here $`e`$ is an index of a binary approximation program and $`a`$ is its input. For every $`e`$ computing a total stabilizing approximation, and every $`a`$, the following hold.
>
> **(i)** $`H_{e,a}(k)`$ is self-adjoint, bounded below, and has compact resolvent. Its Gibbs trace is finite for every $`\beta\gt 0`$.
>
> **(ii)** The ground state is unique for all $`k`$, and $`\mathop{\mathrm{gap}} H_{e,a}(k)=1`$ exactly.
>
> **(iii)** The $`k`$\-dependent part is bounded, with $`\lVert \partial_i H_{e,a}\rVert\le1`$ for $`i=1,2`$. The family is analytic in $`k`$ in the sense of bounded perturbations on a common domain for each input.
>
> **(iv)** Writing $`M_e(a)`$ for the number of changes, the ground energy at $`k_*= (0,0)`$ is
>
> ```math
> E_{e,a}(k_*)=\begin{cases}0,&M_e(a)=0,\\-4M_e(a)-1,&M_e(a)\gt 0.\end{cases}
> ```
>
> The first Chern number of the ground-state line is $`M_e(a)\bmod 2=f_e(a)`$.
>
> **(v)** The dynamics $`\exp(-itH_{e,a}(k))`$ and the resolvent $`(H_{e,a}(k)-i)^{-1}`$ are uniformly strongly computable for computable $`t,k`$ and input $`e,a`$.
>
> The template is independent of the approximation program, except for the integer parameter $`e`$. In particular every limit-computable set is realized by a section of this one template.

**Corollary** (A known exact gap does not decide topology) · `cor:halting`

> There exists a single polynomial family indexed by $`a\in\mathbb N`$, satisfying all conclusions above, such that $`E_a(k)\in[-7,0]`$ for all $`a,k`$, and deciding whether its ground Chern number is $`1`$ is many-one equivalent to the halting problem. The dimension of the internal space and the number of oscillator modes do not grow with $`a`$.

**Theorem** (Converse and bounded-change classification) · `thm:converse`

> For every family in Definition \[def:block\], the ground Chern bit is limit-computable. If a total computable lower bound $`L(a)\le E_a(k_*)`$ is supplied, the bit is $`\omega`$\-c.e. If in addition a common constant upper and lower bound for $`E_a(k_*)`$ is supplied, it is $`n`$\-c.e. for some finite $`n`$ depending only on these bounds and $`\delta`$.

**Corollary** (Exact realizable classes) · `cor:classes`

> Within the class of effective block families with a supplied positive gap and binary Chern labels, the realizable label sets are precisely the limit-computable sets. If a computable lower ground-energy bound at $`k_*`$ is required, the realizable sets are exactly the $`\omega`$\-c.e. sets. If constant upper and lower ground-energy bounds are required, the realizable sets are exactly the union of the finite $`n`$\-c.e. levels. The realizing examples may always be taken from Theorem \[thm:main\], with exact gap one and degree five.

**Theorem** (A single coarse energy certificate restores decidability) · `thm:certificate`

> For the class in Definition \[def:block\], suppose a rational interval $`[l,u]`$ of width less than $`\delta`$ is supplied containing $`E_a(k_*)`$. The winning block and its Chern number are uniformly computable from this interval and the presentation. In particular the conclusion holds with a known numerical ground energy, or a computable ground-energy function at $`k_*`$.

**Corollary** (Guiding state and projection certificates) · `cor:guiding`

> For the effective block class, a computable state at $`k_*`$ with a supplied positive lower bound on its absolute overlap with the ground line suffices to compute the Chern number. A uniformly computable ground projection at $`k_*`$, even just in the strong sense on computable vectors, also suffices. Conversely, a computable ground-energy function at $`k_*`$ permits computation of the projection uniformly on the torus.

**Proposition** (Exact but ineffectively convergent finite truncations) · `prop:truncation`

> For a promised instance of \[eq:H\], truncate to occupations $`|z|_1\le L`$ and $`0\le r\le L`$ for a natural integer $`L\ge1`$. Every such finite compression has a unique ground line, exact gap one, and a computable Chern number. Its Chern label eventually equals the full label, and its ground projection equals the full one identically on the torus for all sufficiently large $`L`$ (after embedding the finite space in the full one). For the halting family in Corollary \[cor:halting\], no total computable function of $`a`$ bounds a cutoff with correct Chern label for all $`a`$; in particular no computable modulus of eventual convergence exists.

**Proposition** (Stability under noncommuting perturbations) · `prop:robust`

> Let $`V_a(k)`$ be a norm-continuous bounded self-adjoint perturbation with $`\sup_k\lVert V_a(k)\rVert\le\varepsilon\lt 1/2`$. For every promised instance the perturbed Hamiltonian has a unique ground line with Chern number unchanged, compact resolvent, finite Gibbs trace at every positive temperature, and gap at least $`1-2\varepsilon`$. The gap need not remain exactly one. If the perturbation is smooth, the ground projection is smooth; continuity suffices for its topological Chern class.

<sub>Also in `chern_computability.tex`, not listed: 1 definition, 5 lemmas, 1 remark.</sub>

### complex_temperature_singularities

**Programmable complex-temperature singularities in computable polynomial oscillator systems — Exact effective classification, smooth Hagedorn boundaries, and second-jump analytic continuation** — [`paper.tex`](packages/mathematical-physics/complex_temperature_singularities/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/complex_temperature_singularities/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Accepted input $`\mathsf{SF}`$; OpenAI family 242) `thm:sf`.

**Theorem** (Exact singularity-set realization) · `thm:main`

> Assume $`\mathsf{SF}`$ (Theorem \[thm:sf\]). There exist a fixed integer $`D`$ and $`h\in\mathbb Z[E,X_1,\ldots,X_D]`$, of joint total degree at most five, with the following properties. For each $`e\in\mathbb N_0`$, let $`H_e=h(e,\widehat N_1,\ldots,\widehat N_D)`$ be the diagonal operator in the number basis of $`D`$ bosonic modes.
>
> **(i)** Each $`H_e`$ has nonnegative integer energies, distinct spectrum $`\mathbb N_0`$, unique known vacuum and energy-one state, exact unit gap and compact resolvent. Each is a sum of nonnegative commuting polynomial terms supported on at most four modes. Multiplicities and complete finite-energy eigenbases are uniformly computable.
>
> **(ii)** $`Z_{H_e}(\beta)`$ converges absolutely on $`\Re\beta\ge\log2`$, and the real trace diverges for $`\beta\lt \log2`$. On the closed half-plane the trace and all its derivatives from the interior extend continuously and are uniformly computable at computable points. The heat operator and all its energy-weighted versions are uniformly computable in trace norm there. In particular the boundary Gibbs state, all energy moments, entropy, and all one-sided derivatives of the real partition function and free energy are finite and computable.
>
> **(iii)** The sets $`\mathop{\mathrm{Sing}}(G_{H_e})`$, as $`e`$ varies, are exactly the closed $`K\subseteq\mathbb T`$ satisfying
>
> ```math
> 1\in K,\qquad \lbrace \bar z:z\in K\rbrace =K,\qquad
>  K\text{ effectively closed relative to }0'.
> ```
>
> The same sets describe failure of local meromorphic continuation. At critical complex temperatures the singular set is the full periodic inverse image of $`K`$ under $`z=2e^{-\beta}`$.
>
> Conversely, for any radius-one power series with nonnegative real coefficients and computable holomorphic function on the disk (uniformly on compact subsets), its boundary singularity set satisfies \[eq:K\]. Thus the characterization is exact in a substantially broader analytic class.

*Proof uses an imported input. Proved in the paper's construction, converse and fixed-system sections; the fixed Hamiltonian uses the assumed single-fold Diophantine representation theorem (OpenAI family 242).*

**Theorem** (Sharp computational complexity) · `thm:hard`

> The same template has the following properties.
>
> **(i)** The set of $`e`$ such that $`Z_{H_e}`$ has a natural boundary on $`\Re\beta=\log2`$ is $`\Pi^0_2`$\-complete under computable many-one reductions. In the hardness reduction the only two possible singular sets are $`\lbrace 1\rbrace`$ and $`\mathbb T`$.
>
> **(ii)** For a fixed rational unit point $`\xi=-1`$, the set of $`e`$ such that $`\xi\in\mathop{\mathrm{Sing}}(G_{H_e})`$ is $`\Pi^0_2`$\-complete, already for singular sets $`\lbrace 1\rbrace`$ or $`\lbrace 1,-1\rbrace`$.
>
> **(iii)** There is one fixed $`H_*`$ and an explicitly specified computable sequence of rational unit points $`\xi_n\ne1`$ such that
>
> ```math
> \lbrace n:\xi_n\in\mathop{\mathrm{Sing}}(G_{H_*})\rbrace \equiv_T 0'',
> ```
>
> and this set is $`\Pi^0_2`$\-complete. Indeed every $`\Pi^0_2`$ set can be encoded on the same sequence by a suitable member of the template.

*Proof uses an imported input. Hardness and upper bounds proved in the paper; fixed template relies on the assumed single-fold Diophantine representation theorem (OpenAI family 242).*

Stated in the paper but not proved there:

**Theorem** (Accepted input $`\mathsf{SF}`$; OpenAI family 242) · `thm:sf`

> For every c.e. relation $`S\subseteq\mathbb N_0^r`$ there are $`m\ge1`$ and $`P\in\mathbb Z[A_1,\ldots,A_r,W_1,\ldots,W_m]`$ with exactly one complete nonnegative-integer auxiliary tuple solving $`P(a,w)=0`$ if $`a\in S`$, and no such tuple otherwise.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 5 lemmas, 1 remark.</sub>

### gapped_polynomial_thermodynamics_2026-11-30

**A gapped polynomial Hamiltonian with noncomputable thermal equilibrium — A degree-six sum-of-squares consequence of single-fold Diophantine representations** — [`paper/noncomputable_equilibrium.tex`](packages/mathematical-physics/gapped_polynomial_thermodynamics_2026-11-30/paper/noncomputable_equilibrium.tex)

Package notes: [`README.md`](packages/mathematical-physics/gapped_polynomial_thermodynamics_2026-11-30/README.md).

**Theorem** (Fixed polynomial Hamiltonian) · `thm:main`

> Assume the single-fold representation theorem stated in Section \[sec:source\]. There exist a fixed integer $`D`$ and a fixed polynomial $`h\in\mathbb Z[X_1,\ldots,X_D]`$ with the following properties.
>
> **(i)** $`h`$ has total degree at most six and is a sum of squares of integer-coefficient polynomials.
>
> **(ii)** The diagonal Hamiltonian $`H=h(N_1,\ldots,N_D)`$ is nonnegative and self-adjoint on its maximal multiplication domain. It has compact resolvent.
>
> **(iii)** Its unique ground state is the known vacuum $`\lvert 0\rangle`$, with energy $`0`$. Its unique first excited state is a known occupation basis vector, with energy $`1`$. Every other state has energy at least $`4`$, and $`4`$ is an eigenvalue. In particular, its spectral gap is exactly $`1`$.
>
> **(iv)** For every real $`\beta\gt 0`$,
>
> ```math
> 1\lt Z_H(\beta):=\mathop{\mathrm{Tr}}(e^{-\beta H})\lt \infty.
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

> There exist a fixed mode count $`D`$ and a polynomial $`f\in\mathbb Z[E,X_1,\ldots,X_D]`$ of total degree at most six such that: for every index $`e`$ in a fixed effective enumeration $`(W_e)`$ of the computably enumerable subsets of $`\mathbb N`$, the specialization $`H_e=f(e,N_1,\ldots,N_D)`$ has the positivity, known vacuum, exact gap, compactness, and trace-finiteness properties of Theorem \[thm:main\]; and, for every positive computable $`\beta`$,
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

> Let $`V`$ be bounded, self-adjoint, and strongly computable, with $`\lVert V\rVert\le B`$ for a known computable $`B`$. Then $`A=H+V`$, on $`\mathop{\mathrm{Dom}}(H)`$, is self-adjoint with compact resolvent, has finite heat trace at every $`\beta\gt 0`$, and satisfies
>
> ```math
> \mathop{\mathrm{Tr}}(e^{-\beta A})\equiv_T\mathbf 0'
> ```
>
> at every positive computable $`\beta`$. If $`\lVert V\rVert\lt 1/2`$, the ground state remains simple and its gap is at least $`1-2\lVert V\rVert`$.

**Corollary** (A noncommuting perturbation with the same known gap) · `cor:noncommuting`

> There is a bounded computable positive perturbation that does not commute with $`H`$, preserves its known simple energies $`0`$ and $`1`$, and still has halting-complete heat trace at every positive computable temperature.

<sub>Also in `paper/noncomputable_equilibrium.tex`, not listed: 6 lemmas, 1 remark.</sub>

### hagedorn_threshold_research

**A second-jump Hagedorn temperature in a fixed polynomial oscillator system — Exact realization, effective compactness, and the arithmetical hierarchy of thermal convergence** — [`paper.tex`](packages/mathematical-physics/hagedorn_threshold_research/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/hagedorn_threshold_research/README.md).

Imported inputs, stated below but not proved in the packet: Theorem (Imported single-fold theorem $`\mathsf{SF}`$) `thm:sf`.

**Theorem** (Complete realization and classification) · `thm:main`

> Assume $`\mathsf{SF}`$ (Theorem \[thm:sf\]). There exist an integer $`D`$ and one polynomial $`h\in\mathbb Z[E,X_1,\ldots,X_D]`$ of total degree at most five with the following properties. For every $`e\in\mathbb N_0`$, the diagonal oscillator Hamiltonian $`H_e=h(e,\widehat N_1,\ldots,\widehat N_D)`$ has:
>
> **(i)** a known unique ground state $`|0,\ldots,0\rangle`$ with energy $`0`$, a known unique energy-one state, and distinct spectrum exactly $`\mathbb N_0`$;
>
> **(ii)** compact resolvent; a uniform algorithm for listing all occupation states of energy at most any given integer, including their exact energies; in particular uniformly computable finite multiplicities;
>
> **(iii)** a decomposition into nonnegative commuting polynomial terms, each supported on at most four modes.
>
> The possible thermal convergence domains of this *single* family are exactly:
>
> | Critical value $`a`$ | Possible sets of positive $`t`$ for which $`Z_{H_e}(t)\lt \infty`$ |
> | --- | --- |
> | $`a=0`$ | $`(0,\infty)`$ |
> | $`0\lt a\lt \infty`$, $`a`$ left-c.e. | $`(a,\infty)`$ or $`[a,\infty)`$ |
> | $`0\lt a\lt \infty`$, $`a`$ has $`\Sigma^0_2`$ upper cut but is not left-c.e. | $`(a,\infty)`$ only |
> | $`a=+\infty`$ | $`\varnothing`$ |
>
> No other critical value is possible even for an arbitrary computable nonnegative integer-valued lattice energy with compact resolvent and distinct spectrum $`\mathbb N_0`$ (without a degree, locality, or effective compactness restriction).

*Proof uses an imported input. Proved via critical value and endpoint synthesis sections; assumes imported single-fold Diophantine theorem (family 242.1), accepted without proof.*

**Theorem** (Second jump and decision complexity) · `thm:summary-complexity`

> The family in Theorem \[thm:main\] contains a fixed instance with finite $`a\gt 0`$ of exact Turing degree $`\mathbf 0''`$. For that one instance, the set of positive rational $`t`$ at which the Gibbs trace is finite has degree $`\mathbf 0''`$. Moreover, with $`e`$ as input,
>
> **(i)** for each fixed positive rational $`t`$, finiteness of $`Z_{H_e}(t)`$ is $`\Sigma^0_2`$\-complete, even under the promise $`\mathop{\mathrm{Crit}}(H_e)\in\lbrace 0,t\rbrace`$;
>
> **(ii)** existence of a positive $`t`$ with finite $`Z_{H_e}(t)`$ is $`\Sigma^0_2`$\-complete;
>
> **(iii)** finiteness at every positive $`t`$ is $`\Pi^0_3`$\-complete.
>
> The completeness notions are computable many-one completeness, and the reductions use only the integer parameter of the common template.

*Proof uses an imported input. Corollary on degree 0'' and section "Sharp decision complexity" prove it; rests on the same assumed single-fold theorem through the main family.*

**Corollary** (Trace reduction) · `cor:trace`

> For each $`t\gt 0`$, $`Z_{H_e}(t)\lt \infty`$ if and only if
>
> ```math
> \sum_{n\ge2}d(e,n)2^{-tn}\lt \infty.
> ```
>
> Moreover, $`\mathop{\mathrm{Crit}}(H_e)=\max\lbrace 0,\limsup_{n\to\infty}n^{-1}\log_2(1+d(e,n))\rbrace`$.

**Theorem** (Realizing the critical value) · `thm:critical`

> For every $`a\in[0,\infty]`$ with $`\Sigma^0_2`$ upper cut, some sparse-mode parameter has $`\mathop{\mathrm{Crit}}(H_e)=a`$.

**Theorem** (Endpoint synthesis) · `thm:endpoint`

> For every positive finite left-c.e. real $`a`$, two parameters in the common family have critical value $`a`$, one with a finite Gibbs trace at $`t=a`$ and one with infinite trace there.

**Corollary** (A single doubly uncomputable threshold) · `cor:jump`

> There is an instance of the common family with critical value
>
> ```math
> a_* = 1+\sum_{k\notin K^{\mathbf0'}}2\,4^{-(k+1)},
> ```
>
> where $`K^{\mathbf0'}`$ is the halting set for machines with a halting oracle. The real $`a_*\in[1,5/3]`$ has Turing degree $`\mathbf 0''`$, and $`Z_{H_e}(a_*)=\infty`$. For this instance the oracle problem $`t\in\mathbb Q_{\gt 0}\mapsto\mathbf1\lbrace Z_{H_e}(t)\lt \infty\rbrace`$ has exact degree $`\mathbf0''`$.

**Theorem** (Fixed-temperature finiteness) · `thm:fixed`

> For each fixed rational $`t\gt 0`$, $`\lbrace e: Z_{H_e}(t)\lt \infty\rbrace`$ is $`\Sigma^0_2`$\-complete; so is $`\lbrace e:\mathop{\mathrm{Crit}}(H_e)\lt t\rbrace`$. The lower bounds hold on instances promised to have critical value either zero or $`t`$.

**Theorem** (Some temperature and every temperature) · `thm:someevery`

> The set $`\lbrace e:\exists t\gt 0,\ Z_{H_e}(t)\lt \infty\rbrace`$ is $`\Sigma^0_2`$\-complete, and the set $`\lbrace e:\forall t\gt 0,\ Z_{H_e}(t)\lt \infty\rbrace`$ is $`\Pi^0_3`$\-complete.

**Theorem** (Bounded perturbation invariance) · `thm:perturb`

> If $`B`$ is any bounded self-adjoint operator on $`\ell^2(\mathbb N_0^D)`$, then $`H_e+B`$ has compact resolvent and exactly the same positive-temperature convergence domain as $`H_e`$. In particular both the critical value and convergence or divergence at the critical value are invariant, without requiring $`B`$ to be diagonal or computable.

**Proposition** (Computability strictly above the threshold) · `prop:cold`

> Fix an instance with finite critical value $`a`$. For every fixed computable $`t\gt a`$, the Gibbs trace, the heat operator in trace norm, and the normalized Gibbs state in trace norm are computable. More precisely, on any specified rational half-line $`t\ge t_0\gt a`$, these computations admit a single algorithm with finite constants depending on the instance and $`t_0`$. No such constants or cold-side certificates are asserted to be computable uniformly from arbitrary instance parameters.

**Proposition** (Positive occupation confinement) · `prop:confine`

> Let $`\widehat N_{\mathrm{tot}}=\sum_{i=1}^D\widehat N_i`$. For every $`\eta\gt 0`$ the Hamiltonian $`H_{e,\eta}=H_e+\eta\widehat N_{\mathrm{tot}}`$ has finite Gibbs trace at every positive $`t`$. If $`t,\eta`$ are positive computable reals, the trace and Gibbs state are computable uniformly from their approximation oracles and $`e`$. At a temperature where $`Z_{H_e}(t)=\infty`$, the normalized Gibbs operators for $`H_{e,\eta}`$ tend to zero in operator norm as $`\eta\downarrow0`$, and have no trace-norm limit.

Stated in the paper but not proved there:

**Theorem** (Imported single-fold theorem $`\mathsf{SF}`$) · `thm:sf`

> For every c.e. relation $`S\subseteq\mathbb N_0^r`$, $`r\ge1`$, there are $`m\ge1`$ and an integer polynomial $`P`$ in $`r+m`$ variables such that, for every $`u\in\mathbb N_0^r`$,
>
> ```math
> \#\lbrace w\in\mathbb N_0^m:P(u,w)=0\rbrace =\begin{cases}1,&u\in S,\\0,&u\notin S.\end{cases}
> ```
>
> The count concerns the *complete* witness tuple.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 1 definition, 3 lemmas.</sub>

### matching_channel_research

**Vanishing-information channels with exponentially large exact quantum message dimension — A matching-cut construction, a fractional-matching capacity law, and a sharp noise scale on high-girth cubic graphs** — [`paper.tex`](packages/mathematical-physics/matching_channel_research/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/matching_channel_research/README.md).

**Theorem** (Capacity and simulation separation) · `thm:main`

> For all such $`G`$, uniformly in $`0\lt \rho\le1`$,
>
> ```math
> \begin{aligned}
> \mathsf C(W_\rho)&=\max_\pi I_\pi(M;U)
>  =\frac{m-s_G}{8\mu^2}+O(N^{-2})\\
>  &=\frac{1-2s_G/N}{N}+O(N^{-2}),\\
>  d_{\rm TV}(W_\rho,\mathsf U)&\sim\frac{1}{\sqrt{\pi N}}.
> \end{aligned}
> ```
>
> The constant in the error in \[eq:capacity\] is absolute. Every channel $`W_\rho`$ admits exact public-coin simulation with $`m/\mu=2+O(N^{-1})`$ expected bits, without a worst-case length bound. Its ordinary matrix rank is at most $`|E|`$, and its maximum likelihood ratio against $`u`$ is at most $`m/\mu`$.
>
> Assume the two inputs in Section \[sec:inputs\]. For $`K_N`$ and for the cubic graphs $`G_n`$ of that section, respectively,
>
> ```math
> \begin{array}{c|cc}
>  &K_N&G_n,\ N=n(2n-3)\\\hline
>  \mathsf C(W_\rho)&N^{-1}+O(N^{-2})&2/(3N)+O(N^{-2})\\
>  \mathsf Q(W_\rho)\ (\rho\lt 1\text{ fixed})&\Omega(N)&\Omega(\sqrt N).
> \end{array}
> ```
>
> For these two families, the best input-independent output law has worst-case TV error $`\Theta(N^{-1/2})`$.

**Theorem** (Uniform-noise threshold) · `thm:noise`

> Fix $`0\lt \rho\lt 1`$, and set
>
> ```math
> W^{(t)}=(1-t)W_\rho+t\mathsf U,\qquad t_* =\frac{4(1-\rho)}N=\frac a b.
> ```
>
> On every graph, if $`t\ge t_*`$, then $`W^{(t)}`$ can be simulated exactly with at most $`\lceil\log_2(|E|+1)\rceil`$ classical bits, without shared resources. At $`t=t_*`$, $`W^{(t)}=W_1`$, and
>
> ```math
> d_{\rm TV}(W_\rho,W_1)\sim\frac{4(1-\rho)}{\sqrt\pi\,N^{3/2}}.
> ```
>
> For the two hard graph families, assuming the inputs in Section \[sec:inputs\], for every fixed $`0\lt \eta\lt 1`$ the lower bounds in \[eq:dense-sparse\] persist uniformly for $`0\le t\le(1-\eta)t_*`$. This is a threshold at the stated asymptotic scale, not a claim about all sequences $`t\lt t_*`$ approaching the endpoint.

**Corollary** (Regular graphs with a uniform fractional matching) · `cor:regular`

> If $`G`$ is $`d`$\-regular and all odd cuts have at least $`d`$ edges, then
>
> ```math
> s_G=\frac{N}{2d},\qquad \mathsf C(W_\rho)=\frac{1-1/d}{N}+O(N^{-2}).
> ```
>
> In particular this applies to complete graphs and bridgeless cubic graphs.

**Proposition** (Optimal order without a message) · `prop:no-msg`

> Suppose $`m-s_G\ge\kappa N`$ for a fixed $`\kappa\gt 0`$. Then
>
> ```math
> \inf_q\max_{M\in\mathcal M(G)}\mathop{\mathrm{TV}}(W_\rho(\cdot\mid M),q)=\Theta_\kappa(N^{-1/2}),
> ```
>
> uniformly in $`0\lt \rho\le1`$, where $`q`$ ranges over all output laws. Thus the error order of uniform output is optimal on the two hard families.

**Corollary** (A shared-resource tradeoff) · `cor:tradeoff`

> Suppose a simulation is permitted a shared classical seed with at most $`K`$ values, and, for each seed, a preshared pure entangled state of Schmidt rank at most $`R`$. If the communicated quantum register has dimension $`d`$, then in the fixed-shift hard cases
>
> ```math
> \log_2 K+\log_2 R+\log_2 d\ge\begin{cases}cN-1&K_N,\\cn-1&G_n,\end{cases}
> ```
>
> for all sufficiently large parameters. The same order bound holds in the below-threshold uniform-noise regime of Theorem \[thm:noise\].

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### minimax_bosonic_networks_2026-12-01

**Exact Minimax Entropy and Correlation in Passive Bosonic Networks — Thermal saddle points, majorization design, and a quantitative advantage of phase control** — [`minimax_bosonic_networks.tex`](packages/mathematical-physics/minimax_bosonic_networks_2026-12-01/minimax_bosonic_networks.tex)

Package notes: [`README.txt`](packages/mathematical-physics/minimax_bosonic_networks_2026-12-01/README.txt).

**Theorem** (Exact correlation game) · `thm:main`

> Assume the finite-energy two-input entropy photon-number inequality stated in Section \[sec:input\]. Then, for every $`U`$,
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

> For a fixed $`\mathbf n`$, $`U`$ is optimal in \[eq:value\] if and only if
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

> For odd $`m\ge3`$, every real mixer has, on the thermal probes of Theorem \[thm:calibration\],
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
> Under this condition, the marginal envelope, the correlation saddle value, and the increasing-objective formula \[eq:general-design\] are unchanged, provided coherent displacements are allowed.

**Corollary** (No entanglement guarantee from these data alone)

> The correlation minima above can always be attained by outputs separable across all output ports, including with the exact energies of Theorem \[thm:energy\]. Thus a positive value $`V(\mathbf n)`$ does not imply a positive universally guaranteed entanglement measure.

<sub>Also in `minimax_bosonic_networks.tex`, not listed: 1 definition, 5 lemmas.</sub>

### noncomputable_thermal_equilibrium

**Noncomputable thermal equilibrium in a fixed gapped polynomial system — A spectral realization theorem from single-fold Diophantine representations** — [`paper.tex`](packages/mathematical-physics/noncomputable_thermal_equilibrium/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/noncomputable_thermal_equilibrium/README.md).

**Theorem** (Fixed-system thermal noncomputability) · `thm:main`

> Assume the single-fold representation theorem stated in Section \[sec:input\]. There exist a finite integer $`R`$ and one fixed $`h\in\mathbb Z[X_1,\ldots,X_R]`$, of degree at most five, such that $`H=h(N_1,\ldots,N_R)`$ has all of the following properties.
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

> Inequality \[eq:count-main\] holds. In particular, $`H`$ has compact resolvent.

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

> If $`S`$ is noncomputable, equation \[eq:occupation-main\] holds for all real $`\alpha\gt 0`$ and $`\beta\gt 0`$.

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
> **(i)** Every $`H_a=h_a(N)`$ has the known vacuum as its unique ground state, gap exactly one, compact resolvent, and the uniform bounds \[eq:count-main\] and \[eq:heat-main\] with this same $`R`$.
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

### numerical_hardness_and_spin_currents_2026-12-01

**Sharp kinetic energy with matrix currents — Exact current elimination, singular densities, and equality cases in one dimension** — [`nonabelian_spin_current.tex`](packages/mathematical-physics/numerical_hardness_and_spin_currents_2026-12-01/nonabelian_spin_current.tex)

**Border Hardness Forces Numerical Anti-Concentration — Adaptive, randomized arithmetic approximation of the permanent** — [`robust_arithmetic_lower_bounds.tex`](packages/mathematical-physics/numerical_hardness_and_spin_currents_2026-12-01/robust_arithmetic_lower_bounds.tex)

Package notes: [`README.txt`](packages/mathematical-physics/numerical_hardness_and_spin_currents_2026-12-01/README.txt).

Imported inputs, stated below but not proved in the packet: Theorem (Imported spectral input) `thm:input`.

#### `nonabelian_spin_current.tex`

**Theorem** (Sharp matrix density–current bound) · `thm:main`

> Assume the inequality in Theorem \[thm:input\]. Every admissible $`\Gamma`$ satisfies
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
> Multiplication by $`U^*`$ gives an energy-preserving-up-to-$`E_J`$ bijection between the two admissible classes. It preserves the full occupation spectrum, so the same identity holds after fixing particle number, imposing the projection condition, or prescribing occupations. This theorem does not require Theorem \[thm:input\].

**Theorem** (Rigidity in the regular-connection class) · `thm:equality`

> Assume both parts of Theorem \[thm:input\]. Let $`\Gamma`$ be admissible and suppose its optimal connection $`A_*=\mathcal S_R^\dagger J`$ belongs to $`L^2_{\mathrm{loc}}`$. Equality holds in \[eq:main\] if and only if $`\Gamma`$ is the orthogonal projection onto the span of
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

> Both coefficients in \[eq:main\] are optimal. A nonzero equality state in Theorem \[thm:equality\] has integer particle number $`k\leq m`$ and every nonzero occupation equals one.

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

#### `robust_arithmetic_lower_bounds.tex`

**Theorem** (Positive-input numerical hardness) · `thm:headline`

> Assume the border circuit lower bound stated in `anthropics/formal-math/vp-vnp/Statement.lean`, at the commit specified in Section \[sec:source\]. There exist $`\gamma\gt 0`$ and $`n_0`$ such that, for every $`n\geq n_0`$, put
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
> For $`K`$ as above, define $`D,L,\eta_{F,s,K},B_{s,K}`$ by \[eq:parameters\]–\[eq:den\], and set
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

> If the input law $`\nu`$ has density at most $`M`$ relative to $`\mu_K`$, the right side of \[eq:main\] may be replaced by $`\min\lbrace 1,M C_{F,s,K}\varepsilon^{1/L}\rbrace`$. For every absolutely continuous law on $`K`$, even without a bounded density, the supremum success probability over all depth-$`s`$ programs tends to zero as $`\varepsilon\downarrow0`$.

**Corollary** (Expected-operation tradeoff) · `cor:expected`

> Under the hypotheses of Theorem \[thm:main\], any randomized arithmetic program, of arbitrary running time, satisfies
>
> ```math
> \mathbb P\lbrace \text{valid output with error at most }\varepsilon\rbrace
>  \leq \frac{\mathbb E T}{s+1}
>        +C_{F,s,K}\varepsilon^{1/(2^s+d)}.
> ```
>
> The assertion is trivial when $`\mathbb E T=\infty`$.

**Corollary** (Precision-uniform lower bound) · `cor:precision`

> Suppose for every $`\varepsilon\gt 0`$ an algorithm $`\mathcal A_\varepsilon`$ has absolute-error success probability at least $`p\gt 0`$ on the fixed input distribution. Then, whenever \[eq:hardness\] holds,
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

### polynomial_gibbs_trace_2026-11-30

**Quintic Gibbs ensembles with prescribed computability — Known ground states, an exact spectral gap, and halting-complete thermal probabilities** — [`polynomial_gibbs_trace.tex`](packages/mathematical-physics/polynomial_gibbs_trace_2026-11-30/polynomial_gibbs_trace.tex)

Package notes: [`README.md`](packages/mathematical-physics/polynomial_gibbs_trace_2026-11-30/README.md).

**Theorem** (Universal polynomial realization, relative to $`\mathsf{SF}`$) · `thm:main`

> Assume the single-fold representation theorem $`\mathsf{SF}`$ of Section \[sec:source\]. There are a finite integer $`M`$ and one polynomial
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

> Under $`\mathsf{SF}`$, the possible Turing degrees of finite partition functions of computable polynomial lattice energies at positive computable inverse temperatures are exactly the c.e. degrees. All of them already occur within the family in Theorem \[thm:main\], with its common finite mode count, quintic degree bound, known vacuum, and spectrum $`\mathbb N_0`$.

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

### programmable_hagedorn_temperatures

**Programmable Hagedorn temperatures with computable spectra — A sharp computability classification for fixed-mode polynomial Hamiltonians** — [`paper.tex`](packages/mathematical-physics/programmable_hagedorn_temperatures/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/programmable_hagedorn_temperatures/README.md).

**Theorem** (Universal spectral transfer) · `thm:transfer`

> Assume Input \[input:single\]. There exists a fixed integer-polynomial family $`h_e`$ on a common finite number of modes, indexed by natural numbers $`e`$, with the following properties whenever $`e`$ is a program computing a total sequence $`a_n\in\mathbb N`$ ($`n\ge1`$):
>
> **(i)** $`h_e`$ is a sum of nonnegative commuting terms of degree at most five, each involving at most four modes. The vacuum has energy zero and is the unique ground state. The occupation of a specified single mode by one particle, all other modes empty, is the unique first excited state at energy one. The resolvent is compact.
>
> **(ii)** There is a uniformly computable sequence $`b_{e,m}\in\mathbb N`$ ($`m\ge2`$) with $`b_{e,m}\le(m+1)^d`$ such that
>
> ```math
> \mu_0=\mu_1=1,\qquad \mu_m=b_{e,m}+a_{m-1}\quad(m\ge2).
> ```
>
> In particular all spectral data are computable uniformly under the totality promise. If $`a_n\ge1`$, the distinct spectrum is exactly $`\mathbb N`$.
>
> **(iii)** For every $`\beta\gt 0`$, as an identity of extended nonnegative reals,
>
> ```math
> Z_{h_e}(\beta)=B_e(\beta)+e^{-\beta}\sum_{n\ge1}a_ne^{-\beta n},
>       \quad B_e(\beta)=1+e^{-\beta}+\sum_{m\ge2}b_{e,m}e^{-\beta m}.
> ```
>
> The function $`B_e`$ is computable uniformly in $`e,\beta\gt 0`$, and has finite energy moments of all orders. Real-time unitary evolution is computable on computable vectors and exactly $`2\pi`$\-periodic.
>
> The coefficients of $`h_e`$ can be generated effectively from $`e`$ once a single fixed representing polynomial for a universal computation relation has been supplied. No numerical universal mode count is asserted.

**Theorem** (Classification of critical inverse temperatures) · `thm:critical`

> Among the systems in Theorem \[thm:transfer\] with $`a_n\ge1`$:
>
> **(i)** The possible finite $`\beta_{\mathrm c}`$ are exactly the nonnegative reals right-c.e. in $`0'`$. The value $`+\infty`$ is also possible. There is a system with finite positive $`\beta_{\mathrm c}\equiv_{\mathrm T}0''`$.
>
> **(ii)** For any fixed positive finite right-c.e.-in-$`0'`$ real $`b`$, there is such a system with $`\beta_{\mathrm c}=b`$ and $`Z_h(b)\lt \infty`$ if and only if $`b`$ is left-c.e. In particular every system with computable multiplicities and non-left-c.e. finite positive critical inverse temperature has divergent boundary trace.
>
> **(iii)** At each computable $`\beta\gt \beta_{\mathrm c}`$, $`Z_h(\beta)`$ and the Gibbs state are computable, as is the heat operator in trace norm. This is a pointwise assertion; it does not supply a uniform convergence modulus for all systems or all interior temperatures.

**Theorem** (A fixed boundary with arbitrary c.e. degree) · `thm:boundary`

> For every c.e. set $`A\subseteq\mathbb N`$, a member of the common architecture has full distinct spectrum $`\mathbb N`$, computable spectral data, $`\beta_{\mathrm c}=\log 2`$, and finite partition function at $`\beta=\log 2`$ with
>
> ```math
> Z_h(\log 2)\equiv_{\mathrm T} A\equiv_{\mathrm T} \langle 0|\rho_{\log 2}|0\rangle.
> ```
>
> Here $`\rho_\beta=e^{-\beta H}/Z_h(\beta)`$; the same degree holds for its trace-norm name, the heat operator in trace norm, and free energy. For noncomputable $`A`$, every computable nondecreasing unbounded nonnegative energy weight has infinite Gibbs expectation at the boundary. In particular all positive energy moments and the von Neumann entropy are infinite. At every computable $`\beta\gt \log 2`$, all these equilibrium operators are computable and all polynomial energy moments finite. At every $`0\lt \beta\lt \log 2`$ the heat operator is not trace class.

**Theorem** (Uniform boundary decision hardness) · `thm:fin`

> There is a uniformly indexed subfamily of the same architecture in which all spectral data are uniformly computable, the distinct spectrum is $`\mathbb N`$, and $`\beta_{\mathrm c}=\log 2`$ for every member, but the set of indices with $`Z_h(\log 2)\lt \infty`$ is $`\Sigma^0_2`$\-complete under many-one reductions. There is also a uniformly indexed family with $`\beta_{\mathrm c}\in\lbrace \log 2,2\log2\rbrace`$ whose larger critical temperature occurs on a $`\Pi^0_2`$\-complete set. In particular no uniform algorithm with oracle $`0'`$ can even distinguish these two critical inverse temperatures under that promise.

*Proof uses an imported input. Proved in "Second-level completeness at a common phase boundary" ("This proves"), but uses the accepted single-fold theorem (family 242) as unproved input.*

**Proposition** (Boundary finiteness forces lower semicomputability) · `prop:left`

> Let $`\mu_n\ge1`$ be computable positive integer multiplicities and let $`b=\limsup_n (\log\mu_n)/n`$ be positive and finite. If $`\sum_n\mu_n e^{-bn}\lt \infty`$, then $`b`$ is left-c.e.

**Corollary** (All-temperature no-go principle)

> For any fixed integer-spectrum Hamiltonian with computable finite multiplicities and finite partition trace at every positive inverse temperature, every individual trace value at a positive computable inverse temperature is computable. If its finite spectral lists are computable, the same holds for the heat operator and Gibbs state in trace norm.

**Proposition** (Oracle equivalences) · `prop:oracle`

> For a fixed Hamiltonian of Theorem \[thm:transfer\] and a positive computable inverse temperature $`\beta`$ at which $`Z=Z_h(\beta)\lt \infty`$, the following objects have the same Turing degree: $`Z`$, the trace-norm name of $`e^{-\beta H}`$, the trace-norm name of $`\rho_\beta`$, the vacuum probability, and free energy $`-\beta^{-1}\log Z`$. More precisely the oracles for Cauchy names of any of them can compute names of the others.

**Theorem** (Effective-moment criterion) · `thm:moment`

> Let $`\mu_m`$ be any uniformly computable finite nonnegative integer multiplicities, not necessarily from the compiler, and let $`\beta\gt 0`$ be computable with $`0\lt Z=\sum_m\mu_me^{-\beta m}\lt \infty`$. Then $`Z`$ is computable if and only if there exists a computable nondecreasing unbounded weight $`w:\mathbb N\to\mathbb N`$ with
>
> ```math
> \sum_m w(m)\mu_me^{-\beta m}\lt \infty.
> ```
>
> Equivalently the energy distribution has finite expectation of at least one such weight.

<sub>Also in `paper.tex`, not listed: 1 accepted input, 1 lemma, 2 remarks.</sub>

### proved_extensions_rank_and_recombination

**Three entropy scales in biased quantum recombination — Exact contraction, three Gaussian transition windows, and the crossover from balanced to biased donors** — [`biased_recombination/paper.tex`](packages/mathematical-physics/proved_extensions_rank_and_recombination/biased_recombination/paper.tex)

**A two-scale law for elliptic ranks across multiquadratic subfields — Exact subfield censuses, a complete total-rank spectrum, and simultaneous arithmetic realization** — [`rank_spectrum/rank_spectrum.tex`](packages/mathematical-physics/proved_extensions_rank_and_recombination/rank_spectrum/rank_spectrum.tex)

Package notes: [`README.txt`](packages/mathematical-physics/proved_extensions_rank_and_recombination/README.txt).

#### `biased_recombination/paper.tex`

**Theorem** (Inherited sharp coefficient, with proof) · `thm:exact`

> For $`n\ge2`$, put
>
> ```math
> K_n(w)=\sum_j\bigl[1-(1-w_j)^n\bigr],\qquad
>  \eta_n(w)=\frac{n-K_n(w)}{n-1}.
> ```
>
> Then
>
> ```math
> \sup_{\mathop{\mathrm{TC}}(\rho)\gt 0}\frac{\mathop{\mathrm{TC}}(\mathcal R_w(\rho))}{\mathop{\mathrm{TC}}(\rho)}=\eta_n(w).
> ```
>
> The supremum is unchanged when restricted to classical binary states. Moreover $`\mathcal R_p\circ\mathcal R_q=\mathcal R_{p\otimes q}`$.

**Theorem** (Gaussian entropy profile) · `thm:central`

> Let $`p`$ be fixed and nonuniform. For every real $`z`$, set
>
> ```math
> t_n(z)=\left\lfloor\frac{\log n}{H}
>              +z\sqrt{\frac{V\log n}{H^3}}\right\rfloor.
> ```
>
> Then
>
> ```math
> \eta_{n,t_n(z)}\longrightarrow\Phi(-z),
> ```
>
> where $`\Phi`$ is the standard normal distribution function. More quantitatively, there is a finite $`C_p`$ such that, for all $`n\ge2`$, $`t\ge1`$,
>
> ```math
> \left|\eta_{n,t}
>    -\Phi\!\left(\frac{\log n-tH}{\sqrt{tV}}\right)\right|
>        \le\frac{C_p}{\sqrt t}.
> ```
>
> For each fixed $`0\lt \varepsilon\lt 1`$, the first integer time with $`\eta_{n,t}\le\varepsilon`$ satisfies
>
> ```math
> t_\varepsilon(n)=\frac{\log n}{H}
>        +\Phi^{-1}(1-\varepsilon)\sqrt{\frac{V\log n}{H^3}}+O_{p,\varepsilon}(1).
> ```

**Theorem** (Logarithmic rates and exact exterior equivalents) · `thm:five`

> Fix nonuniform $`p`$. Suppose $`n,t\to\infty`$ and $`\log n/t\to a\gt 0`$. For $`a\lt H`$,
>
> ```math
> -\frac1t\log\eta_{n,t}\longrightarrow
>  \begin{cases}
>  H_2-a,&0\lt a\le B,\\
>  I(a),&B\le a\lt H.
>  \end{cases}
> ```
>
> For $`a\gt H`$,
>
> ```math
> -\frac1t\log(1-\eta_{n,t})\longrightarrow
>  \begin{cases}
>  I(a),&H\lt a\le A,\\
>  a-\log m,&a\ge A.
>  \end{cases}
> ```
>
> At the strict exterior ranges there are sharper equivalents:
>
> ```math
> \begin{aligned}
> 1-\eta_{n,t}&\sim\frac{m^t}{n}&&\text{if }a\gt A,\\
>  \eta_{n,t}&\sim\frac n2 r_2^t&&\text{if }0\lt a\lt B.
> \end{aligned}
> ```
>
> Both rate expressions agree at their joining endpoints.

**Theorem** (Support and collision windows) · `thm:outer`

> For $`\theta\in\lbrace 1,-1\rbrace`$ and fixed $`z\in\mathbb R`$, set
>
> ```math
> t_\theta(n,z)=\left\lfloor\frac{\log n}{a_\theta}
>                    +z\sqrt{\frac{V_\theta\log n}{a_\theta^3}}\right\rfloor.
> ```
>
> Then
>
> ```math
> \begin{aligned}
> \frac{1-\eta_{n,t_1(n,z)}}{m^{t_1(n,z)}/n}
>       &\longrightarrow\Phi(-z),\\
>  \frac{\eta_{n,t_{-1}(n,z)}}{(n/2)r_2^{t_{-1}(n,z)}}
>       &\longrightarrow\Phi(z).
> \end{aligned}
> ```
>
> In particular, at the rounded centers $`t=\lfloor L/A\rfloor`$ and $`t=\lfloor L/B\rfloor`$, respectively,
>
> ```math
> 1-\eta_{n,t}\sim\frac{m^t}{2n},\qquad
>  \eta_{n,t}\sim\frac n4r_2^t.
> ```
>
> These results hold for arithmetic and nonarithmetic donor logarithms alike.

**Proposition** (Transfer of the surprisal distribution) · `prop:transfer`

> Let $`n\to\infty`$.
>
> **1\.** If $`(S_n-c_n)/b_n\Rightarrow Z`$, $`b_n\to\infty`$, and $`(\log n-c_n)/b_n\to x`$ at a continuity point of the distribution of $`Z`$, then $`\eta_n(w^{(n)})\to\mathbb P(Z\le x)`$.
>
> **2\.** If $`\log n-S_n\Rightarrow Z`$ on a bounded scale, then $`\eta_n(w^{(n)})\to\mathbb E f(e^Z)`$.

**Theorem** (Lognormal crossover) · `thm:crossover`

> Fix $`m\ge2`$, and let integer system sizes $`n`$ tend to infinity along a sequence. Let $`p^{(n)}\to(1/m,\ldots,1/m)`$ and let $`t_n\to\infty`$ be integers. Suppose
>
> ```math
> \log n-t_n\log m\to a\in\mathbb R,\qquad
>  t_n\mathop{\mathrm{Var}}_{p^{(n)}}(-\log p^{(n)}_J)\to v\in[0,\infty).
> ```
>
> Then
>
> ```math
> \eta_{n,t_n}(p^{(n)})\longrightarrow
>  F(a,v):=\mathbb E f\!\left(\exp(a+v/2+\sqrt v\,Z)\right),
>  \qquad Z\sim N(0,1).
> ```
>
> The interpretation at $`v=0`$ is $`F(a,0)=f(e^a)`$. For binary donors $`p^{(n)}=(1/2+b/\sqrt{\log n},1/2-b/\sqrt{\log n})`$, with fixed $`b`$, the accumulated variance is $`v=4b^2/\log2`$ whenever the first limit in \[eq:crossoverhyp\] holds.

**Theorem** (Exact penalty for accumulated bias) · `thm:penalty`

> For $`a\in\mathbb R`$, $`v\ge0`$, the crossover profile obeys
>
> ```math
> \partial_v F=\frac12(\partial_{aa}F+\partial_aF)
>    =\frac12\mathbb E[Xe^{-X}]\gt 0,
>  \qquad X=e^{a+v/2+\sqrt vZ}.
> ```
>
> At $`v=0`$ the derivative is the right derivative. Thus accumulated donor bias strictly increases the retained entropy fraction at every fixed balanced-time phase $`a`$. More explicitly,
>
> ```math
> F(a,v)=f(e^a)+\frac v2e^{a-e^a}+O_a(v^2)\quad(v\downarrow0).
> ```
>
> For fixed $`a`$, $`F(a,v)\to1`$ as $`v\to\infty`$. On the recentered scale,
>
> ```math
> F(-v/2+z\sqrt v,v)\longrightarrow\Phi(z)
>  \qquad(v\to\infty).
> ```

**Proposition** (Uniform witnesses) · `prop:witness`

> Let $`R\ge\log n`$ and $`\varepsilon=e^{-R}`$, and use the common-bit state $`\rho_\varepsilon`$ from Theorem \[thm:exact\]. For every donor vector $`w`$,
>
> ```math
> 0\le\eta_n(w)-\frac{\mathop{\mathrm{TC}}(\mathcal R_w(\rho_\varepsilon))}{\mathop{\mathrm{TC}}(\rho_\varepsilon)}
>  \le\frac{n+n^2\log2}{(n-1)R}.
> ```
>
> In particular, taking $`R=e^n`$ gives one input family, independent of $`p`$ and $`t`$, whose additive error is $`O(ne^{-n})`$. It witnesses every fixed logarithmic-time rate in Theorem \[thm:five\] and all three transition profiles, with relative error tending to zero for their polynomially small tails.

<sub>Also in `biased_recombination/paper.tex`, not listed: 2 lemmas.</sub>

#### `rank_spectrum/rank_spectrum.tex`

**Theorem** (Exact two-scale subfield census) · `thm:main`

> Assume \[eq:minimal\], and use the accepted pattern classification. Let $`M(a)`$ be the number of $`\lambda\in V^*`$ with $`|\mathcal W_q(\lambda)|=a`$.
>
> If $`q`$ has degree at most two, let $`2s`$ be the rank of its polarization. Then
>
> ```math
> M(2^{r-s})=4^s,\qquad M(0)=2^r-4^s,
> ```
>
> and $`M`$ is zero at all other arguments.
>
> If $`q`$ has degree three, write $`q=Q+ABC`$ with $`A,B,C`$ independent and set
>
> ```math
> W=\ker A\cap\ker B\cap\ker C,
>  \qquad B_Q(u,v)=Q(u+v)+Q(u)+Q(v)+Q(0).
> ```
>
> Define $`s,k,t`$ intrinsically by
>
> ```math
> \begin{aligned}
> 2s&=\mathop{\mathrm{rank}}(B_Q|_{W\times W}),\\
>  Z&=\lbrace z\in W:B_Q(z,w)=0\text{ for all }w\in W\rbrace ,\\
>  T:Z&\longrightarrow(V/W)^*,\qquad
>        T(z)(v+W)=B_Q(z,v),\\
>  k&=\mathop{\mathrm{rank}} T,\qquad t=\dim\ker T=r-3-2s-k.
> \end{aligned}
> ```
>
> Then $`0\le k\le3`$, $`s,t\ge0`$. With $`m=2^{s+t}`$, the entire nonzero census is the following table; $`M(0)`$ is $`2^r`$ minus the sum of the listed multiplicities.
>
> | $`k`$ | nonzero magnitude | multiplicity |
> | --- | --- | --- |
> | $`0`$ | $`2m`$ | $`7\cdot4^s`$ |
> |  | $`6m`$ | $`4^s`$ |
> | $`1`$ | $`4m`$ | $`8\cdot4^s`$ |
> |  | $`8m`$ | $`2\cdot4^s`$ |
> | $`2`$ | $`8m`$ | $`16\cdot4^s`$ |
> | $`3`$ | $`8m`$ | $`64\cdot4^s`$ |
>
> For every integer $`a\ge0`$, the number of index-two subfields $`F\subset K`$ with $`|2\mathop{\mathrm{rank}} E(F)-R|=a`$ is exactly
>
> ```math
> \boxed{\ M(2a)-\mathbf 1_{\lbrace |D-2R|=2a\rbrace }\ }.
> ```
>
> Consequently the nonzero deviations have at most two sizes. If there are two, their ratio is three in the case $`k=0`$ and two in the case $`k=1`$. The table is an absolute-deviation census; it does not by itself specify how many subfields have ranks above or below $`R/2`$.

*Proof uses an imported input. Computation section proves the census, but under the assumed rank hypothesis and the accepted imported pattern classification (Boolean form Q+ABC).*

**Corollary** (Complete total-rank spectrum) · `cor:total`

> For $`r\ge3`$, define
>
> ```math
> \mathcal B_r=\lbrace 0\rbrace
>  \cup\lbrace \pm2^e:\lfloor r/2\rfloor\le e\le r\rbrace
>  \cup\lbrace \pm3\cdot2^e:\lfloor r/2\rfloor\le e\le r-2\rbrace .
> ```
>
> Under \[eq:minimal\],
>
> ```math
> D-2\mathop{\mathrm{rank}} E(K)\in\mathcal B_r.
> ```
>
> Every value $`(D-b)/2`$, $`b\in\mathcal B_r`$, occurs under the accepted arithmetic inputs. Thus the full spectrum contains exactly $`4\lceil r/2\rceil+1`$ ranks. All ranks are divisible by $`2^{\lfloor r/2\rfloor-1}`$.
>
> More precisely, for each $`c\in\lbrace 0,1\rbrace`$ there is one curve $`E_{r,c}/\mathbb Q`$ of analytic and algebraic rank $`c`$ that realizes every interior rank in the spectrum in infinitely many collectively linearly disjoint totally real degree-$`D`$ fields. It also realizes rank $`0`$ when $`c=0`$, or rank $`D`$ when $`c=1`$, and cannot realize the other endpoint under \[eq:minimal\]. Full BSD holds over every subfield of every such realization. The number of possible ranks for a fixed $`c`$ is therefore $`4\lceil r/2\rceil`$.

*Proof uses an imported input. Spectrum proved from census and bias proposition; realization uses accepted universal-curve theorem (Goldfeld density, full BSD imported).*

**Proposition** (Four-core reduction; cf. \[bbnp\]) · `prop:normal`

> Up to an invertible affine change of arguments and addition of an affine function, $`f`$ is
>
> ```math
> f_k=x_1x_2x_3+\sum_{i=1}^k x_i z_i
>                 +\sum_{j=1}^s u_jv_j,
> ```
>
> with $`t`$ further unused coordinates. The number of variables is $`r=3+k+2s+t`$, and $`s,k,t`$ are the invariants above.

**Proposition** (Exact Boolean bias spectrum) · `prop:bias`

> For $`r\ge3`$, the set of integer biases $`\sum_x(-1)^{q(x)}`$ of all functions $`q=Q+ABC`$ on $`\mathbb F_2^r`$ is precisely $`\mathcal B_r`$ in \[eq:bias-set\].

**Corollary** (Every invariant row occurs arithmetically) · `cor:sharp`

> Fix integers $`s,t\ge0`$ and $`k\in\lbrace 0,1,2,3\rbrace`$, and put $`r=3+k+2s+t`$. For either prescribed base rank $`c=0`$ or $`1`$, the cubic census in Theorem \[thm:main\] with these invariants occurs for the fixed universal curve $`E_{r,c}`$ in infinitely many totally real degree-$`2^r`$ extensions satisfying \[eq:minimal\]. Full BSD holds over every intermediate field. The quadratic census is equally realizable for every permitted quadratic rank $`2s\le r`$.

**Proposition** (Polynomial algebra after the local data are given) · `prop:algorithm`

> Suppose the coefficients of $`Q`$ and the three forms $`A,B,C`$ are supplied over $`\mathbb F_2`$, in $`r`$ variables. The bias $`\mathcal W_q(0)`$, the complete absolute Walsh census, and hence the exact absolute-deviation census \[eq:arithmetic-census\], can be computed using $`O(r^3)`$ binary-field operations, together with a constant number of integer operations on $`O(r)`$\-bit integers. In the arithmetic setting this computes the rank and census under the promise \[eq:minimal\].

<sub>Also in `rank_spectrum/rank_spectrum.tex`, not listed: 3 lemmas.</sub>

### proveit_holonomy_and_quantum_queries_2026-12-01

**Exact fermionic kinetic energy on a ring — Arbitrary density profiles, a sharp Pauli threshold, Fermi parity, and an obstruction to local formulas** — [`holonomy_kinetic_energy.tex`](packages/mathematical-physics/proveit_holonomy_and_quantum_queries_2026-12-01/holonomy_kinetic_energy.tex)

**Exact query complexity for irreducible permutation oracles — Universal tensor squares, exact discrimination, and an exponential tradeoff for unqueried ancillas** — [`quantum_permutation_queries.tex`](packages/mathematical-physics/proveit_holonomy_and_quantum_queries_2026-12-01/quantum_permutation_queries.tex)

Package notes: [`README.md`](packages/mathematical-physics/proveit_holonomy_and_quantum_queries_2026-12-01/README.md).

#### `holonomy_kinetic_energy.tex`

**Theorem** (Exact functional for arbitrary density profiles) · `thm:profile`

> Let $`h\in H^1_{\rm per}([0,L];\mathbb R)`$ be nonnegative and not identically zero. Put $`\rho=h^2`$ and assume
>
> ```math
> 0\lt \nu:=\int_0^L\rho\,dx\leq1.
> ```
>
> Define the extended resistance integral
>
> ```math
> \mathcal R_\rho=\int_0^L\frac{dx}{\rho(x)},\qquad 1/\infty=0.
> ```
>
> For every $`A`$ as above, the prescribed fields $`R=\rho I_m`$, $`J=\rho A`$ are ensemble representable, and their exact minimum is
>
> ```math
> \boxed{\displaystyle
>  \mathcal F_L(\rho I_m,\rho A)
>  =m\int_0^L|h'|^2\,dx
>    +\int_0^L\rho\mathop{\mathrm{tr}}(A^2)\,dx
>    +\frac{\mathfrak h(W)}{\mathcal R_\rho}.}
> ```
>
> The minimum is attained by a state of rank at most $`2m`$. If $`h`$ has a zero, then $`\mathcal R_\rho=\infty`$, and rank at most $`m`$ suffices.

**Corollary** (A density zero screens the global obstruction) · `cor:zero`

> Under Theorem \[thm:profile\], if $`\rho`$ vanishes anywhere, then
>
> ```math
> \mathcal F_L(\rho I_m,\rho A)
>  =m\int_0^L|h'|^2\,dx+\int_0^L\rho\mathop{\mathrm{tr}}(A^2)\,dx
> ```
>
> for every holonomy. If $`\rho\gt 0`$ everywhere, the excess over these two terms vanishes if and only if $`W=I_m`$.

**Theorem** (Exact Pauli saturation criterion) · `thm:pauli`

> Let $`h\gt 0`$ be as above, but now allow any $`\nu=\int\rho\gt 0`$. The right-hand side of \[eq:profile\] is a lower bound for every admissible state with the prescribed fields. Define
>
> ```math
> z_\rho=\nu^{-1}\int_0^L\rho(x)e^{2\pi i y(x)}dx,
>  \qquad t_j=\theta_j/(2\pi),
> ```
>
> where $`y`$ is \[eq:y\]. This lower bound is attained by an admissible state if and only if, for every $`j`$,
>
> ```math
> \boxed{\displaystyle
>  \lambda_{j,+}:=\frac\nu2\left(1+
>  \sqrt{(1-2t_j)^2+4t_j(1-t_j)|z_\rho|^2}\right)\leq1.}
> ```
>
> Whenever \[eq:pauli\] holds, \[eq:profile\] is therefore the exact minimum, even if $`\nu\gt 1`$.

**Corollary** (Exact sinusoidal family) · `cor:sinusoid`

> Let $`\rho(x)=(\nu/L)(1+\varepsilon\cos(2\pi x/L))`$, with $`|\varepsilon|\lt 1`$, $`0\lt \nu\leq1`$, and $`s=\sqrt{1-\varepsilon^2}`$. Then
>
> ```math
> \mathcal F_L(\rho I_m,\rho A)-\int_0^L\rho\mathop{\mathrm{tr}}(A^2)dx
>  =\frac\nu{L^2}\left[m\pi^2(1-s)+s\mathfrak h(W)\right].
> ```
>
> In particular, when $`W=-I_m`$, this residual is exactly $`m\nu\pi^2/L^2`$, independent of $`\varepsilon`$. For arbitrary $`\nu\gt 0`$ and $`W=-I_m`$, the same lower bound is attained precisely when $`\nu(1+|\varepsilon|)\leq2`$; throughout that range it is again the exact minimum.

**Theorem** (Complete uniform-density filling law) · `thm:allfill`

> For every $`\nu\gt 0`$ and every Hermitian $`A\in L^2`$,
>
> ```math
> \boxed{\displaystyle
>  \mathcal F_L((\nu/L)I_m,(\nu/L)A)
>  =\frac\nu L\int_0^L\mathop{\mathrm{tr}}(A^2)dx
>   +\frac{4\pi^2}{L^2}\sum_{j=1}^m e_\nu(\theta_j/(2\pi)).}
> ```
>
> An explicit minimizer uses, in each twisted channel, a consecutive block of fully occupied Fourier modes and at most two partly occupied endpoint modes.

**Corollary** (Integer filling and Fermi parity) · `cor:parity`

> For an integer $`q\geq1`$,
>
> ```math
> \boxed{\displaystyle
>  \mathcal F_L((q/L)I_m,(q/L)A)
>  =\frac qL\int_0^L\mathop{\mathrm{tr}}(A^2)dx
>   +\frac{m\pi^2q(q^2-1)}{3L^2}
>   +\frac q{L^2}\mathfrak h((-1)^{q-1}W).}
> ```
>
> The last term lies between $`0`$ and $`mq\pi^2/L^2`$. It vanishes exactly when $`W=(-1)^{q-1}I_m`$.

**Theorem** (Slater representability at unit channel mass) · `thm:slater`

> Let $`h\geq0`$, $`h\in H^1_{\rm per}`$, and $`\int h^2=1`$. The fields $`R=h^2I_m`$, $`J=h^2A`$ are represented by a rank-$`m`$ orthogonal projection if and only if at least one of the following holds:
>
> **(i)** $`h`$ has a zero on the circle;
>
> **(ii)** the holonomy $`W`$ equals $`I_m`$.
>
> They always have an ensemble representation. If $`h\gt 0`$ and $`W\ne I_m`$, no single $`m`$\-particle Slater determinant represents the fields, although a rank-at-most-$`2m`$ ensemble state attains the exact constrained minimum.

**Theorem** (Smooth currents indistinguishable by every local jet integral) · `thm:nonlocal`

> Fix $`L\gt 0`$ and $`0\lt \nu\leq1`$, with $`\rho=\nu/L`$ and $`m=2`$. There exist smooth periodic Hermitian currents $`J_0,J_1`$ such that
>
> **(i)** both have zero charge current $`\mathop{\mathrm{tr}} J_i(x)=0`$ and zero spatial mean;
>
> **(ii)** their local current costs are equal;
>
> **(iii)** for every finite $`k`$ and every translation-invariant integrand $`f`$ for which both integrals exist,
>
> ```math
> \int_0^L f(J_0,J_0',\ldots,J_0^{(k)})dx
>  =\int_0^L f(J_1,J_1',\ldots,J_1^{(k)})dx;
> ```
>
> **(iv)** nevertheless their exact minimum energies differ by
>
> ```math
> \mathcal F_L(\rho I_2,J_1)-\mathcal F_L(\rho I_2,J_0)=\frac{2\nu\pi^2}{L^2}\gt 0.
> ```
>
> Consequently the exact functional on this smooth class cannot be expressed as a translation-invariant integral depending on finitely many derivatives of the density and current.

<sub>Also in `holonomy_kinetic_energy.tex`, not listed: 4 lemmas, 1 remark.</sub>

#### `quantum_permutation_queries.tex`

**Theorem** (Exact irreducible-oracle query classification) · `thm:classification`

> Let $`Q_{\rm irr}(n)`$ be the least number of queries that permits perfect identification of every $`g\in\mathfrak S_n`$, optimized over the choice of one irreducible oracle and with unrestricted ancillary systems. Under Input \[in:universal\],
>
> ```math
> Q_{\rm irr}(n)=
>  \begin{cases}
>  0,&n=1,\\
>  \infty,&n=2,\\
>  3,&n\in\lbrace 4,9\rbrace ,\\
>  2,&n\ge3,\ n\notin\lbrace 4,9\rbrace .
>  \end{cases}
> ```
>
> Parallel protocols attain all finite values, and adaptivity cannot reduce them. For $`n=4`$ and $`n=9`$ the stated three-query protocols can be chosen with no unqueried ancilla.

**Theorem** (Exponential ancillary resource separation) · `thm:staircase`

> Let $`m\ge2`$, $`n=N_m`$, $`d_m=\dim S^{\rho_m}`$, and
>
> ```math
> p_m=\frac{d_m^2}{n!},\qquad c=\log 8-2\gt 0.
> ```
>
> Under Input \[in:staircase\] the following hold.
>
> **1\.** The optimal one-query success, with unrestricted ancillas, is exactly $`p_m`$. Perfect identification requires exactly two queries when the ancilla is unrestricted.
>
> **2\.** If $`A_k(m)`$ denotes the minimum ancillary dimension for perfect parallel identification with $`k`$ queries, then
>
> ```math
> \boxed{\quad
>  A_2(m)\ge\left\lceil p_m^{-1}\right\rceil,\qquad
>  A_3(m)\le\left\lceil p_m^{-1/2}\right\rceil,\qquad A_4(m)=1.
>  \quad}
> ```
>
> In fact the exact value at every $`k`$ is given by Theorem \[thm:frontier\].
>
> **3\.** Put $`s=m+\tfrac12=\sqrt{2n+\tfrac14}`$ and
>
> ```math
> C_*=\exp\!\left(\tfrac14-2\zeta'(-1)\right)G(3/2)^2,
> ```
>
> where $`G`$ is the Barnes $`G`$\-function. Then
>
> ```math
> \boxed{\quad
>  p_m=C_*\,s^{11/12}2^{-s}e^{-cn}
>        \bigl(1+O(n^{-1})\bigr).
>  \quad}
> ```
>
> In particular, writing $`b_k(m)=\lceil\log_2 A_k(m)\rceil`$ for ancillary qubits, two queries necessarily require
>
> ```math
> b_2(m)\ge
>  \left(3-\frac{2}{\log2}\right)n+o(n),
> ```
>
> whereas three queries can succeed with
>
> ```math
> b_3(m)\le
>  \left(\frac32-\frac{1}{\log2}\right)n+o(n).
> ```
>
> The two leading constants are approximately $`0.1146099182`$ and $`0.0573049591`$. Four queries need zero unqueried ancillary qubits.

**Theorem** (Parallel resource frontier) · `thm:frontier`

> For every $`k\ge0`$ and $`a\ge1`$, the exact optimal success is
>
> ```math
> \boxed{\displaystyle
>  P_V(k,a)=\frac1M
>   \sum_{\nu\in\mathop{\mathrm{Irr}}(G)}
>   d_\nu\min\lbrace d_\nu,a\,m_\nu(k)\rbrace .}
> ```
>
> It is achieved by a pure input and a covariant measurement, with the same success for every $`g\in G`$.
>
> Perfect identification is possible precisely when $`a\,m_\nu(k)\ge d_\nu`$ for every $`\nu`$. If all $`m_\nu(k)\gt 0`$, the minimum ancillary dimension is therefore
>
> ```math
> A_V(k)=\max_\nu\left\lceil \frac{d_\nu}{m_\nu(k)}\right\rceil.
> ```
>
> If any multiplicity is zero, $`A_V(k)=\infty`$.

**Theorem** (Unrestricted adaptive bound) · `thm:adaptive`

> The optimal success of any $`k`$\-query adaptive protocol with unrestricted ancillary systems is
>
> ```math
> P_V^{\rm ad}(k)=
>  \frac1M\sum_{\nu:m_\nu(k)\gt 0}d_\nu^2.
> ```
>
> A parallel protocol attains it. Hence perfect identification is possible if and only if $`V^{\otimes k}`$ contains every irreducible representation.

**Theorem** (A general two-three-four-query tradeoff) · `thm:234`

> Suppose that $`V`$ is an irreducible representation of dimension $`d`$, $`G`$ is nontrivial, and $`V^{\otimes2}`$ contains every irreducible. Put
>
> ```math
> p=\frac{d^2}{M},\qquad D=\max_\nu d_\nu.
> ```
>
> Then exactly two queries are necessary and sufficient for perfect identification with an unrestricted ancilla. For parallel exact identification,
>
> ```math
> \left\lceil p^{-1}\right\rceil\le A_V(2)\le D,\qquad
>  A_V(3)\le\left\lceil D/d\right\rceil\le\left\lceil p^{-1/2}\right\rceil,\qquad
>  A_V(4)=1.
> ```
>
> The optimal one-query success is
>
> ```math
> P_V(1,a)=\frac{d\min(d,a)}{M},\qquad
>  P_V^{\rm ad}(1)=p\lt 1.
> ```

**Corollary** (A quantitative ancillary threshold) · `cor:threshold`

> For every $`a\ge1`$,
>
> ```math
> P_V(2,a)\le\min\lbrace 1,ap\rbrace .
> ```
>
> In particular, an exact universal square need not make two-query identification possible with a small ancillary space. If $`p`$ tends to zero exponentially, so does the success of every two-query protocol with $`a`$ below the reciprocal exponential scale.

**Proposition** (Full equivalent) · `prop:asymptotic`

> With $`s=m+\tfrac12`$ and $`C_*`$ as in Theorem \[thm:staircase\],
>
> ```math
> \log p_m=-cn-s\log2+\frac{11}{12}\log s+\log C_*
>                 +O(s^{-2}).
> ```

**Corollary** (Failure below the two-query scale) · `cor:subcritical`

> Let $`a_m`$ be any sequence of ancillary dimensions such that $`\log a_m\le(c-\varepsilon)n`$ for some fixed $`\varepsilon\gt 0`$. Then every parallel two-query protocol for the staircase oracle has success tending to zero exponentially:
>
> ```math
> P_{\rho_m}(2,a_m)
>  \le\exp[-\varepsilon n+o(n)].
> ```
>
> Nevertheless exact two-query identification is possible with a large enough ancilla, and exact three-query identification is possible with $`\log a_m\le(c/2+o(1))n`$.

<sub>Also in `quantum_permutation_queries.tex`, not listed: 2 accepted inputs, 1 definition, 1 lemma.</sub>

### proveit_new_results_2026-12-01

**Sharp curvature costs and exact shell filling for noncommuting matrix currents** — [`clifford_currents/paper.tex`](packages/mathematical-physics/proveit_new_results_2026-12-01/clifford_currents/paper.tex)

**Optimal observation budgets in weakly disordered tree reconstruction — Polynomial averaged errors, a sharp allocation formula, and a three-regime cost transition** — [`disorder_allocation/paper.tex`](packages/mathematical-physics/proveit_new_results_2026-12-01/disorder_allocation/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/proveit_new_results_2026-12-01/README.md).

#### `clifford_currents/paper.tex`

**Theorem** (Sharp anisotropic bounds) · `thm:anisotropic`

> Let $`S=\sum_{i=1}^d|a_i|`$ and $`\theta=S-\lfloor S\rfloor`$. For every $`\rho\gt 0`$,
>
> ```math
> \mathcal F_d(\rho,a)\ge m\rho\max\lbrace S^2,S\rbrace .
> ```
>
> For $`0\lt \rho\le1`$ the constraint class is nonempty and
>
> ```math
> \boxed{\quad m\rho S^2\le\mathcal F_d(\rho,a)
>        \le m\rho\bigl(S^2+\theta(1-\theta)\bigr).\quad}
> ```
>
> In particular the error above the quadratic lower bound is at most $`m\rho/4`$, independently of $`d`$, $`a`$, and the internal dimension except for the particle-number factor. Moreover,
>
> ```math
> \mathcal F_d(\rho,a)=m\rho S\quad(0\le S\le1),\qquad
>  \mathcal F_d(\rho,a)=m\rho S^2\quad(S\in\mathbb Z_{\ge0}).
> ```
>
> The upper bounds and equalities are attained by explicit finite-rank states supported on coordinate-axis Fourier modes.

**Corollary** (Sharp curvature cost in the constant Clifford class) · `cor:curvature`

> Put $`A_i=a_i\mathsf C_i`$ and $`F_{ij}=-i[A_i,A_j]`$. For every feasible state,
>
> ```math
> \boxed{\quad T(\Gamma)\ge
>    \rho\sum_i\mathop{\mathrm{tr}} A_i^2+
>    \rho\sum_{i\lt j}\mathop{\mathrm{tr}}|F_{ij}|=m\rho S^2.\quad}
> ```
>
> For $`0\lt \rho\le1`$ and integral $`S`$, equality is attained. Consequently neither the coefficient of the first term nor the coefficient of the curvature term can be increased uniformly while the other is kept fixed.

**Theorem** (Exact answer at every density) · `thm:allrho`

> For every $`\rho\gt 0`$ and $`a\in\mathbb R`$,
>
> ```math
> \boxed{\quad \mathcal F_d(\rho,(a,\ldots,a))
>                   =m\mathcal E_d(\rho,da).\quad}
> ```
>
> Every minimizer of the scalar problem fills all signed radii strictly between its smallest and largest occupied radii to capacity. Only its two boundary radii can be partially occupied. The exact dual formula is
>
> ```math
> \mathcal E_d(\rho,r)=\max_{\lambda,v\in\mathbb R}
>  \left\lbrace \lambda\rho+v\rho r
>    -\sum_{x\in\mathcal X_d}c_x(\lambda+vx-x^2)_+\right\rbrace .
> ```
>
> The sum is finite for every $`(\lambda,v)`$, and the maximum is attained. An optimal scalar filling yields an explicit finite-rank state attaining \[eq:allrho\] and the full matrix-valued constraints in \[eq:functional\].

**Corollary** (The dilute shell law) · `cor:dilute`

> For $`0\lt \rho\le1`$ and every $`a\in\mathbb R`$,
>
> ```math
> \boxed{\quad \mathcal F_d(\rho,(a,\ldots,a))=m\rho\Phi_d(da).\quad}
> ```
>
> If $`r=d|a|`$ lies between consecutive nonnegative lattice radii $`u\lt v`$, then
>
> ```math
> \Phi_d(r)=(u+v)r-uv
>            =r^2+(r-u)(v-r).
> ```
>
> At a node $`r\in\mathcal R_d`$ the correction is zero. In particular, for $`a\ne0`$ with $`d|a|\in\mathcal R_d`$, the exact energy is $`d`$ times the pointwise current cost:
>
> ```math
> \mathcal F_d(\rho,(a,\ldots,a))=m\rho d^2a^2,
>  \qquad \rho\sum_i\mathop{\mathrm{tr}} A_i^2=m\rho d a^2.
> ```

**Proposition** (Nuclear-norm form) · `prop:nuclear`

> More generally, let $`\mathsf C_1,\ldots,\mathsf C_q`$ be Hermitian Clifford generators, and suppose the constant currents in $`d`$ spatial dimensions are
>
> ```math
> J_i=\rho\sum_{\alpha=1}^q C_{i\alpha}\mathsf C_\alpha,
>  \qquad R=\rho I_m,
> ```
>
> where $`C`$ is a real $`d\times q`$ matrix and the generators are traceless with $`\mathop{\mathrm{tr}}(\mathsf C_\alpha\mathsf C_\beta)=m\delta_{\alpha\beta}`$. Then every feasible state satisfies
>
> ```math
> T(\Gamma)\ge m\rho\left\lVert C\right\rVert_*^2,
> ```
>
> where $`\left\lVert C\right\rVert_*`$ is the sum of singular values. On the present torus, also $`T(\Gamma)\ge m\rho\left\lVert C\right\rVert_*`$.

**Proposition** (Exact capacity criterion beyond the dilute range) · `prop:capacitycriterion`

> For any $`\rho\gt 0`$, equality $`\mathcal E_d(\rho,r)=\rho\Phi_d(r)`$ holds if and only if the two interpolating occupations at the consecutive nodes bracketing $`r`$ fit their capacities. At a node $`r`$, the condition is $`\rho\le c_r`$. If the capacity condition fails, the inequality is strict.

**Proposition** (Translation-invariant dilute minimizers) · `prop:minimizers`

> Assume $`0\lt \rho\le1`$ and $`a\gt 0`$, and put $`r=da`$. If $`u\lt r\lt v`$ are consecutive nonnegative lattice radii, a feasible Fourier-diagonal state is minimizing if and only if:
>
> **1\.** it has no modes outside the radii $`u,v`$;
>
> **2\.** each nonzero block at a nonzero radius is supported in $`\mathop{\mathrm{Ran}}P_+(k)`$;
>
> **3\.** its total normalized traces on the two radii are $`\rho(v-r)/(v-u)`$ and $`\rho(r-u)/(v-u)`$.
>
> At $`r\in\mathcal R_d\setminus\lbrace 0\rbrace`$, only that shell is present, with positive helicity. At $`a=0`$, the unique feasible minimizing state is $`M_0=\rho I_m`$. For $`a\lt 0`$, replace positive by negative helicity and use $`|r|`$. The statement describes Fourier-diagonal minimizers; it does not assert that every minimizer before averaging is translation invariant.

<sub>Also in `clifford_currents/paper.tex`, not listed: 5 lemmas.</sub>

#### `disorder_allocation/paper.tex`

**Theorem** (Exact allocation and three sharp cost regimes) · `thm:allocation`

> For every $`c\gt 0`$, $`\nu\gt 0`$, and $`0\lt \delta\lt 3/4`$:
>
> **(i)** The optimal cost is finite and has the exact formula
>
> ```math
> \boxed{\quad
>  \mathcal C(\delta)=\max_{\lambda\ge0}
>        \left\lbrace \mathbb E\frac{h(\lambda Y)}{Y}-\lambda\delta\right\rbrace .
>  \quad}
> ```
>
> There is a maximizing $`\lambda\gt 0`$ and a measurable choice $`t_\lambda(y)\in\mathop{\mathrm{arg\,min}}\limits_{t\ge0}\lbrace t+\lambda y e(t)\rbrace`$ such that
>
> ```math
> B_\delta(y)=\frac{t_\lambda(y)}y,\qquad
>  \mathbb E e(t_\lambda(Y))=\delta,\qquad
>  0\le B_\delta(y)\le\lambda q_0.
> ```
>
> Thus a bounded deterministic environment-dependent budget is optimal for each fixed positive error target.
>
> **(ii)** If $`0\lt \nu\lt 1`$, set
>
> ```math
> I_\nu=\int_0^\infty h(s)s^{\nu-2}\,\mathrm d s,
>  \qquad A_\nu=a_\nu I_\nu.
> ```
>
> Then $`0\lt I_\nu\lt \infty`$ and
>
> ```math
> \boxed{\quad
>  \mathcal C(\delta)\sim
>  \nu A_\nu^{1/\nu}(1-\nu)^{(1-\nu)/\nu}
>              \delta^{-(1-\nu)/\nu}.
>  \quad}
> ```
>
> **(iii)** At $`\nu=1`$,
>
> ```math
> \boxed{\quad
>  \mathcal C(\delta)\sim\frac{3}{c\sqrt\pi}\log^2(1/\delta).
>  \quad}
> ```
>
> **(iv)** If $`\nu\gt 1`$,
>
> ```math
> \boxed{\quad
>  \mathcal C(\delta)\sim
>  \frac3c\frac{\Gamma((\nu-1)/2)}{\Gamma(\nu/2)}
>                \log(1/\delta).
>  \quad}
> ```
>
> All equivalents are as $`\delta\downarrow0`$. No convexity assumption on $`e`$ is used.

**Theorem** (Exact critical crossover) · `thm:crossover`

> Write $`\mathcal C_{\nu,c}`$ when the parameters of \[eq:Y\] need to be shown explicitly. Fix $`c\gt 0`$, put $`L=\log(1/\delta)`$, and let $`\nu_\delta=1+\eta/L`$, where $`\eta\in\mathbb R`$ is fixed. Then
>
> ```math
> \boxed{\quad
>  \lim_{\delta\downarrow0}
>  \frac{\mathcal C_{\nu_\delta,c}(\delta)}{L^2}
>  =\frac6{c\sqrt\pi}\,
>  \begin{cases}
>   (\eta-1+\mathrm e^{-\eta})/\eta^2,&\eta\ne0,\\[2pt]
>   1/2,&\eta=0.
>  \end{cases}\quad}
> ```
>
> The convergence is uniform for $`\eta`$ in any fixed compact interval. This is a theorem for the exact limiting Gaussian family. It does not add a simultaneous small-disorder limit to \[thm:transfer\].

**Theorem** (Exact fixed-budget averaged error) · `thm:fixed`

> Let $`F(z)=\mathbb E e(zY)`$ be the averaged error when the same normalized budget $`z`$ is used in every environment. Then
>
> ```math
> F(z)\sim K_\nu z^{-\nu}\quad(z\to\infty),\qquad
>  K_\nu=
>  \frac{c^{-\nu}(3/4)^\nu}{\Gamma(\nu/2+1)}\mathbb E D^{2\nu}.
> ```
>
> Consequently the least fixed normalized budget achieving error at most $`\delta`$ is asymptotic to $`(K_\nu/\delta)^{1/\nu}`$.

**Theorem** (Transfer to the actual disordered tree) · `thm:transfer`

> Accept the source interfaces \[eq:inputgamma\]–\[eq:inputrepeated\]. Put
>
> ```math
> \nu=\frac{2\alpha}{\sigma^2},\qquad c=\frac{\sigma}{\sqrt\kappa}.
> ```
>
> For every fixed $`0\lt \delta\lt 3/4`$,
>
> ```math
> \boxed{\quad\lim_{\varepsilon\downarrow0}\varepsilon C_\varepsilon(\delta)
>                  =\mathcal C(\delta).\quad}
> ```
>
> For every fixed $`z\ge0`$,
>
> ```math
> \lim_{\varepsilon\downarrow0}
>    \mathbb E e_\varepsilon(\lfloor z/\varepsilon\rfloor,\omega)=F(z).
> ```
>
> Thus \[thm:allocation, thm:fixed\] give the exact sequential asymptotics: first take the weak-disorder limit at a fixed error target or fixed normalized budget, and then take the target error to zero or the normalized budget to infinity.

**Proposition** (Both extremes receive vanishing budgets) · `prop:policyshape`

> Let $`\mu_4=\mathbb E\max_{0\le i\le3}Z_i`$ and $`a_0=\mu_4/\sqrt{12}`$. For every choice $`t_s\in\mathop{\mathrm{arg\,min}}\limits_{t\ge0}\lbrace t+s e(t)\rbrace`$,
>
> ```math
> \begin{aligned}
> t_s&\sim\frac{a_0^2}{4}s^2\quad(s\downarrow0),
>  & h(s)&=q_0s-\frac{a_0^2}{4}s^2+o(s^2),\\
>  t_s&\sim3\log s\quad(s\to\infty).&&
> \end{aligned}
> ```
>
> Every minimizer is strictly positive for $`s\gt 0`$. Consequently, for any fixed optimal multiplier $`\lambda\gt 0`$,
>
> ```math
> B_\delta(y)\sim\frac{a_0^2\lambda^2}{4}y\quad(y\downarrow0),
>  \qquad
>  B_\delta(y)\sim\frac{3\log(\lambda y)}y\quad(y\to\infty).
> ```
>
> Thus the limiting optimum spends vanishing resources in both the most difficult and the easiest environments, with a positive budget at every positive finite amplitude.

**Corollary** (Finite cost despite infinite uniform-target mean) · `cor:separation`

> For the limiting Gamma environment with $`0\lt \nu\le1`$:
>
> **(i)** Every fixed positive conditional error target $`\delta\lt 3/4`$ requires budget $`e^{-1}(\delta)/Y`$ and therefore has infinite mean.
>
> **(ii)** Every positive averaged error target $`\delta`$ has an optimal deterministic bounded budget and finite mean.
>
> **(iii)** The divergence of the optimal mean as $`\delta\downarrow0`$ is exactly \[eq:subcritical\] or \[eq:critical\].

<sub>Also in `disorder_allocation/paper.tex`, not listed: 1 definition, 6 lemmas, 1 remark.</sub>

### quantum_decorrelation_2026-11-28

**The exact copy cost of erasing quantum correlations — A sharp minimax theorem and the finite-time profile of random recombination** — [`paper.tex`](packages/mathematical-physics/quantum_decorrelation_2026-11-28/paper.tex)

Package notes: [`README.txt`](packages/mathematical-physics/quantum_decorrelation_2026-11-28/README.txt).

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

> Under the dimensional assumptions of Theorem \[thm:minimax\],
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
> For $`2\leq m\leq n`$, the same symmetrized routing channel as in Theorem \[thm:minimax\] attains this bound.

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

> For $`n\ge2`$, take \[eq:rare-bit\] with $`\varepsilon_n=e^{-n^2}`$. The following explicit estimate holds:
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
> For a fixed number $`M`$ of available donors, equal weights uniquely minimize \[eq:weighted-coefficient\].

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

### quantum_recombination_phase_transition

**Two scales of quantum decorrelation — A sharp entanglement threshold, a universal cut-size transition, and the entropy spectrum of weighted recombination** — [`paper.tex`](packages/mathematical-physics/quantum_recombination_phase_transition/paper.tex)

Package notes: [`README.txt`](packages/mathematical-physics/quantum_recombination_phase_transition/README.txt).

Imported inputs, stated below but not proved in the packet: Proposition (Imported weighted-donor identity) `prop:import`.

**Theorem** (Unified asymptotic) · `thm:unified`

> Fix $`\alpha\gt 0`$, let $`\varepsilon_n=e^{-\alpha n^2}`$, and take integer $`t`$ with $`t/n`$ in a fixed compact subset of $`(0,\infty)`$. Then
>
> ```math
> \begin{aligned}
> z&=(1+o(1))\sqrt{\varepsilon_n}\,m^ta^{nt},\\
>  D&=(1+o(1))\varepsilon_n m^ta^{nt/2}
>                  \bigl(2^{n-1}+n e^{tb/2}\bigr),\\
>  \log\frac zD
>  &=\frac{\alpha n^2-nht}{2}
>     -\log\bigl(2^{n-1}+n e^{tb/2}\bigr)+o(1).
> \end{aligned}
> ```
>
> All errors are uniform when $`\alpha`$ and $`t/n`$ range in fixed compact subsets of $`(0,\infty)`$.

**Corollary** (Balanced-cut and one-site-cut regimes) · `cor:phase`

> If $`p`$ is nonuniform, set
>
> ```math
> \alpha_c=\frac{2h\log2}{b}.
> ```
>
> For a uniform law set $`\alpha_c=+\infty`$.
>
> **1\.** If $`0\lt \alpha\lt \alpha_c`$, then uniformly for $`t=\alpha n/h+O(1)`$,
>
> ```math
> \log(z/D)=\frac n2(\alpha n-ht-2\log2)+\log2+o(1).
> ```
>
> The threshold is governed by the exponentially many balanced cuts, with candidate boundary
>
> ```math
> t_B(n)=\frac{\alpha n-2\log2}{h}+\frac{2\log2}{nh}.
> ```
>
> For every fixed $`\delta\gt 0`$, all sufficiently large $`n`$ have GME at every integer $`t\le t_B(n)-\delta/n`$, and biseparability at every integer $`t\ge t_B(n)+\delta/n`$.
>
> **2\.** If $`p`$ is nonuniform and $`\alpha\ge\alpha_c`$, then uniformly for $`t=\alpha n/h+O(1)`$,
>
> ```math
> \log(z/D)=\frac{\alpha n^2-(nh+b)t}{2}-\log n+o(1).
> ```
>
> The threshold is governed by the $`n`$ one-site cuts, with candidate boundary
>
> ```math
> t_E(n)=\frac{\alpha n^2-2\log n}{nh+b}
>  =\frac{\alpha n}{h}-\frac{\alpha b}{h^2}+o(1).
> ```
>
> For every fixed $`\delta\gt 0`$, all sufficiently large $`n`$ have GME at every integer $`t\le t_E(n)-\delta/n`$, and biseparability at every integer $`t\ge t_E(n)+\delta/n`$.
>
> The candidate boundaries are real numbers used to locate integer rounds; no noninteger tensor power channel is asserted. In particular the first biseparable round is $`t_B(n)+O(1)`$ or $`t_E(n)+O(1)`$, respectively.

**Proposition** (Logistic profile for the cut-size contributions)

> Suppose $`p`$ is nonuniform. Normalize the summands of $`D`$ to a probability law on $`\lbrace 1,\ldots,n-1\rbrace`$:
>
> ```math
> \nu_{n,t}(k)=\frac{\binom nk\sqrt{d_kd_{n-k}}}{2D}.
> ```
>
> Let $`\beta_n`$ be the law of a Binomial$`(n,1/2)`$ variable conditioned to lie in $`\lbrace 1,\ldots,n-1\rbrace`$, and set
>
> ```math
> u_{n,t}=\frac{tb}2-n\log2+\log(2n),\qquad
>  \ell(u)=\frac{e^u}{1+e^u}.
> ```
>
> In the regime of Theorem \[thm:unified\],
>
> ```math
> \left\|\nu_{n,t}-\left[(1-\ell(u_{n,t}))\beta_n
>   +\ell(u_{n,t})\frac{\delta_1+\delta_{n-1}}2\right]\right\|_{\rm TV}
>  \longrightarrow0.
> ```
>
> Thus the cut-size phase change has width $`O(1)`$ in integer rounds and is centered at
>
> ```math
> \frac{2}{b}\bigl(n\log2-\log(2n)\bigr).
> ```
>
> If $`u_{n,t}`$ converges to $`u`$ along an integer sequence, the limiting branch weight is $`\ell(u)`$; the formula with $`u_{n,t}`$ itself requires no convergence or noninteger time convention.

**Theorem** (Gaussian cutoff at Shannon entropy) · `thm:clt`

> Suppose $`p`$ is nonuniform, equivalently $`V\gt 0`$. If integers $`t=t_n`$ satisfy
>
> ```math
> t=\frac{L}{H}+z\sqrt{\frac{VL}{H^3}}+o(\sqrt L)
> ```
>
> for a fixed real $`z`$, then $`\eta_n(t)\to\Phi(-z)`$, where $`\Phi`$ is the standard normal distribution function. Integer rounding by a bounded amount has no effect.
>
> More explicitly, let $`M_3=\mathbb E|Y-H|^3`$, and let $`C_{\rm BE}`$ be any valid absolute constant in the iid Berry–Esseen theorem. For every $`n\ge2,t\ge1`$,
>
> ```math
> \left|\eta_n(t)-\Phi\left(\frac{L-tH}{\sqrt{tV}}\right)\right|
>  \le\frac1{n-1}+
>  \frac1{\sqrt t}\left(\sqrt{\frac2{\pi V}}+
>        \frac{3C_{\rm BE}M_3}{V^{3/2}}\right).
> ```

**Theorem** (Full logarithmic tail exponents) · `thm:LD`

> Let $`t_n`$ be integers with $`t_n/\log n\to c\in(0,\infty)`$. For every full-support $`p`$ with at least two entries,
>
> ```math
> \begin{aligned}
> -\frac{\log\eta_n(t_n)}{\log n}&\longrightarrow I_+(c)
>    :=\max_{0\le s\le1}\left\lbrace -s-c\log\sum_i p_i^{1+s}\right\rbrace ,\\
>  -\frac{\log(1-\eta_n(t_n))}{\log n}&\longrightarrow I_-(c)
>    :=\max_{0\le s\le1}\left\lbrace s-c\log\sum_i p_i^{1-s}\right\rbrace .
> \end{aligned}
> ```
>
> In particular, $`I_+(c)=0`$ for $`c\le1/H`$ and $`I_-(c)=0`$ for $`c\ge1/H`$.

**Theorem** (Escort thresholds and Gaussian endpoint windows)

> For $`a\in\lbrace 0,1,2\rbrace`$ define
>
> ```math
> q_a(i)=\frac{p_i^a}{Z_a},\qquad
>  h_a=\sum_iq_a(i)(-\log p_i),\qquad
>  v_a=\mathop{\mathrm{Var}}_{q_a}(-\log p_i).
> ```
>
> If $`p`$ is nonuniform, then $`h_2\lt H=h_1\lt h_0`$ and all three variances are positive. The rate functions in Theorem \[thm:LD\] have the following three-branch descriptions:
>
> ```math
> I_+(c)=
>  \begin{cases}
>  0,&c\le1/H,\\
>  -s-c\log Z_{1+s},\quad h_{1+s}=1/c,
>       &1/H\lt c\lt 1/h_2,\\
>  c(-\log Z_2)-1,&c\ge1/h_2,
>  \end{cases}
> ```
>
> where the middle branch has a unique $`s\in(0,1)`$, and
>
> ```math
> I_-(c)=
>  \begin{cases}
>  1-c\log r,&c\le1/h_0,\\
>  s-c\log Z_{1-s},\quad h_{1-s}=1/c,
>       &1/h_0\lt c\lt 1/H,\\
>  0,&c\ge1/H.
>  \end{cases}
> ```
>
> There are also exact leading constants and endpoint crossover profiles. For integers $`t_n`$ with $`t_n/\log n\to c`$,
>
> ```math
> \begin{aligned}
> \eta_n(t_n)&\sim \frac n2 Z_2^{t_n},&&c\gt 1/h_2,\\
>  1-\eta_n(t_n)&\sim \frac{r^{t_n}}n,&&0\lt c\lt 1/h_0.
> \end{aligned}
> ```
>
> For every fixed real $`z`$, the sharper integer scalings give
>
> ```math
> \begin{aligned}
> t_n&=\frac L{h_2}+z\sqrt{\frac{v_2L}{h_2^3}}+o(\sqrt L)
>  &&\Longrightarrow&
>  \frac{\eta_n(t_n)}{(n/2)Z_2^{t_n}}&\longrightarrow\Phi(z),
>  \\
>  t_n&=\frac L{h_0}+z\sqrt{\frac{v_0L}{h_0^3}}+o(\sqrt L)
>  &&\Longrightarrow&
>  \frac{1-\eta_n(t_n)}{r^{t_n}/n}&\longrightarrow\Phi(-z).
> \end{aligned}
> ```
>
> In particular the leading constants at $`t=L/h_2+o(\sqrt L)`$ and $`t=L/h_0+o(\sqrt L)`$ are, respectively, $`nZ_2^t/4`$ and $`r^t/(2n)`$.

**Proposition** (A common classical witness for all polynomial tails) · `prop:classicalwitness`

> For $`n\ge2`$, let
>
> ```math
> \rho_{n,\varepsilon}
>   =(1-\varepsilon)|0^n\rangle\langle0^n|
>     +\varepsilon|1^n\rangle\langle1^n|,\qquad0\lt \varepsilon\lt 1.
> ```
>
> For any random partition routing with expected block count $`K`$, its output $`\sigma`$ satisfies
>
> ```math
> 0\le\frac{n-K}{n-1}
>        -\frac{\mathop{\mathrm{TC}}(\sigma)}{\mathop{\mathrm{TC}}(\rho_{n,\varepsilon})}
>  \le \frac{n(1+n\log2)}{(n-1)\log(1/\varepsilon)}.
> ```
>
> Consequently $`\varepsilon_n=\exp(-e^n)`$ gives one sequence of classical binary states attaining all the preceding fixed-$`c`$ polynomial tail exponents and cutoff profiles, with error $`O(ne^{-n})`$ uniformly in $`t`$.

**Theorem** (Uniform approximation by the pure rare-GHZ family) · `thm:samefamily`

> Fix $`\alpha\gt 0`$, $`\varepsilon_n=e^{-\alpha n^2}`$, and $`\rho_n=|\psi_n\rangle\langle\psi_n|`$ from \[eq:rareGHZ\]. Assuming Proposition \[prop:import\], for every finite donor law $`w`$,
>
> ```math
> 0\le\eta_n(w)-\frac{\mathop{\mathrm{TC}}(\mathcal R_w\rho_n)}{\mathop{\mathrm{TC}}(\rho_n)}
>  \le\frac1n+\frac{1+n\log2}{\alpha n(n-1)}.
> ```
>
> This holds uniformly in $`w`$, hence simultaneously at all integer times for every fixed donor law $`p`$. In particular, the same pure-GHZ sequence has the Gaussian relative-correlation profile \[eq:introclt\] and the GME thresholds in Corollary \[cor:phase\].

**Corollary** (Exponential relative decorrelation before GME loss) · `cor:separation`

> Write $`Z_2=\sum_i p_i^2`$ and $`H_2(p)=-\log Z_2`$. For every fixed $`c\gt 0`$ and integers $`t_n=cn+O(1)`$,
>
> ```math
> \eta_n(p^{\otimes t_n})=(1+o(1))\frac n2 Z_2^{t_n}
>  =\exp[-cH_2(p)n+O(\log n)].
> ```
>
> If $`c\lt \alpha/H_\infty(p)`$, then the outputs of \[eq:rareGHZ\] are still GME for all sufficiently large $`n`$. Consequently a single pure input family can remain genuinely entangled after every state's retained fraction of total correlation has become exponentially small in $`n`$.

Stated in the paper but not proved there:

**Proposition** (Imported weighted-donor identity) · `prop:import`

> Assume the weighted-donor theorem of the ProveIt packet \[ProveIt\]. If every local dimension is at least two, then
>
> ```math
> \eta_n(w):=\sup_{\rho:\mathop{\mathrm{TC}}(\rho)\gt 0}
>  \frac{\mathop{\mathrm{TC}}(\mathcal R_w\rho)}{\mathop{\mathrm{TC}}(\rho)}
>  =\frac{n-\kappa_n(w)}{n-1},\qquad
>  \kappa_n(w)=\sum_j[1-(1-w_j)^n].
> ```
>
> The supremum is unchanged on restricting to classical diagonal binary states.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `paper.tex`, not listed: 4 lemmas, 1 remark.</sub>

### rational_product_ground_states

**Undecidable rational product ground states on planar subcubic quantum systems — Fixed seven-dimensional sites, a finite projector alphabet, and exact local–global separation** — [`paper.tex`](packages/mathematical-physics/rational_product_ground_states/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/rational_product_ground_states/README.md).

**Theorem** (Planar rational product-SAT universality) · `main`

> There is an absolute finite set $`\mathcal P\subseteq\mathbb Q^{49\times49}`$ of real symmetric orthogonal projectors and a polynomial-time construction that maps any integer polynomial $`f\in\mathbb Z[X_1,\ldots,X_m]`$ (in sparse binary encoding, or given by an arithmetic circuit) to an instance $`H_f`$ with $`d=7`$, satisfying:
>
> **(i)** The underlying graph is planar, simple, bipartite, and has maximum degree at most three. Each edge projector belongs to $`\mathcal P`$; its rational coefficients have absolute bounded bit length.
>
> **(ii)** $`H_f`$ has a rational product ground state if and only if $`f`$ has a rational zero. The same equivalence holds for rational product rays. A rational zero can be decoded effectively from any rational product witness, and a witness can be constructed effectively from any rational zero.
>
> **(iii)** An explicit normalized product ground state over $`\mathbb Q(\sqrt2)`$ is known for every output, even when $`f`$ has no rational zero. Its coordinates can be made rational on all sites except two adjacent sites. Moreover a rational pure density operator of zero energy has an explicit tensor description, entangled on at most this one edge.
>
> **(iv)** The projective bilinear constraint system has a solution over every $`\mathbb Q_p`$, with all site representatives in $`\mathbb Z_p^7`$ and first coordinate one. Its integral equations thus have solutions modulo every positive integer with first coordinates one. The projectors themselves need not be integral at a prime.
>
> **(v)** For every $`\eta\gt 0`$, a normalized rational product state of energy less than $`\eta`$ can be constructed effectively. It satisfies every edge except possibly the distinguished scale edge exactly.
>
> The construction uses $`O(s^2)`$ sites and edges for an arithmetic circuit of size $`s`$ after compiling coefficients to $`0,1`$ and the operations $`+, -,\times`$. It is independent of the heights of actual rational solutions.

**Corollary** (Computability separation) · `undec`

> Assume the negative solution and Turing-degree assertion for $`\mathrm{H10}(\mathbb Q)`$ in OpenAI family 004 \[h10\]. On the promised outputs of Theorem \[main\], exact rational product ground-state existence is undecidable. The set of positive instances indexed by the compiler's input codes has Turing degree $`0'`$. Even on this family, no total computable function of the number of sites bounds the minimum coordinate height of a rational normalized product ground state when one exists. The analogous rational-product-ray height bound also fails.

**Proposition** (A known rational ground-state density operator) · `entangled`

> Every output admits an explicit rational rank-one density operator, with its pure state separable across all sites except for the two scale sites; its Schmidt rank on that pair is two.

**Corollary** (One-layer rational orthogonal preparation) · `prepare`

> On the same promise, it is undecidable whether a tensor product of rational orthogonal single-site gates can prepare a zero-energy state from $`e_0^{\otimes |V|}`$. Such preparations achieve arbitrarily small energy on every instance. An exact product preparation using $`\mathbb Q(\sqrt2)`$ entries is always known.

**Corollary** (Nonattainment of rational separable optimization) · `nonattain`

> Let $`\mathcal C_{\mathbb Q}`$ be the set of finite convex combinations, with rational weights, of pure states of normalized rational product vectors. Every $`H_f`$ has
>
> ```math
> \inf_{\rho\in\mathcal C_{\mathbb Q}}\mathop{\mathrm{Tr}}(H_f\rho)=0.
> ```
>
> Deciding whether the infimum is attained is undecidable. The real separable optimization problem always attains zero, and an explicit rational (not necessarily separable) pure ground-state density operator is known.

<sub>Also in `paper.tex`, not listed: 3 lemmas.</sub>

### schur_photon_complexity

**Symmetry, entanglement depth, and the cost of a photon coincidence** — [`main.tex`](packages/mathematical-physics/schur_photon_complexity/main.tex)

Package notes: [`README.md`](packages/mathematical-physics/schur_photon_complexity/README.md).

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

> Let $`k=\kappa(\rho)`$, or take the guaranteed order in Corollary \[cor:order\]. For sufficiently large $`k`$, the permanent bound formalized in Anthropic's repository \[anth\] gives
>
> ```math
> s\ \ge\ \exp\!\left(\Omega\big((\log k)^{4/3}\big)\right).
> ```
>
> Using the quantitative theorem of OpenAI's November 24 manuscript \[oai\] gives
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
> per probability suffices when $`S`$ is chosen as in Corollary \[cor:order\]. Thus $`O(k\log(2n))`$ fractional bits of oracle precision suffice.

**Theorem** (Finding the subset from the same detector event) · `thm:selection`

> Suppose $`k\le\lceil n/\min(d,b)\rceil`$ and $`\rho`$ is any fixed $`b`$\-producible state on $`(\mathbb C^d)^{\otimes n}`$. There is a deterministic procedure to recover the permanent of any given $`k\times k`$ zero–one matrix using $`O(n^4)`$ evaluations of the same collision event at lossless interferometers. It requires $`O(n\log(2n))`$ fractional bits of accuracy per evaluation. The input to the procedure is $`n,k`$ and the matrix. The internal density matrix and a list of suitable slots are both unnecessary.

<sub>Also in `main.tex`, not listed: 1 lemma.</sub>

### three_layers_and_unit_circle

**The support of depth-three linear optics** — [`three_layers/three_layers.tex`](packages/mathematical-physics/three_layers_and_unit_circle/three_layers/three_layers.tex)

**Simultaneous generators on the rational unit circle** — [`unit_circle/unit_circle.tex`](packages/mathematical-physics/three_layers_and_unit_circle/unit_circle/unit_circle.tex)

Package notes: [`README.md`](packages/mathematical-physics/three_layers_and_unit_circle/README.md).

#### `three_layers/three_layers.tex`

**Theorem** · `th:main`

> For depth-three real linear-optical circuits with collision-free input, deciding whether a specified collision-free output is suppressed is $`\mathsf{C}_{=}\mathsf P`$\-complete under polynomial-time many-one reductions when the gate alphabet consists of
>
> ```math
> \mathsf H=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}
> ```
>
> and bypass wires. Hardness already holds with at most four modes per input photon. A polynomial-time classical generator of the correct support for this family implies $`\mathsf{PH}=\Sigma_2^{\mathsf P}`$.

**Theorem** · `th:algebra`

> Assume the real-field permanent circuit bound in *VP*$`\ne`$ VNP over every field \[anthropic\]. There is an explicit sequence of fixed depth-three architectures, with $`N=12m^2-9m`$ photons and $`O(N)`$ modes, for which any real division-free arithmetic circuit computing the designated probability exactly for every permitted tuning has size $`N^{\Omega((\log N)^{1/3})}`$. The circuit may use arbitrary real constants and receives the entries of all the optical gates. Only $`m^2`$ middle-layer gates vary. They may each be restricted to any open interval of tunings about its designated zero-amplitude setting.

*Proof uses an imported input. Assumes real-field permanent circuit bound (Anthropic VP vs VNP); proof in arithmetic lower bound section.*

**Theorem** · `th:complexprojection`

> For this family, assume the respective permanent lower bounds in \[anthropic,oai-border\]. A division-free arithmetic circuit over $`\mathbb C`$ computing $`\mathcal P_m`$ on the physical gate settings requires $`N^{\Omega((\log N)^{1/3})}`$ gates. A determinant with complex affine-linear entries in the supplied coordinates computing $`\mathcal P_m`$ requires order $`\Omega(N^{3/2})`$. The circuit bound also holds for the Laurent-series approximation model described below. The determinant bound holds even for a sequence of determinants of fixed order converging pointwise at every physical setting.

<sub>Also in `three_layers/three_layers.tex`, not listed: 1 lemma.</sub>

#### `unit_circle/unit_circle.tex`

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

### turing_complete_bosonic_thermodynamics_2026-11-30

**Turing-complete thermodynamics in fixed-degree bosonic systems — A realization theorem from single-fold Diophantine representations** — [`paper.tex`](packages/mathematical-physics/turing_complete_bosonic_thermodynamics_2026-11-30/paper.tex)

Package notes: [`README.md`](packages/mathematical-physics/turing_complete_bosonic_thermodynamics_2026-11-30/README.md).

**Theorem** (Uniform realization of c.e. degrees) · `thm:main`

> Assume Accepted Input \[input:sf\]. There exist a fixed integer $`R\ge1`$ and a computable sequence of integer polynomials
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
> \#\lbrace \lambda(H_a)\le L\rbrace
>  \le 1+\lfloor L\rfloor+
>  \binom{\lfloor L/(2R)\rfloor+R}{R}\qquad(L\ge0).
> ```
>
> The bound is independent of $`a`$.
>
> **(iii)** The partition function $`Z_a(\beta)=\mathop{\mathrm{Tr}}(e^{-\beta H_a})`$ is finite for every real $`\beta\gt 0`$ and extends holomorphically to $`\Re\beta\gt 0`$. For every *computable* real $`\beta\gt 0`$,
>
> ```math
> Z_a(\beta)\equiv_{\mathrm T} W_a.
> ```
>
> The same degree is realized by the free energy $`-\beta^{-1}\log Z_a(\beta)`$, the thermal probability of the vacuum, and the thermal probability that one designated oscillator mode is empty.
>
> **(iv)** For every computable real time $`t`$, the map $`\psi\mapsto e^{-itH_a}\psi`$ is computable on computable $`\ell^2`$ vectors, uniformly in $`a`$. The same holds for the unnormalized heat action $`\psi\mapsto e^{-\beta H_a}\psi`$ for computable $`\beta\gt 0`$.
>
> The polynomials have degree at most ten when expressed as operator words in the usual creation and annihilation operators.

*Proof uses an imported input. Assumes accepted single-fold representation theorem (input:sf); proofs in core and consequences sections.*

**Theorem** · `thm:regularize`

> For every computable $`\varepsilon\gt 0`$, the partition function of
>
> ```math
> H_{a,\varepsilon}=H_a+\varepsilon\mathcal N
> ```
>
> is computable, uniformly in $`a,\varepsilon`$ and computable $`\beta\gt 0`$. For every real $`\varepsilon\ge0`$, the vacuum remains the unique ground state and the gap is at least one. At fixed $`\beta\gt 0`$,
>
> ```math
> Z_{a,\varepsilon}(\beta)\uparrow Z_a(\beta)
>                               \quad(\varepsilon\downarrow0).
> ```
>
> If $`W_a`$ is undecidable, this convergence has no computable modulus along $`\varepsilon=2^{-j}`$ at any computable $`\beta\gt 0`$.

**Corollary** · `cor:arithmetic`

> There is a fixed finite $`R`$ and a computable family $`h_a\in\mathbb Z[X_1,\ldots,X_R]`$ of degree at most five such that $`h_a\ge0`$ on $`\mathbb N^R`$, its only zero is the known origin, every sublevel set is finite, and the function
>
> ```math
> L\longmapsto\#\lbrace \mathbf n\in\mathbb N^R:h_a(\mathbf n)\le L\rbrace ,
>                                 \qquad L\in\mathbb N,
> ```
>
> has Turing degree exactly $`W_a`$. The uniform polynomial bound \[eq:count-bound\] applies to its values.

**Theorem** · `thm:robust`

> The number of modes is fixed and $`\deg d_m\le5`$. Every $`D_m`$ is nonnegative, essentially self-adjoint on finite-support vectors, has compact resolvent and a unique ground state, and has gap at least one. Its ground energy is $`0`$ if $`m\in K`$ and $`1`$ otherwise.
>
> For every bounded self-adjoint $`V_m`$ with $`\lVert V_m\rVert\le1/8`$, $`G_m=D_m+V_m`$ has compact resolvent, a unique ground state and gap at least $`3/4`$. Moreover,
>
> ```math
> \begin{array}{c|c|c}
>  & \lambda_0(G_m) & \mathop{\mathrm{Tr}}(e^{-2G_m})\\ \hline
> m\in K & [-1/8,1/8] & \gt 3/4\\
> m\notin K & [7/8,9/8] & \lt 1/4 .
> \end{array}
> ```
>
> For any computably specified such perturbation family, an algorithm approximating this heat trace with absolute error at most $`1/8`$ for all $`m`$ would decide $`K`$.

<sub>Also in `paper.tex`, not listed: 1 accepted input, 3 lemmas, 1 remark.</sub>

## Functional analysis

### numerical_range_trace_measures_2026-12-01

**Hilbert–Schmidt perturbation bounds and numerical-range trace measures — One constant at every order, and even-order trace formulas for arbitrary bounded nonnormal operators** — [`paper.tex`](packages/functional-analysis/numerical_range_trace_measures_2026-12-01/paper.tex)

Package notes: [`README.md`](packages/functional-analysis/numerical_range_trace_measures_2026-12-01/README.md).

**Theorem** (All-order Hilbert–Schmidt directions) · `thm:headline-derivative`

> Let $`A,E_1,\ldots,E_k\in M_n(\mathbb C)`$, $`k\ge1`$, and let $`f`$ be holomorphic near $`W(A)`$. Put $`p_k=2`$ for odd $`k`$ and $`p_k=\infty`$ for even $`k`$, where $`\|\cdot\|_2=\|\cdot\|_{\mathrm{HS}}`$ and $`\|\cdot\|_\infty=\|\cdot\|`$. Then
>
> ```math
> \|D^k f(A)[E_1,\ldots,E_k]\|_{p_k}
>  \le\mathsf C\max_{W(A)}|f^{(k)}|\prod_{j=1}^k\|E_j\|_{\mathrm{HS}}.
> ```
>
> In particular the operator-norm estimate holds at every order. If $`f`$ is holomorphic near $`K=\mathop{\mathrm{conv}}(W(A)\cup W(A+E))`$, then
>
> ```math
> \|\mathcal R_k(f;A,E)\|_{p_k}
>  \le\frac{\mathsf C}{k!}\max_K|f^{(k)}|\,\|E\|_{\mathrm{HS}}^{k}.
> ```

**Theorem** (Even-order boundary trace measures) · `thm:headline-measure`

> Let $`A\in\mathcal B(\mathcal H)`$ on a nonzero complex Hilbert space, let $`E\in\mathcal S_2`$, and set $`B=A+E`$ and
>
> ```math
> K=\overline{\mathop{\mathrm{conv}}(W(A)\cup W(B))}.
> ```
>
> For every even integer $`k\ge2`$ there is a finite complex Borel measure $`\mu_k`$, depending only on $`A,E,k`$, such that
>
> ```math
> \begin{aligned}
> \mathop{\mathrm{supp}}\mu_k&\subseteq\partial K,\\
>  \|\mu_k\|_{\mathrm{TV}}&\le\frac{\mathsf C}{k!}\|E\|_{\mathrm{HS}}^{k},
>        \\
>  \mathop{\mathrm{Tr}}\mathcal R_k(f;A,E)&=\int_{\partial K} f^{(k)}(z)\,\mathrm d\mu_k(z)
> \end{aligned}
> ```
>
> for every $`f`$ holomorphic on a neighborhood of $`K`$. The combined remainder in \[eq:remainder\] is trace class, even when its individual summands are not. Its measure has total mass
>
> ```math
> \mu_k(\partial K)=\frac{\mathop{\mathrm{Tr}}(E^k)}{k!}.
> ```
>
> In particular,
>
> ```math
> |\mathop{\mathrm{Tr}}\mathcal R_k(f;A,E)|
>  \le\frac{\mathsf C}{k!}\|E\|_{\mathrm{HS}}^{k}\max_K|f^{(k)}|.
> ```

**Theorem** (A global relative determinant bound) · `thm:headline-det`

> Let $`A,B=A+E\in M_n(\mathbb C)`$, let $`k\ge2`$ be even, and let $`K=\mathop{\mathrm{conv}}(W(A)\cup W(B))`$. For $`w\notin K`$ put
>
> ```math
> T(w)=E(wI-A)^{-1},\qquad
>  \Delta_k(w)=\det(I-T(w))
>      \exp\left(\sum_{j=1}^{k-1}\frac{\mathop{\mathrm{Tr}}(T(w)^j)}{j}\right).
> ```
>
> There is a unique holomorphic logarithm $`L_k`$ of $`\Delta_k`$ on $`\mathbb C\setminus K`$ that tends to zero at infinity. It satisfies
>
> ```math
> \begin{aligned}
> L_k(w)&=-(k-1)!\int_{\partial K}\frac{\,\mathrm d\mu_k(z)}{(w-z)^k},
>           \\
>  |L_k(w)|&\le\frac{\mathsf C}{k}
>        \left(\frac{\|E\|_{\mathrm{HS}}}{\mathop{\mathrm{dist}}(w,K)}\right)^k.
> \end{aligned}
> ```
>
> Here $`\mu_k`$ can be any measure from Theorem \[thm:headline-measure\]. No condition $`\|T(w)\|\lt 1`$ is required in the conclusion.

**Theorem** (Rectangular chain estimate) · `thm:chain`

> For every $`k\ge1`$, every set of matrices $`A_j`$ and compatible rectangular directions $`E_j`$ in \[eq:ordered\], and every $`f`$ holomorphic near $`K=\mathop{\mathrm{conv}}\bigcup_jW(A_j)`$,
>
> ```math
> \|\mathcal M_k(f;A_0,\ldots,A_k)[E_1,\ldots,E_k]\|_{p_k}
>  \le\frac{\mathsf C}{k!}\max_K|f^{(k)}|
>                         \prod_{j=1}^k\|E_j\|_{\mathrm{HS}}.
> ```
>
> Here $`p_k=2`$ when $`k`$ is odd and $`p_k=\infty`$ when $`k`$ is even.

**Corollary** (Upper triangular block systems) · `cor:blocks`

> Let $`\mathbb A`$ be the block upper bidiagonal matrix with diagonal blocks $`A_0,\ldots,A_k`$ and superdiagonal blocks $`E_1,\ldots,E_k`$. Then the $`(0,k)`$ block of $`f(\mathbb A)`$ is the ordered chain in \[eq:ordered\], and satisfies \[eq:chain-bound\].

**Theorem** (Mixed even trace derivatives) · `thm:trace-derivative`

> For every even $`k\ge2`$ and $`f`$ holomorphic near $`W(A)`$,
>
> ```math
> |\mathop{\mathrm{Tr}}(D^kf(A)[E_1,\ldots,E_k])|
>  \le\mathsf C\max_{W(A)}|f^{(k)}|\prod_{j=1}^k\|E_j\|_{\mathrm{HS}}.
> ```

**Corollary** (Finite trace remainders) · `cor:finite-remainder`

> For even $`k\ge2`$, the bound \[eq:trace-bound\] holds for all finite matrices $`A,E`$.

**Proposition** (The trace estimate in arbitrary dimension) · `prop:infinite-trace`

> For every even $`k\ge2`$, \[eq:trace-bound\] holds for bounded $`A`$ on any complex Hilbert space and $`E\in\mathcal S_2`$.

**Proposition** (An explicit lower bound) · `prop:lower`

> Under the normalization
>
> ```math
> |\mathop{\mathrm{Tr}}\mathcal R_2(f;A,E)|\le c\,\|E\|_{\mathrm{HS}}^2\max_K|f''|,
> ```
>
> any constant valid for all finite complex matrices and all admissible $`f`$ must satisfy $`c\ge1/\sqrt2`$. With the accepted input, Theorem \[thm:headline-measure\] gives $`c\le1`$. Thus the proved interval for the best constant is
>
> ```math
> \frac1{\sqrt2}\le c_{\rm best}\le1.
> ```

**Proposition** (A nilpotent obstruction) · `prop:spectral-obstruction`

> In Theorem \[thm:headline-measure\], one cannot in general replace the numerical-range hull by the union, or even the convex hull, of the two endpoint spectra.

<sub>Also in `paper.tex`, not listed: 1 definition, 6 lemmas, 1 remark.</sub>

## Differential geometry

### torus_nesting_research

**Nested optimal shapes on the cubic three-torus** — [`torus_nesting.tex`](packages/differential-geometry/torus_nesting_research/torus_nesting.tex)

Package notes: [`README.txt`](packages/differential-geometry/torus_nesting_research/README.txt).

Imported inputs, stated below but not proved in the packet: Theorem (Accepted repository input) `thm:input`.

**Theorem** (Exact defect below half volume) · `thm:defect`

> For $`0\lt a\lt b\le1/2`$, and for each permitted choice of minimizing types at $`a,b`$, the defect is given by the following formulas. Same-type pairs have defect zero. For the mixed pairs,
>
> ```math
> \begin{aligned}
> D_{BT}(a,b)&=\frac{4\pi}{3}
> \left(r(a)^2-R(b)^2\right)_+^{3/2},\\
> D_{BS}(a,b)&=
> \begin{cases}
> 0,&b\ge2r(a),\\
> a-\pi r(a)^2b+\pi b^3/12,&b\lt 2r(a),
> \end{cases}\\
> D_{TS}(a,b)&=
> \begin{cases}
> 0,&b\ge2R(a),\\
> 2R(a)^2\arccos\!\dfrac{b}{2R(a)}
> -b\sqrt{R(a)^2-b^2/4},&b\lt 2R(a).
> \end{cases}
> \end{aligned}
> ```
>
> The all-minimizer defect $`D(a,b)`$ is the minimum over every allowed type choice, including both choices at a transition.

**Proposition** (Fixed-volume quadratic stability) · `prop:stability`

> For each fixed $`0\lt v\lt 1`$ there is a constant $`c_v\gt 0`$ such that
>
> ```math
> P(E)-I(v)\ge c_v d_v(E)^2
> ```
>
> for every finite-perimeter set of volume $`v`$. Both minimizing classes are included at a transition.

**Theorem** (Quadratic cost of incompatible nesting) · `thm:penalty`

> For $`E\subset F`$, $`|E|=a`$, $`|F|=b`$, and $`\lambda,\mu\gt 0`$,
>
> ```math
> \begin{aligned}
> &\lambda P(E)+\mu P(F)-\lambda I(a)-\mu I(b)\\
> &\hspace{8mm}\ge
> \frac{4\lambda\mu c_ac_b}{\lambda c_a+\mu c_b}\,D(a,b)^2.
> \end{aligned}
> ```
>
> The constrained minimum is attained and equals the separate-profile bound if and only if $`D(a,b)=0`$.

**Theorem** (Exact collective phase selection) · `thm:phase-selection`

> Fix $`v_*\in\lbrace \alpha,\beta\rbrace`$. Let $`(f_-,f_+)=(f_B,f_T)`$ when $`v_*=\alpha`$, and $`(f_-,f_+)=(f_T,f_S)`$ when $`v_*=\beta`$. There exists $`\eta\gt 0`$ such that, for every $`m\geq1`$, every positive weight vector $`\mathbf w`$, and every nondecreasing volume list satisfying $`|v_i-v_*|\lt \eta`$,
>
> ```math
> \boxed{\quad
>  \mathcal N_{\mathbf w}(\mathbf v)
>  =\min\left\lbrace \sum_iw_if_-(v_i),\ \sum_iw_if_+(v_i)\right\rbrace .
>  \quad}
> ```
>
> The neighborhood radius can be chosen independently of $`m`$ and $`\mathbf w`$. Every minimizing stack consists of translates of shapes from one common branch. Common centers always give an attaining stack, although other nested placements may also attain the minimum.

**Corollary** (First-order coupling penalty) · `cor:sharp-phase-slope`

> Fix a finite nondecreasing real list $`(a_i)`$ and positive weights $`(w_i)`$, and put $`v_i=v_*+t a_i`$ for $`t\gt 0`$. As $`t\downarrow0`$,
>
> ```math
> \begin{aligned}
> \mathcal N_{\mathbf w}(\mathbf v)-\sum_iw_iI(v_i)
>  ={}&t\,\kappa_*\min\left\lbrace
>        \sum_{a_i\gt 0}w_i a_i,
>        \sum_{a_i\lt 0}w_i(-a_i)\right\rbrace +O(t^2),\\
>  &\kappa_*=\begin{cases}
>   3/2,&v_*=4\pi/81,\\
>   \pi,&v_*=1/\pi.
>  \end{cases}
> \end{aligned}
> ```
>
> The constants in the remainder may depend on the fixed list and weights.

**Corollary** (Explicit transition coefficients) · `cor:slopes`

> As $`\varepsilon\downarrow0`$,
>
> ```math
> \mathcal N_{\mathbf w}(\mathbf v)-\sum_iw_iI(v_i)
> =\begin{cases}
> \dfrac32\min(A,B)\,\varepsilon+O(\varepsilon^2),&v_*=\alpha,\\[2mm]
> \pi\min(A,B)\,\varepsilon+O(\varepsilon^2),&v_*=\beta.
> \end{cases}
> ```
>
> The implicit constants may depend on the fixed weights and offsets.

**Corollary** (Symmetric pairs select tubes at both transitions)

> For all sufficiently small $`\varepsilon\gt 0`$, two levels with weights $`w_1=w_2=1`$ at $`v_*\pm\varepsilon`$ both select the tube branch, for either $`v_*\in\lbrace \alpha,\beta\rbrace`$. Their exact total minimum is
>
> ```math
> 2\sqrt\pi\bigl(\sqrt{v_*-\varepsilon}
>                   +\sqrt{v_*+\varepsilon}\bigr).
> ```
>
> At the tube–slab transition the exact excess over separate optimization is $`2(\sqrt{1+\pi\varepsilon}-1)`$.

**Theorem** (Sharp volume cutoff) · `thm:spectral`

> For every $`1\lt p\lt \infty`$ and $`0\lt V\lt 1`$, both minima are attained and
>
> ```math
> \Lambda_p(V)=\lambda_{I,p}(V)
> \quad\Longleftrightarrow\quad 0\lt V\le\alpha=\frac{4\pi}{81}.
> ```
>
> In the equality range their common value is
>
> ```math
> \lambda_{1,p}(B_1)\left(\frac{4\pi}{3V}\right)^{p/3},
> ```
>
> where $`\lambda_{1,p}(B_1)`$ is the first Dirichlet $`p`$\-eigenvalue of the unit Euclidean three-ball. In particular,
>
> ```math
> \Lambda_2(V)=\pi^2\left(\frac{4\pi}{3V}\right)^{2/3}
> \qquad(0\lt V\le\alpha).
> ```
>
> For each fixed $`\alpha\lt V\lt 1`$, the gap $`\Lambda_p(V)-\lambda_{I,p}(V)`$ is strictly positive.

*Proof uses an imported input. Proved using accepted OpenAI isoperimetric classification of the cubic torus (thm:input); ends "completes the proof".*

**Proposition** (Exact BV endpoint at every volume) · `prop:BV`

> With total variation in place of the Sobolev energy,
>
> ```math
> \inf_{\substack{u\in BV(\mathbb T^3)\setminus\lbrace 0\rbrace \\|\lbrace u\ne0\rbrace |\le V}}
> \frac{|Du|(\mathbb T^3)}{\int_\mathbb T^3|u|}
> =\frac{I(V)}V\qquad(0\lt V\lt 1).
> ```

Stated in the paper but not proved there:

**Theorem** (Accepted repository input) · `thm:input`

> For $`0\lt v\lt 1`$, set $`z=\min(v,1-v)`$. The isoperimetric profile of $`\mathbb T^3`$ is
>
> ```math
> I(v)=\min\lbrace f_B(z),f_T(z),2\rbrace .
> ```
>
> For $`0\lt v\le1/2`$, all minimizers, up to isometry and null sets, are the following regions:
>
> | Volume | Shape | Parameter |
> | --- | --- | --- |
> | $`0\lt v\lt \alpha`$ | Ball | radius $`r(v)`$ |
> | $`v=\alpha`$ | Ball or tube | both classes, no others |
> | $`\alpha\lt v\lt \beta`$ | Coordinate tube | radius $`R(v)`$ |
> | $`v=\beta`$ | Tube or slab | both classes, no others |
> | $`\beta\lt v\le1/2`$ | Coordinate slab | width $`v`$ |
>
> For $`v\gt 1/2`$, the minimizers are complements of the minimizers of volume $`1-v`$. Minimizers exist at every volume.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `torus_nesting.tex`, not listed: 1 definition, 3 lemmas, 1 remark.</sub>

### weak_repulsion_torus_2026-11-30

**Weak repulsion contracts the tube phase — A global transition theorem on the cubic three-torus** — [`weak_repulsion_torus.tex`](packages/differential-geometry/weak_repulsion_torus_2026-11-30/weak_repulsion_torus.tex)

Package notes: [`README.md`](packages/differential-geometry/weak_repulsion_torus_2026-11-30/README.md).

Imported inputs, stated below but not proved in the packet: Imported theorem (Complete cubic-torus isoperimetry, source family 354) `thm:import`; Imported theorem (Uniform quantitative local minimality) `thm:uniform`.

**Theorem** (Weak repulsion contracts the tube phase) · `thm:global`

> Assume Theorem \[thm:import\]. Fix $`a`$ with $`0\lt a\lt v_1`$. There is $`\varepsilon_a\gt 0`$ such that the following hold for $`0\le\varepsilon\lt \varepsilon_a`$ and $`a\le v\le1/2`$.
>
> There are smooth coexistence functions $`v_{BC}(\varepsilon)`$, $`v_{CS}(\varepsilon)`$, and smooth branches of centered regions $`\mathcal B_{\varepsilon,v}`$, $`\mathcal C_{\varepsilon,v}`$, $`\mathcal S_{\varepsilon,v}`$ on neighborhoods of their indicated volume ranges. Their boundaries are normal graphs over the respective zero-coupling models and agree with those models at $`\varepsilon=0`$. The complete set of global minimizers of \[eq:functional\] is as follows, up to congruence:
>
> | Volume | All minimizing morphology branches |
> | --- | --- |
> | $`a\le v\lt v_{BC}(\varepsilon)`$ | $`\mathcal B_{\varepsilon,v}`$ |
> | $`v=v_{BC}(\varepsilon)`$ | $`\mathcal B_{\varepsilon,v}`$ and $`\mathcal C_{\varepsilon,v}`$ |
> | $`v_{BC}(\varepsilon)\lt v\lt v_{CS}(\varepsilon)`$ | $`\mathcal C_{\varepsilon,v}`$ |
> | $`v=v_{CS}(\varepsilon)`$ | $`\mathcal C_{\varepsilon,v}`$ and $`\mathcal S_{\varepsilon,v}`$ |
> | $`v_{CS}(\varepsilon)\lt v\le1/2`$ | $`\mathcal S_{\varepsilon,v}`$ |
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
> 3.500156492\,10^{-7}&\lt \alpha_1\lt 3.500156494\,10^{-7},\\
>  -1.786951668\,10^{-7}&\lt \alpha_2\lt -1.786951666\,10^{-7}.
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

> An embedded exact ball of radius $`R\lt 1/2`$, or an exact circular coordinate tube of radius $`r\lt 1/2`$, is not volume-constrained critical for $`F_\varepsilon`$ for any $`\varepsilon\gt 0`$. On the droplet and tube branches in Theorem \[thm:global\], the deformation is nonzero already at first order.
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
> For droplets and the stable tubes, $`\mathcal R(E_0)\lt 0`$. For slabs, $`p=0`$, the branch is exact, and
>
> ```math
> F_\varepsilon(S_v)=2+\varepsilon\frac{v^2(1-v)^2}{12}.
> ```

*Proof uses an imported input. Concerns branches of thm:global, so relative to same imported isoperimetric theorem and local minimality assumption.*

**Proposition** (Global exhaustion) · `prop:exhaustion`

> For every $`a\in(0,v_1)`$, all global minimizers with $`a\le v\le1/2`$ and sufficiently small $`\varepsilon\ge0`$ belong, up to congruence, to the branches constructed in Lemma \[lem:IFT\].

**Theorem** (Selection at a perimeter tie) · `thm:selection`

> Let a compact flat torus of volume one have, at volume $`0\lt v_0\lt 1`$, precisely finitely many compact isometry orbits $`\mathcal O_j`$ of smooth perimeter minimizers. Let their constant sum curvatures be $`H_j`$. Suppose $`Q`$ is finite, bounded below, continuous in $`L^1`$, and invariant under those isometries; write $`q_j=Q(E_j)`$ on each orbit. Then, uniformly for $`\tau`$ in a fixed compact set,
>
> ```math
> e_\varepsilon(v_0+\varepsilon\tau)
>  =I(v_0)+\varepsilon\min_j\lbrace H_j\tau+q_j\rbrace +o(\varepsilon).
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

> For $`0\lt v\le1/2`$,
>
> ```math
> I(v):=\min_{|E|=v}P(E)
>  =\min\lbrace P_B(v),P_C(v),P_S(v)\rbrace ,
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

> Let $`E_0`$ be a strictly stable smooth critical region at coupling zero. There are positive $`c,\delta,\eta,\varepsilon_0`$ such that any critical region $`E'`$ for $`F_\varepsilon`$, with $`0\le\varepsilon\lt \varepsilon_0`$ and boundary $`C^1`$\-distance less than $`\eta`$ from $`\partial E_0`$, satisfies
>
> ```math
> F_\varepsilon(F)\ge F_\varepsilon(E')+c\,\alpha(E',F)^2
> ```
>
> for every finite-perimeter $`F`$ with $`|F|=|E'|`$ and $`\alpha(E',F)\lt \delta`$.

*Imported input: the packet assumes it and does not prove it.*

<sub>Also in `weak_repulsion_torus.tex`, not listed: 4 lemmas.</sub>

## Partial differential equations

### fluid_averages_research

**Undecidable, convergent Lagrangian time averages in one smooth forced Navier–Stokes flow** — [`fluid_averages.tex`](packages/partial-differential-equations/fluid_averages_research/fluid_averages.tex)

Package notes: [`README.md`](packages/partial-differential-equations/fluid_averages_research/README.md).

**Theorem** (Fixed-flow binary averages) · `main`

> Fix a positive computable $`\nu`$, an integer $`k\ge0`$, and a rational $`\eta\gt 0`$. One can construct a single computably smooth force $`f`$, velocity $`u`$, pressure $`p`$, observable $`h\ge0`$ and computable sequence $`a_e\in\mathbb Q^3/\mathbb Z^3`$ with the following properties.
>
> **1\.** The force and velocity are divergence free and mean zero, and are stationary for $`t\ge1`$. Equation \[NS\] has $`(u,p)`$ as its unique global classical solution from rest. All mixed derivatives are bounded effectively. The maximum over mixed derivatives of order at most $`k`$ of $`\|u\|_\infty+\|f\|_\infty`$ (with the derivatives applied to each field) is less than $`\eta`$.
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

> There is no computable function $`M(e)`$ giving a time beyond which all the averages $`A_T(e)`$ are within $`1/3`$ of their limits, uniformly on encoded labels. Nor is there a computable modulus of convergence for the sequence $`B_n`$ or the ensemble integral in \[Omega\].

<sub>Also in `fluid_averages.tex`, not listed: 1 lemma.</sub>
