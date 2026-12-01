# A2. Thin matrix products, 3SUM, APSP, and related algorithms: statements

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Theoretical computer science](../README.md) › [A2](README.md)

Lean declarations for these statements: [`lean.md`](lean.md).

## AF-F01. Theorem 1 — sparse outputs of a thin matrix product

Let $N\ge D^{18}$, $D\ge1$, $X\in\mathbb Z^{N\times D}$, $Y\in\mathbb Z^{D\times N}$, with entries of magnitude $N^{O(1)}$. For any $W\subseteq[N]^2$ with $|W|\le N^2/\sqrt D$, all entries $(XY)_{IJ}$, $(I,J)\in W$, can be computed deterministically in $O(N^2/D^{0.063})$ word operations. More generally, for every $\varepsilon<0.1204$ and every $\kappa>0$, there is $\gamma>0$ such that, whenever $N,D\ge1$, $D\le N^\varepsilon$, and $|W|\le N^2/D^\kappa$, the time is $O(N^2/D^\gamma)$.

## AF-F02. Theorem 2 — headline algorithmic consequences

On polynomially bounded integer inputs, deterministic algorithms solve Exact Triangle on an $n$-vertex graph in $O(n^{2.9983})$ time; APSP on a directed $n$-vertex graph without negative cycles and the $(\min,+)$-product of two $n\times n$ matrices in $O(n^{2.9995})$ time; and 3SUM on $n$ integers in $O(n^{1.9992})$ time. The paper also states real-input randomized consequences; their full formulation and formalization status are given under AF-F20 below. The detailed integer results AF-F09 and AF-F11 strengthen some of the displayed decimal exponents.

## AF-F03. Theorem 3 — online entry queries after subquadratic preprocessing

For $N\ge D^{18}\ge1$ and $X,Y$ as in AF-F01, there is a deterministic data structure with preprocessing time and space $O(N^2/D^{0.063})$ that answers any subsequently supplied entry query $(I,J)$ by returning $(XY)_{IJ}$ in $O(D^{0.437})$ time. More generally, for every $\varepsilon<0.1204$ and $q>0$, there is $\gamma>0$ such that, when $N,D\ge1$ and $D\le N^\varepsilon$, preprocessing takes $O(N^2/D^\gamma)$ time and space and a query takes $O(D^q)$ time.

## AF-F04. Theorem 4 — failures of three hinted matrix–vector conjectures

The three Boolean online tasks are defined in AF-F23. For the v-hinted and Mv-hinted problems, with hint dimension $t=\lfloor n^\tau\rfloor$ and $0<\tau<1/18$, deterministic algorithms have polynomial Phase 1, Phase 2 time $O(n^{2-0.063\tau})$, and Phase 3 time $O(n^{1+0.437\tau})$. For the uMv-hinted task, with $0<\tau_1<\tau_2/18$ and $\tau_2<1$, the respective later phase bounds are $O(n^{\tau_1})$, $O(n^{1+\tau_2-0.063\tau_1})$, and $O(n^{\tau_2+0.437\tau_1})$. The corresponding simultaneous lower-bound conjectures fail throughout $0<\tau<0.1204$, and $0<\tau_1<0.1204\tau_2<0.1204$, respectively. AF-F23 gives the precise lower-bound formulation and stronger $\varepsilon^*$ range.

## AF-F05. Theorem 5 — the original thin-product bound

If $D\ge4$ is a power of four, $N\ge D^{18}$, the entries of $X\in\mathbb Z^{N\times D}$, $Y\in\mathbb Z^{D\times N}$ have magnitude $N^{O(1)}$, and $|W|\le N^2/\sqrt D$, then the entries of $XY$ at $W$ can be computed deterministically in

$$
O\left(\frac{N^2\log^2D}{D^{1/18}}\right)
$$

time.

## AF-F06. Corollary 15 — lopsided triangles, first bound

If $D\ge4$ is a power of four and $n\ge D^{18}$, the detection and counting versions of $\mathrm{Lop\!-!AE\!-!SparseTri}(n,D)$, with query set $W$, are deterministically solvable in

$$
O\left(\frac{(n^2+|W|\sqrt D)\log^2D}{D^{1/18}}\right).
$$

In particular, if $|W|\le n^2/\sqrt D$, the bound is $O(n^2\log^2D/D^{1/18})$.

## AF-F07. Corollary 16 — lopsided triangles, improved bound

For $n\ge D^{18}$, $D\ge1$, both versions of the lopsided triangle problem are deterministically solvable in

$$
O\left(|W|D^{0.437}+\frac{n^2}{D^{0.063}}\right).
$$

## AF-F08. Theorem 17 — deterministic reduction from Exact Triangle

Let $16\le D\le n$ and let $g$ be an integer with $1\le g\le\sqrt D$. Exact Triangle on three parts of $n$ vertices, with integer edge weights of magnitude at most $n^\nu$ for fixed $\nu\ge1$, has a deterministic, nonadaptive reduction to at most $4ng$ instances of $\mathrm{Lop\!-!AE\!-!SparseTri}(n,D)$, each with at most $n^2/\sqrt D$ query pairs. Its additional time is

$$
O\left(\frac{\nu n^3\log n}{g}+n^{\omega+o(1)}D^{3/2}+n^2Dg\right),
$$

where $\omega$ is the square matrix-multiplication exponent. All oracle instances are produced before any oracle answer is used.

## AF-F09. Theorem 19 — truly subcubic Exact Triangle

For every fixed integer-weight magnitude exponent $\nu\ge1$, Exact Triangle on $n$ vertices per part can be solved deterministically within each of the following bounds:

$$
O(n^{3-1/648}\log^2n),\qquad
O(n^{3-0.00175}\log n),\qquad
O(n^{3-0.0017}).
$$

## AF-F10. Theorem 21 — known reductions used by the project

For every fixed magnitude exponent $\nu$:

1. 3SUM on $n$ integers of magnitude at most $n^\nu$ reduces deterministically in $n^{3/2+o(1)}$ time to $n^{1/2+o(1)}$ Exact Triangle instances, each having $n^{1/2+o(1)}$ vertices per part and polynomially bounded weights.
2. Suppose Exact Triangle on $s$ vertices per part and weights of magnitude at most $cU$, for a suitable constant $c$, has a deterministic algorithm of time $T(s)$, with $T(s)/s$ nondecreasing. Then the $(\min,+)$-product of two $n\times n$ integer matrices whose entries have magnitude at most $U$ has a deterministic algorithm of time $O(n^2T(n^{1/3})\log^2U)$; APSP on $n$-vertex directed graphs of weights bounded by $n^\nu$, with no negative cycles, has time $O(n^2T(n^{1/3})\log^3n)$.

## AF-F11. Theorem 22 — precise 3SUM and APSP exponents

For any fixed $\nu$, 3SUM on $n$ integers of magnitude at most $n^\nu$ has deterministic running times

$$
n^{2-1/1296+o(1)}\le O(n^{1.99923}),\qquad
n^{2-0.00175/2+o(1)}\le O(n^{1.9992}).
$$

For the $(\min,+)$-product of two $n\times n$ integer matrices with entries of this magnitude, and APSP on directed $n$-vertex graphs with such weights and no negative cycles, the corresponding times are

$$
\widetilde O(n^{3-1/1944})\le O(n^{2.99949}),\qquad
\widetilde O(n^{3-0.00175/3})\le O(n^{2.99942}).
$$

The first bounds use the saving of Theorem 5; the second use Corollary 26.

## AF-F12. Theorem 24 — general entry-query tradeoff

Let $\varepsilon^*=\log4/(5\log10)$. For every $\varepsilon<\varepsilon^*$ and every $q>0$, there exists $\gamma>0$ with the following property. Given $X\in\mathbb Z^{N\times D}$, $Y\in\mathbb Z^{D\times N}$, where $2\le D\le N^\varepsilon$ and entries have magnitude $N^{O(1)}$, one can deterministically preprocess the pair in $O(N^2\log^2D/D^\gamma)$ time and space, and then answer any individual entry query in $O(D^q\log D)$ time.

## AF-F13. Theorem 25 — general sparse-output tradeoff

For every $\varepsilon<\varepsilon^*$ and every $\kappa>0$, there exists $\gamma>0$ such that, for matrices as in AF-F12 and any $W\subseteq[N]^2$ with $|W|\le N^2/D^\kappa$, all requested entries of $XY$ can be computed deterministically in $O(N^2\log^2D/D^\gamma)$ time.

## AF-F14. Corollary 26 — the concrete online and offline bounds

For $N\ge D^{18}$, $D\ge1$, and integer matrices $X,Y$ of the shapes and magnitude bound above, deterministic preprocessing takes $O(N^2/D^{0.063})$ time and space and an individual entry query takes $O(D^{0.437})$ time. For an arbitrary specified set $W\subseteq[N]^2$, all requested entries can therefore be computed in $O(|W|D^{0.437}+N^2/D^{0.063})$ time.

## AF-F15. Theorem 30 — data structure with explicit recursion parameters

Let integers $m\ge1$, $L\ge10m$, and $0\le t\le m$ be given. Set

$$
D=4^m,\quad K={L\choose m},\quad N_0=3^{L-m},\quad
\rho=\frac{9m}{L-m+1},\quad \alpha_d={m\choose d}9^d,
$$

and suppose $N\ge\sqrt K N_0$. For integer matrices $X\in\mathbb Z^{N\times D}$, $Y\in\mathbb Z^{D\times N}$ with entries of magnitude $N^{O(1)}$, there is deterministic preprocessing in time and space

$$
O\left(\frac{Lm\rho^t}{1-\rho}N^2+
\frac{N10^L}{\sqrt K N_0}\right),
$$

followed by single-entry query time $O(L\sum_{d=0}^t\alpha_d)$. In the offline version the time for an arbitrary set $W$ is

$$
O\left(L|W|\sum_{d=0}^t\alpha_d+
\frac{Lm\rho^t}{1-\rho}N^2+\frac{N10^L}{\sqrt K N_0}\right).
$$

The implicit constants depend only on the exponent in the bound on input entries, and not on $m,L,t$; these parameters are supplied to the fixed programs.

## AF-F16. Corollary 31 — explicit parameterized tradeoff

For $c>10$ and $0<\theta<0.9$, define

$$
H(x)=-x\log x-(1-x)\log(1-x),\quad
\rho_c=\frac9{c-1},\quad
\gamma=\frac{\theta\log(1/\rho_c)}{\log4}>0,\quad
q=\frac{H(\theta)+\theta\log9}{\log4},
$$

$$
R_c(\gamma)=\frac{\log4}{c\log10-\frac c2H(1/c)-(c-1)\log3+\gamma\log4}.
$$

If $\varepsilon<R_c(\gamma)$, $2\le D\le N^\varepsilon$, and $X,Y$ have the shapes and integer magnitude bound above, deterministic preprocessing in $O(N^2\log^2D/D^\gamma)$ time and space permits individual entry queries in $O(D^q\log D)$ time. Constants may depend on $c,\theta,\varepsilon$ and the input-magnitude exponent.

## AF-F17. Corollary 32 — explicit sparse-output tradeoff

Under all the assumptions and definitions of AF-F16, let $\kappa>0$ and $|W|\le N^2/D^\kappa$. Then all entries of $XY$ indexed by $W$ are computable deterministically in

$$
O\left(N^2\log^2D\left(D^{-\gamma}+D^{q-\kappa}\right)\right).
$$

## AF-F18. Theorem 33 — deterministic form of Zwick's reduction

Let $\mu$ be the solution of $\omega(1,\mu,1)=1+2\mu$, where $\omega(1,r,1)$ is the exponent for multiplying an $n\times n^r$ matrix by an $n^r\times n$ matrix. Suppose, for a constant $\varepsilon_1>0$, the $(\min,+)$-product of matrices of these shapes with $r=\mu$, and integer entries of magnitude $\widetilde O(n^{1-\mu})$, is computable in $O(n^{2+\mu-\varepsilon_1})$ time. Then some $\varepsilon''>0$, depending on $\varepsilon_1,\mu$, permits APSP on directed $n$-vertex graphs with integer weights of magnitude $\operatorname{polylog}n$ and no negative cycles in $O(n^{2+\mu-\varepsilon''})$ time. A deterministic product algorithm gives a deterministic APSP algorithm.

**Source:** [paper §5.1, Theorem 33](https://arxiv.org/html/2610.06783v1).

## AF-F19. Theorem 34 — directed unweighted and small-weight APSP

With $\mu$ as in AF-F18, there exists $\varepsilon''>0$ such that, for any fixed $c$, APSP on a directed $n$-vertex graph with integer weights of magnitude at most $(\log n)^c$, and no negative cycle, is deterministically solvable in $O(n^{2+\mu-\varepsilon''})$ time. This includes directed unweighted APSP.

**Source:** [paper §5.1, Theorem 34](https://arxiv.org/html/2610.06783v1).

## AF-F20. Theorem 35 — real-input algorithms

In a real RAM whose only operations on real inputs are comparisons, additions, and subtractions, Las Vegas algorithms solve 3SUM on $n$ real numbers in $O(n^{1.998})$ expected time, and solve the $(\min,+)$-product of two $n\times n$ real matrices, real-weight APSP without negative cycles, and real-weight Exact Triangle in $O(n^{2.998})$ expected time. For every fixed $c>0$, the stated time bounds also hold with probability at least $1-n^{-c}$.

**Source:** [paper §5.2, Theorem 35](https://arxiv.org/html/2610.06783v1).

## AF-F21. Corollary 38 — colored comparison counts

For each $r\in[n]$, let $\mathcal R_r$ be a list of at most $d$ real numbers, each with a color in $[d]$; for each $c\in[n]$, let $\mathcal C_c$ be another such list. Given $P\subseteq[n]^2$, set

$$
\gamma(r,c)=\#\{(x,y)\in\mathcal R_r\times\mathcal C_c:
\chi(x)=\chi(y),\ x<y\}.
$$

If $d\le n^{1/40}$ and $n$ is sufficiently large, all $\gamma(r,c)$, $(r,c)\in P$, can be computed deterministically in

$$
O\left(|P|n^{0.0229}+\frac{n^2}{d^{0.126}}+n^{2-1/440}\log n\right)
$$

time; the only operations on reals are comparisons. The same assertion holds with $x\le y$ in place of $x<y$.

**Source:** [paper §5.2, Corollary 38](https://arxiv.org/html/2610.06783v1).

## AF-F22. Corollary 39 — weighted k-cliques

Fix $k\ge3$ and a constant magnitude exponent $\nu\ge1$. In a complete $k$-partite graph with $n$ vertices in each part and integer edge weights of magnitude at most $n^\nu$, deterministic algorithms, each in time

$$
O\left(n^{k-0.0017\lfloor k/3\rfloor}\right),
$$

(i) decide whether a clique choosing one vertex in each part has total edge weight zero; (ii) find such a $k$-clique of minimum total edge weight; and (iii) find one of maximum total edge weight. For the output versions $n\ge1$.

## AF-F23. Corollary 40 — precise hinted-product statements

All products in this entry are over the Boolean semiring; the online phases must be handled in order.

- **v-hinted Mv:** Phase 1 supplies $M\in\{0,1\}^{n\times t}$; Phase 2 supplies $V\in\{0,1\}^{t\times n}$; Phase 3 supplies $i\in[n]$ and requests column $i$ of $MV$.
- **Mv-hinted Mv:** Phase 1 supplies $N\in\{0,1\}^{n\times n}$, $V\in\{0,1\}^{t\times n}$; Phase 2 supplies $I\in[n]^t$; Phase 3 supplies $j\in[n]$ and requests $N_{[n],I}V_{[t],j}$.
- **uMv-hinted uMv:** Phase 1 supplies $U\in\{0,1\}^{n\times t_1}$, $N\in\{0,1\}^{n\times n}$, $V\in\{0,1\}^{t_2\times n}$; Phases 2 and 3 supply $I\in[n]^{t_1}$ and $J\in[n]^{t_2}$; Phase 4 supplies $i,j\in[n]$ and requests $(UN_{I,J}V)_{ij}$.

There are deterministic algorithms with polynomial Phase 1 and the following later phase bounds, where $t=\lfloor n^\tau\rfloor$, $t_i=\lfloor n^{\tau_i}\rfloor$:

| Tasks and range | Phase 2 | Phase 3 | Phase 4 |
|---|---|---|---|
| v-hinted and Mv-hinted; $0<\tau<1/18$ | $O(n^{2-0.063\tau})$ | $O(n^{1+0.437\tau})$ | — |
| uMv-hinted; $0<\tau_1<\tau_2/18$, $\tau_2<1$ | $O(n^{\tau_1})$ | $O(n^{1+\tau_2-0.063\tau_1})$ | $O(n^{\tau_2+0.437\tau_1})$ |
| v-hinted and Mv-hinted; $0<\tau<\varepsilon^*$ | $O(n^{2-\gamma\tau})$ | $O(n^{1+\tau/2})$ | — |
| uMv-hinted; $0<\tau_1<\varepsilon^*\tau_2$, $\tau_2<1$ | $O(n^{\tau_1})$ | $O(n^{1+\tau_2-\gamma\tau_1})$ | $O(n^{\tau_2+\tau_1/2})$ |

In each of the last two rows some $\gamma>0$ exists, depending on the fixed exponents. Here $\varepsilon^*=\log4/(5\log10)$.

The precise negated conjectures say the following. For any $\omega_0\ge2$, in either three-phase task throughout $0<\tau<\varepsilon^*$, some $\delta>0$ permits **both** later-phase bounds $O(n^{\omega_0-\delta})$ and $O(n^{1+\tau-\delta})$. For any $\omega_2\ge2$, $\omega_3\ge1+\tau_2$, in the four-phase task throughout $0<\tau_1<\varepsilon^*\tau_2$, $\tau_2<1$, some $\delta>0$ permits **all three** bounds $O(n^{\omega_2-\delta})$, $O(n^{\omega_3-\delta})$, $O(n^{\tau_1+\tau_2-\delta})$, with polynomial initial preprocessing. The customary conjectures substitute the respective rectangular matrix-multiplication exponents for these parameters. Their required lower bounds are explicit assumptions in the Lean statement.

**Coverage of this project:** the entries above include every numbered theorem and corollary in the paper, with all introductory repetitions mapped. Numbered lemmas, equations, tables, figures, definition-agreement checks, and implementation invariants are supporting results and are not separately enumerated. The [repository index](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/docs/INDEX.md) inventories them and records each formalization limitation.
