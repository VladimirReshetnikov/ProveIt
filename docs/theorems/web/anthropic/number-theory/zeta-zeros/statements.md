# A1. Zeta zeros, Dirichlet L-functions, and zeros of ξ′: statements

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Number theory](../README.md) › [A1](README.md)

Lean declarations for these statements: [`lean.md`](lean.md).

## Notation and quantifiers for AF-Z01–AF-Z17

For $F=\zeta$, or $F(s)=L(s,\chi)$, and real $a<b$, let $Z_F(a,b)$ be the zeros $\rho$ satisfying $0<\Re\rho<1$ and $a<\Im\rho\le b$. Write

$$
N_F(a,b)=\sum_{\rho\in Z_F(a,b)}\operatorname{ord}_\rho(F),\quad
N_{d,F}(a,b)=\#Z_F(a,b),
$$

and let $N^*_{0,F}(a,b)$ count the **distinct** zeros in this set with real part $1/2$, while $N^s_{0,F}(a,b)$ counts those that additionally have multiplicity one. Put

$$
c_{\rm MT}=\frac{\sqrt2\tan(1/\sqrt2)}{1+(1/\sqrt2)\tan(1/\sqrt2)},\qquad
a_{\rm MT}=2-c_{\rm MT}^{-1},\qquad b_{\rm MT}=\frac{3-c_{\rm MT}^{-1}}2.
$$

For each row in the following table, the **full assertion** is

$$
\forall\varepsilon>0\ \exists T_0\in\mathbb R\ \forall T\ge T_0:
\quad(c-\varepsilon)N_F(I_T)\le X_F(I_T),
$$

with $F,X,c,I_T$ specified in that row. Here $N_F((a,b])$ means $N_F(a,b)$, and similarly for $X$. Thus the common prefix is part of every statement, not an omitted hypothesis. In every Dirichlet row, the additional universal quantifiers are: **for every integer $q>1$ and every primitive complex Dirichlet character $\chi$ modulo $q$**; $T_0$ may depend on $\chi$ and $\varepsilon$. The denominator counts multiplicity; each numerator counts distinct points.

| ID | Repository label | $F$ | $X_F$ | $c$ | $I_T$ |
|---|---|---|---|---|---|
| AF-Z01 | A, dyadic | $\zeta$ | $N^*_{0,F}$ | $2/3$ | $(T,2T]$ |
| AF-Z02 | A, cumulative | $\zeta$ | $N^*_{0,F}$ | $2/3$ | $(0,T]$ |
| AF-Z03 | B, dyadic | $\zeta$ | $N^s_{0,F}$ | $2/3$ | $(T,2T]$ |
| AF-Z04 | B, cumulative | $\zeta$ | $N^s_{0,F}$ | $2/3$ | $(0,T]$ |
| AF-Z05 | C, dyadic | $\zeta$ | $N_{d,F}$ | $5/6$ | $(T,2T]$ |
| AF-Z06 | C, cumulative | $\zeta$ | $N_{d,F}$ | $5/6$ | $(0,T]$ |
| AF-Z07 | D, distinct points on the line | $\zeta$ | $N^*_{0,F}$ | $a_{\rm MT}$ | $(T,2T]$ |
| AF-Z08 | D, simple, dyadic | $\zeta$ | $N^s_{0,F}$ | $a_{\rm MT}$ | $(T,2T]$ |
| AF-Z09 | D, simple, cumulative | $\zeta$ | $N^s_{0,F}$ | $a_{\rm MT}$ | $(0,T]$ |
| AF-Z10 | D, distinct, dyadic | $\zeta$ | $N_{d,F}$ | $b_{\rm MT}$ | $(T,2T]$ |
| AF-Z11 | D, distinct, cumulative | $\zeta$ | $N_{d,F}$ | $b_{\rm MT}$ | $(0,T]$ |
| AF-Z12 | E, on the line | $L(s,\chi)$ | $N^*_{0,F}$ | $2/3$ | $(T,2T]$ |
| AF-Z13 | E, simple on the line | $L(s,\chi)$ | $N^s_{0,F}$ | $2/3$ | $(T,2T]$ |
| AF-Z14 | E, distinct | $L(s,\chi)$ | $N_{d,F}$ | $5/6$ | $(T,2T]$ |
| AF-Z15 | E, optimal window, on the line | $L(s,\chi)$ | $N^*_{0,F}$ | $a_{\rm MT}$ | $(T,2T]$ |
| AF-Z16 | E, optimal window, simple | $L(s,\chi)$ | $N^s_{0,F}$ | $a_{\rm MT}$ | $(T,2T]$ |
| AF-Z17 | E, optimal window, distinct | $L(s,\chi)$ | $N_{d,F}$ | $b_{\rm MT}$ | $(T,2T]$ |

The repository uses labels A–E differently from the paper: its B and C correspond to paper Theorem A(i) and A(ii), its E to paper Theorem B, and its A to an appendix companion. The exact correspondence is in [formalization metadata](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/formalization.yaml). The strictly weaker Cauchy–Schwarz versions retained in the library are subsumed by these results, rather than counted as additional main theorems.

## AF-Z18–AF-Z23. The zeros of the derivative of the completed zeta function

Let $\xi$ be the entire continuation of

$$
\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s).
$$

For this subsection $N_{\xi'}(a,b)$ counts **all** zeros of $\xi'$ with $a<\Im\rho\le b$, with multiplicity, without imposing a real-part condition. $N_{d,\xi'}$ counts the distinct such zeros, and $N^s_{0,\xi'}$ counts the simple ones on $\Re s=1/2$.

- **AF-Z18, location of all ξ′ zeros:** for every $\rho\in\mathbb C$, $\xi'(\rho)=0$ implies $0<\Re\rho<1$.
- **AF-Z19, positivity of the logarithmic derivative:** for every $s\in\mathbb C$ with $\Re s\ge1$, $\Re(\xi'(s)/\xi(s))>0$.

In each of the next four rows, the complete statement is: there exists $T_0\in\mathbb R$ such that, for every $T\ge T_0$, **both** $aN_{\xi'}(I_T)\le N^s_{0,\xi'}(I_T)$ and $bN_{\xi'}(I_T)\le N_{d,\xi'}(I_T)$ hold. The decimal constants here are exact terminating decimals, not informal approximations.

| ID | Window $I_T$ | $a$, simple on the line | $b$, distinct |
|---|---|---|---|
| AF-Z20 | $(T,2T]$ | $0.85838$ | $0.92919$ |
| AF-Z21 | $(0,T]$ | $0.85838$ | $0.92919$ |
| AF-Z22 | $(T,2T]$ | $0.86864$ | $0.93432$ |
| AF-Z23 | $(0,T]$ | $0.86864$ | $0.93432$ |

## AF-Z24. The rank–trace certificate and its sharpness

Let $v_j$ be finitely many vectors in a finite-dimensional real or complex inner-product space, $m_j\ge0$, $P=\sum_jm_jv_jv_j^*$, and $Q$ a Hermitian matrix having at most $b$ positive eigenvalues, counted with multiplicity. For every $c>0$, define $k_c(x)=c^2-\max(c-x,0)^2$. Then

$$
2c\operatorname{tr}(P+Q)-\|P+Q\|_F^2
\le\sum_j k_c(m_j\|v_j\|^2)+c^2b.
$$

If every $\|v_j\|\le1$, the right side can be replaced by $\sum_j k_c(m_j)+c^2b$. For sharpness, in a real space of dimension $r+b$, equality holds simultaneously in these bounds when the $r$ vectors $v_j$ are orthonormal, $m_j\in\mathbb N$ satisfy $m_j\le c$, and $Q=c\Pi$, where $\Pi$ projects onto a $b$-dimensional space orthogonal to all the $v_j$. In particular, when $c=2$ and $m_j\in\{1,2\}$,

$$
4\operatorname{tr}(P+Q)-\|P+Q\|_F^2
=3\#\{j:m_j=1\}+4\#\{j:m_j=2\}+4b.
$$

## AF-Z25. Stability of a bandwidth-one certificate

Let $N\ge1$, $s_1,\ldots,s_N\in\mathbb R$,

$$
C(x)=\sum_{1\le j\le N,\ j/N\le x}s_j,\qquad D(x)=C(x)-x^2/2,\qquad E(x)=\int_0^xD(u)\,du.
$$

Suppose $r$ is differentiable on $[0,1]$, $r'=g$ is continuous there, $g'=h$ on $(0,1)\setminus T$ for a countable set $T$, and $h$ is integrable. If $M\ge\sup_{x\in[0,1]}|E(x)|$, then

$$
\left|\sum_{j=1}^Ns_jr(j/N)-\int_0^1r(x)x\,dx\right|
\le |r(1)||D(1)|+|g(1)||E(1)|+M\int_0^1|h(x)|\,dx.
$$

Consequently, if $c_0+\sum_js_jr(j/N)\le p$, then the expression $c_0+\int_0^1r(x)x\,dx$ is at most $p$ plus the same error bound. If also $r(1)\ge0$ and $D(1)\ge0$, the term $|r(1)||D(1)|$ can be omitted.

## AF-Z26. The 256-grid ceiling, with its explicit enclosure hypothesis

Let $S:\mathbb N\to\mathbb R$ satisfy the repository's finite enclosure predicate

where the integer scaling factor and all 256 lower/upper enclosure pairs are the fixed data in [LawN256.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/PairCeiling/LawN256.lean), and the exact predicate is defined in [NumericCert.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/zeta23/Zeta23/PairCeiling/NumericCert.lean). Set $s_j=S(j)/256$. Let $r,g,h,T$ satisfy AF-Z25's differentiability and integrability hypotheses, and suppose

$$
c_0+\sum_{j=1}^{256}s_jr(j/256)\le p.
$$

Put $\eta=1/(6\cdot256^2)+(3\cdot10^{-40})/512$. Then

$$
c_0+\int_0^1r(x)x\,dx
\le p+0.82395317|r(1)|+\eta\left(|g(1)|+\int_0^1|h(x)|\,dx\right).
$$

The same inequality holds with $\eta$ replaced by $2.5431316\cdot10^{-6}$. If $r(1)\ge0$, the $0.82395317|r(1)|$ term can be dropped. The enclosure predicate is a **hypothesis** of these statements; this catalog does not silently promote the externally generated form-factor enclosure to an unconditional theorem about the proposed probabilistic law.
