# AxiomMath erh-totally-real: statements

[Web catalog](../../../README.md) › [AxiomMath](../../README.md) › [Number theory](../README.md) › [erh-totally-real](README.md)

Lean declarations for these statements: [`lean.md`](lean.md).

## AX-1. Nonvanishing of norm-composed Dirichlet twists over totally real fields

**Full statement.** Let $k$ be any totally real number field, let $q$ be any positive integer, and let $\chi$ be any complex Dirichlet character modulo $q$. Then for every $\rho\in\mathbb C$,

$$
\Re\rho>\frac12
\quad\Longrightarrow\quad
\mathcal L_k(\rho,\xi_\chi)\ne0.
$$

The pole-removal convention above applies if the induced ray-class character $\xi_\chi$ is principal.

## AX-2. Nonvanishing of pole-removed Dedekind zeta functions of totally real fields

**Full statement.** Let $k$ be any totally real number field. Define $Z_k(s)$ to be the entire continuation of $(s-1)\zeta_k(s)$, taking at $s=1$ the residue of $\zeta_k$. Then for every $\rho\in\mathbb C$,

$$
\Re\rho>\frac12
\quad\Longrightarrow\quad
Z_k(\rho)\ne0.
$$

Equivalently, $\mathcal L_k(\rho,\mathbf1)\ne0$, with $\mathbf1$ the ray-class character induced from the trivial Dirichlet character modulo $1$. In particular, the assertion at $\rho=1$ concerns the holomorphic pole-removed value, not the undefined product of a zero and a pole.

## AX-3. Nonvanishing for totally even or totally odd narrow ray-class characters

**Full statement.** Let $k$ be a totally real number field, let $\mathfrak m\ne0$ be an integral ideal of $\mathcal O_k$, and let $\xi$ be a finite-order narrow ray-class character modulo $\mathfrak m$. Suppose that one of the following two conditions holds:

- **Totally even:** for every nonzero $\alpha\in\mathcal O_k$ with $\alpha-1\in\mathfrak m$, one has $\xi((\alpha))=1$.
- **Totally odd:** for every nonzero $\alpha\in\mathcal O_k$ with $\alpha-1\in\mathfrak m$, one has $\xi((\alpha))=\operatorname{sgn}(N_{k/\mathbb Q}\alpha)$.

Then for every $\rho\in\mathbb C$,

$$
\Re\rho>\frac12
\quad\Longrightarrow\quad
\mathcal L_k(\rho,\xi)\ne0.
$$

Thus the archimedean sign is required to be the same at every real place; mixed sign patterns are not included in this theorem. The sign conditions are precisely `ERH.IsEvenRayChar`, `ERH.IsOddRayChar`, and their disjunction `ERH.IsUniformSign`, as defined in [`UniformSign.lean`](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/New/Reduction/UniformSign.lean).

## AX-4. Nonvanishing of norm-composed Dirichlet twists over CM fields

**Full statement.** Let $K$ be any CM number field, let $q\ge1$ be an integer, and let $\chi$ be any complex Dirichlet character modulo $q$. Then for every $\rho\in\mathbb C$,

$$
\Re\rho>\frac12
\quad\Longrightarrow\quad
\mathcal L_K(\rho,\xi_\chi)\ne0.
$$

There is no primitivity or nonprincipality restriction on $\chi$; the principal pole is removed according to the shared convention.

## AX-5. Nonvanishing of pole-removed Dedekind zeta functions of CM fields

**Full statement.** Let $K$ be any CM number field, and let $Z_K(s)$ be the entire continuation of $(s-1)\zeta_K(s)$. Then for every $\rho\in\mathbb C$,

$$
\Re\rho>\frac12
\quad\Longrightarrow\quad
Z_K(\rho)\ne0,
$$

including the holomorphic value at $\rho=1$. Equivalently, $\mathcal L_K(\rho,\mathbf1)\ne0$, where $\mathbf1$ comes from the trivial Dirichlet character modulo $1$.

## AX-6. Nonvanishing of norm twists under embedding-independent complex conjugation

**Full statement.** Let $K$ be a number field satisfying the following precise conjugation condition:

$$
\forall x\in K\ \exists y\in K\
\forall\varphi:K\hookrightarrow\mathbb C,\qquad
\varphi(y)=\overline{\varphi(x)}.
$$

Let $q\ge1$ be any integer and let $\chi$ be any complex Dirichlet character modulo $q$. Then for every $\rho\in\mathbb C$,

$$
\Re\rho>\frac12
\quad\Longrightarrow\quad
\mathcal L_K(\rho,\xi_\chi)\ne0.
$$

The same $y$ must work for every complex embedding of $K$; the order of these quantifiers is part of the hypothesis.

## AX-7. Nonvanishing of pole-removed zeta under embedding-independent complex conjugation

**Full statement.** Let $K$ be a number field such that

$$
\forall x\in K\ \exists y\in K\
\forall\varphi:K\hookrightarrow\mathbb C,\qquad
\varphi(y)=\overline{\varphi(x)}.
$$

Let $Z_K(s)$ be the entire continuation of $(s-1)\zeta_K(s)$. Then for every $\rho\in\mathbb C$,

$$
\Re\rho>\frac12
\quad\Longrightarrow\quad
Z_K(\rho)\ne0,
$$

including its continued value at $\rho=1$. Equivalently, $\mathcal L_K(\rho,\mathbf1)\ne0$, with the modulus-$1$ trivial character.
