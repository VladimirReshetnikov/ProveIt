# AxiomMath erh-totally-real: notation, proof status and scope

[Web catalog](../../../README.md) › [AxiomMath](../../README.md) › [Number theory](../README.md)

## Standing notation and proof status

For a number field $K$, write $\mathcal O_K$ for its ring of integers and $N\mathfrak a=\#(\mathcal O_K/\mathfrak a)$ for the absolute norm of a nonzero integral ideal. A *totally real* number field has all its complex embeddings valued in $\mathbb R$. A *CM field* is a totally imaginary quadratic extension of a totally real number field.

For a finite-order narrow ray-class character $\xi$ of a nonzero integral modulus $\mathfrak m$, set

$$
L_K(s,\xi)=
\sum_{\substack{\mathfrak a\subseteq\mathcal O_K\\\mathfrak a\ne0}}
\frac{\xi(\mathfrak a)}{(N\mathfrak a)^s}
\qquad (\Re s>1),
$$

with $\xi(\mathfrak a)=0$ at ideals not coprime to $\mathfrak m$, and use its analytic continuation elsewhere. The function actually occurring in the seven Lean conclusions is the **pole-removed finite $L$-function**

$$
\mathcal L_K(s,\xi)=
\begin{cases}
(s-1)L_K(s,\xi),&\xi\text{ is principal},\\
L_K(s,\xi),&\xi\text{ is not principal},
\end{cases}
$$

continued holomorphically at $s=1$ in the principal case. It is **not** the function completed with archimedean gamma factors. In Lean it is `New.entireRayHeckeL K ξ s`; the definition and normalization are in [`HeckeHalfPlane.lean`](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Lib/Analytic/HeckeHalfPlane.lean#L302-L316).

If $q\ge1$ and $\chi$ is a complex Dirichlet character modulo $q$, its norm-composed ray-class character has modulus $q\mathcal O_K$ and is

$$
\xi_\chi(\mathfrak a)=\chi(N\mathfrak a)
\quad(\mathfrak a\ne0).
$$

This is `New.normRayClassChar K χ`; see its [definition](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Lib/Analytic/HeckeHalfPlane.lean#L223-L228). Neither primitivity nor nonprincipality of $\chi$ is required in the norm-twist theorems.

**Status shared by all seven entries:** the repository supplies Lean proof terms conditional on three named external literature axioms. The [axiom file](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/external.lean) attributes them to:

1. Xinyi Yuan and Shou-Wu Zhang, *On the averaged Colmez conjecture*, Theorem 1.1: [published paper](https://annals.math.princeton.edu/2018/187-2/p04), [erratum](https://doi.org/10.4007/annals.2023.198.2.8); Lean axiom `External.averagedColmez`.
2. Samit Dasgupta and Mahesh Kakde, *On the Brumer–Stark conjecture*, Theorem 1.3: [published paper](https://annals.math.princeton.edu/2023/197-1/p05); Lean axiom `External.dasguptaKakde`.
3. Samit Dasgupta, Mahesh Kakde, Jesse Silliman, and Jiuya Wang, *The Brumer–Stark conjecture over Z*, Theorem 1.1 in [arXiv:2310.16399v1](https://arxiv.org/abs/2310.16399v1); Lean axiom `External.dkswDyadicUnits`.

The repository does not formalize proofs of those three inputs. This catalog records the public theorem statements and their declared dependencies; it does not represent an independent build or proof audit. These literature inputs are assumptions of the formal development, rather than additional results proved in this repository.

## Scope notes for this repository

The seven entries above exhaust the README's main-results table. The two preliminary declarations `LiteratureERH.dyadicInput` and `LiteratureERH.arithmeticInputs` derive internal arithmetic input predicates and are supporting results, so are not counted again as separate main theorems. Likewise, [`lean/Statements.lean`](https://github.com/AxiomMath/erh-totally-real/blob/c578e9b1b80b7d649bde82eb8f0ff02d176ae301/lean/Statements.lean) defines propositions concerning Riemann and Dirichlet $L$-function zeros; declarations of those propositions alone are not additional proofs. The extensive `lean/Lib` and `lean/New` trees supply supporting mathematics for the public conclusions.

- [Statements AX-1 to AX-7](statements.md)
- [Lean declarations](lean.md)
