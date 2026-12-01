# A5.4. Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE in dimension kn with exponential modulus: statements

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.4](README.md)

Formal statements and proofs: [`lean.md`](lean.md).

<a id="lattices-4-01"></a>

## A5.4.1. `QL.P04.Theorem_1_2`

Theorem 1.2: for `k, m, p, 1/α ≤ n^c` and `α q ≥ 2^(n/2)`, with a test of advantage `1/p` on `LWE_(kn, m, q, α)` as
oracle, `λ₁(L) ≤ d` or `λ₁(L) > C √k n T₀ (T₀/α)^(1/k) d` is decided in time polynomial in `n ⌈log₂ n⌉^k` and the length
of the input.

<a id="lattices-4-02"></a>

## A5.4.2. `QL.P04.Theorem_1_3`

Theorem 1.3, likewise: `nd_min(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided in time polynomial in
`n^k` and the length of the input.

<a id="lattices-4-03"></a>

## A5.4.3. `QL.P04.Corollary_1_4a`

Corollary 1.4 (a), with the sentence on decryption errors after it: a polynomial-time adversary against Regev's
scheme with modulus `2^n` in dimension `kn`, for constant `k`, with advantage `n^(-c)` for infinitely many `n` gives a
polynomial-time algorithm for GapSVP within `C n^(1 + 1/k) (ln n)^(1 + 2/k)` in almost all of these ranks.

<a id="lattices-4-04"></a>

## A5.4.4. `QL.P04.Corollary_1_4b`

Corollary 1.4 (b), likewise: `k` is the largest integer with `⌈log₂ n⌉^k ≤ n^c₀`, so `k = Θ(ln n / ln ln n)`, and
the factor is `C n (ln n)^(3/2 + 1/c₀)`.

<a id="lattices-4-05"></a>

## A5.4.5. `QL.P04.Corollary_8_3`

Corollary 8.3: let `k` be as in Corollary 1.4 (b), `n' = (kn + 3) n`, `n^(-c) ≤ β < 1`, `2 √(n n')/β ≤ q' ≤ 2^n` and
`m' ≤ n^c'`, computed from `n` in polynomial time. With a test of advantage `n^(-c')` on `LWE_(n', m', q', β)` as
oracle, a polynomial-time algorithm solves GapSVP within `C n (ln n)^(3/2 + (1 + c)/c₀)` for large `n`.

<a id="lattices-4-06"></a>

## A5.4.6. `QL.P04.Abstract_polynomialModuli`

The statement on polynomial moduli in the abstract and in Section 1.1: Corollary 8.3, with the same meaning of `c`
and `c'`, in a dimension `Θ(n² ln n / ln ln n)` and with the factor `n (ln n)^(3/2 + δ)`. The dimension is that of
Corollary 8.3 for any integer `c₀ > (1 + c)/δ`, as the sentence after its proof says.

<a id="lattices-4-07"></a>

## A5.4.7. `QL.P04.Statement_secondReduction`

Section 1.1 on the second reduction, for the numbers, the time and the probability `2/3` of Theorem 1.2:
`λ₁(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` is decided.

<a id="lattices-4-08"></a>

## A5.4.8. `QL.P04.Corollary_8_4`

Corollary 8.4: for `0 < ε ≤ 1/2`, `η_ε(L') ≤ s` or `η_ε(L') > 2 γ (10 (ln n + 2) + √(ln(1/ε))) s` is decided. The
factor `γ` and the time have the form of Theorem 1.3; one algorithm serves all `ε`.
