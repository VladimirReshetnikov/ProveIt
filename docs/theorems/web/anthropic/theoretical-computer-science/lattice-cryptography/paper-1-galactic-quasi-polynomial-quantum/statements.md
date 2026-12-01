# A5.1. Galactic quasi-polynomial quantum algorithms for integral and module lattices: statements

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.1](README.md)

Formal statements and proofs: [`lean.md`](lean.md).

<a id="lattices-1-01"></a>

## A5.1.1. `QL.P01.Theorem_1_1`

Theorem 1.1: an orthonormal basis of a lattice isometric to `ℤ^m`, by a Las Vegas quantum program.

<a id="lattices-1-02"></a>

## A5.1.2. `QL.P01.Theorem_1_4a`

Theorem 1.4 (a): a full-rank set in the dual lattice, of norm at most `12 m`, by a Las Vegas quantum program.

<a id="lattices-1-03"></a>

## A5.1.3. `QL.P01.Theorem_1_4b`

Theorem 1.4 (b): given such vectors, the lattice point at distance less than `1/2` from `t`, if there is one; the
other output is `none`. The number of qubits is bounded like that of the steps.

<a id="lattices-1-04"></a>

## A5.1.4. `QL.P01.Theorem_1_4c`

Theorem 1.4 (c): given such vectors, a sample of the discrete Gaussian on the dual lattice.

<a id="lattices-1-05"></a>

## A5.1.5. `QL.P01.Theorem_1_4d`

Theorem 1.4 (d): given such vectors, the indecomposable unimodular summands.

<a id="lattices-1-06"></a>

## A5.1.6. `QL.P01.Corollary_1_5`

Corollary 1.5, the Gaussian sampler: the Las Vegas program `A₀` computes an advice string from the Gram matrix
alone; given it, `A₁` samples as in Theorem 1.4 (c), in a time that does not count it.

<a id="lattices-1-07"></a>

## A5.1.7. `QL.P01.Remark_1_6b`

Remark 1.6 (b), first clause: for a scalar `Σ = s²` a condition on the width is a lower bound for `s`. (Width) is
the case `a = 4 ln(8/ε)`, `w = √(2π)`; the conditions of Parts 4 and 5 have the same form. So the least width is of
the order of `√m + √ln(1/ε)`.

<a id="lattices-1-08"></a>

## A5.1.8. `QL.P01.Theorem_A`

Theorem A: computation and certification of the canonical filtration, given a sampling oracle.

<a id="lattices-1-09"></a>

## A5.1.9. `QL.P01.GaussianOraclesExist`

For `c ≥ 5` there are Gaussian sampling oracles (proof of Corollary 24.8).

<a id="lattices-1-10"></a>

## A5.1.10. `QL.P01.Corollary_9_9`

Corollary 9.9: a quantum program computes the canonical filtration and a certificate with zero error, within
`2^(C ln² m_*) β^C` steps and qubits; the polynomial-time program `verify` accepts no other chain.

<a id="lattices-1-11"></a>

## A5.1.11. `QL.P01.Corollary_24_8`

Corollary 24.8. The canonical filtration of every module lattice, its terms given by any generators, has a string of
at most `(2kn)^(C k²) β^C` bits that the program `verify` of Theorem A accepts.

<a id="lattices-1-12"></a>

## A5.1.12. `QL.P01.Corollary_24_9`

Corollary 24.9. For module lattices of rank at most `k₀`, the set of the semistable ones is in NP ∩ coNP, and so is
the set of triples `(Λ, j, λ²)` with `1 ≤ j ≤ r`, `λ² > 0` and `nd_j(Λ) ≤ λ`.

<a id="lattices-1-13"></a>

## A5.1.13. `QL.P01.Theorem_Ba`

Theorem B (a): list decoding up to the distance `nd_min(Λ)/γ`. The output is `ϱ²` and the list of all `x ∈ Λ` with
`‖t - x‖ ≤ ϱ`.

<a id="lattices-1-14"></a>

## A5.1.14. `QL.P01.Theorem_Bb`

Theorem B (b): approximate SIVP.

<a id="lattices-1-15"></a>

## A5.1.15. `QL.P01.Theorem_Bc`

Theorem B (c): approximate CVP. The output is the point `y` and the number `L²`.

<a id="lattices-1-16"></a>

## A5.1.16. `QL.P01.Theorem_Bd`

Theorem B (d): Gaussian samples.

<a id="lattices-1-17"></a>

## A5.1.17. `QL.P01.Theorem_9_1`

Theorem 9.1: one quantum program solves search Module-LWE with short secret. It is given `q`, `A` and `A s + e` in
`κ` words, so `β = 64 κ`. The bounds for the steps and for «failure» hold on every input. Under the two inequalities,
every output other than «failure» is `p = (s, e)`, except with the printed probability over `A`, `s`, `e`.

<a id="lattices-1-18"></a>

## A5.1.18. `QL.P01.Theorem_C`

Theorem C, the assertions on the program: one quantum program `P` decodes Module-LWE with zero error within
`2^(C ln² m_*) β^C` steps (`Numbers.Computes`). The radius `ϱ` depends on `d`, `m`, `q`, `ω`, `γ₀`, `η` only. On every
instance, whatever the modulus (the text after the theorem), `P` returns the list of all solutions of norm at most `ϱ`,
or generators `(x, y)`, `y ≡ A x`, of a sublattice `W ≠ 0` of `Λ_A^ω` with `nd W ≤ γ₀ ϱ`. Under (Large modulus) and
(Small ratio), `P` returns a list of at most `(1 + 2/v_J)^(J-1)` members with the solution, for `γ₀ > 2` the
solution alone, except with the printed probability: (a) on random instances; (b) on the matrix `A' = -A A₁⁻¹` and the
vector `u' = u + A' u₁` that come from samples `u₁ = A₁ s₀ + s`, `u = A s₀ + e`, conditionally on an invertible `A₁`,
where the secret `s₀` may depend on the other choices; (c) on rounded samples, where for `v = A s + e'` the error is
`e' + χ(v)` and the sample is `v + χ(v)`.

<a id="lattices-1-19"></a>

## A5.1.19. `QL.P01.Theorem_C_invertible`

Theorem C (b), the assertions on `A₁`: if it is invertible, then `s₀ = A₁⁻¹ (u₁ - s)`; a uniform `A₁` is invertible
with probability at least `1/2` for an odd prime `q`, and at least `1/(8 ln^(1/2) 2q)` for every `q ≥ 2`.

<a id="lattices-1-20"></a>

## A5.1.20. `QL.P01.Theorem_Da`

Theorem D (a). For `1 ≤ d < k`, `q ≥ 2` and every matrix `A` over `R/q`, a quantum algorithm computes with zero
error a vector `y ≠ 0` of `R^k` with `A y = 0` modulo `q`, `‖y‖ ≤ Φ_(kn) q^(d/k)` and `‖y‖_∞ ≤ Φ^∞_(kn) q^(d/k)`.
(On coefficient vectors this is the problem `ModuleSIS` of paper 2.)

<a id="lattices-1-21"></a>

## A5.1.21. `QL.P01.Theorem_Db`

Theorem D (b): the densest rank-one submodule in rank two.

<a id="lattices-1-22"></a>

## A5.1.22. `QL.P01.Theorem_D_NTRU`

The text after Theorem D, on NTRU lattices. Let `L` be the saturated rank-one submodule of `M_h` that contains
`(f, g) ≠ 0` (a secret key, for instance), and `nd L < √q`. The program of Theorem D (b) returns `L` on every module
lattice `Λ` that writes `M_h`, up to an isometry `φ`; and a quantum program that is given `q` and `h` computes
generators of `L` with zero error.

<a id="lattices-1-23"></a>

## A5.1.23. `QL.P01.Abstract_smallRanks`

Abstract: the canonical filtration, and SIVP and CVP within factors `O(k n)`.

<a id="lattices-1-24"></a>

## A5.1.24. `QL.P01.Abstract_allNoiseRates`

Abstract: for all large `n`, Mod-GIVP with the factor `γ = √(8 N d) f(n) / α` of Proposition 13.5, for
every noise rate `α` at which `n^e` samples determine the secret with probability `n^(-e')`.

<a id="lattices-1-25"></a>

## A5.1.25. `QL.P01.Abstract_densestSubmodule`

Abstract: in rank two, the densest rank-one submodule `L`, if it is denser than the lattice, as the middle term of a
chain. In an NTRU lattice `M_h` with a key of norm below `√q`, the submodule `L` of the key is the middle term of the
canonical filtration, and `nd L < √q = nd M_h`; so the program of `Theorem_D_NTRU` computes it.

<a id="lattices-1-26"></a>

## A5.1.26. `QL.P01.Abstract_moduleLWE`

Abstract, Module-LWE: for all large `n`, rank `d` and `d` samples, independent coefficients in
`[-σ, σ]`, `σ ≥ 1`, and primes `q` with `K d σ² n ≤ q ≤ 2^n`, the output is `p = (s, e)` or «failure», except with
probability `exp(-n/20)` over the instance.

<a id="lattices-1-27"></a>

## A5.1.27. `QL.P01.Abstract_moduleSIS`

Abstract, Module-SIS: a solution within a factor `O(√(k n))` of the bound `√(k n) q^(d/k)` in
Minkowski's first theorem, for all moduli `q ≥ 2`.

<a id="lattices-1-28"></a>

## A5.1.28. `QL.P01.Theorem_10_1`

Theorem 10.1. Every Euclidean lattice `X` has exactly one chain of primitive sublattices with semistable quotients
of increasing normalized determinants. Isometries of `X` preserve its terms. The chain is the canonical filtration. For
a module lattice of rank `k`, the terms are submodules and `s ≤ k`.

<a id="lattices-1-29"></a>

## A5.1.29. `QL.P01.Corollary_11_4c`

Corollary 11.4 (c), for a Euclidean lattice `X` of rank `r ≥ 1`: `nd_j ≤ λ_j`, `λ_1 ≤ √r nd_1` and
`(2/3) nd_r ≤ η_(1/2)`.

<a id="lattices-1-30"></a>

## A5.1.30. `QL.P01.FiltrationOraclesExist`

There is a filtration oracle; the two statements below hold for every such oracle.

<a id="lattices-1-31"></a>

## A5.1.31. `QL.P01.Statement_listDecoding`

The existence form of Theorem 11.14, which `PaperDetails` states of Construction 11.13: list decoding reduces to
the canonical filtration. Given `(Λ, t, ϱ², J)` in `β` bits, a deterministic program with a filtration oracle returns
the list of all `x ∈ Λ` with `‖t - x‖ ≤ ϱ`, or a sublattice `W ≠ 0` with `nd(W) ≤ v_J ϱ`; if `v_J ϱ < nd_min(Λ)`, it
returns the list, which has at most `(1 + 2/v_J)^(J-1)` members. It takes at most `2^((J+1)²) β^C` steps and asks at
most one query of each ring degree, of rank `k + 1` or at most `2J - 1`.

<a id="lattices-1-32"></a>

## A5.1.32. `QL.P01.Corollary_12_2`

Corollary 12.2: Module-LWE reduces to the canonical filtration. Given `(q, A, u, ω², J, ϱ²)`, a deterministic
program with a filtration oracle returns the list of all solutions `(s, e)` with `‖(ω s, e)‖ ≤ ϱ`, or generators of a
sublattice `W ≠ 0` of `Λ_A^ω = {(ω x, y) : y ≡ A x}` with `nd(W) ≤ v_J ϱ`. The steps and the queries are bounded as in
Theorem 11.14, for `k = d + m`.

<a id="lattices-1-33"></a>

## A5.1.33. `QL.P01.Proposition_13_5a`

Proposition 13.5 (a), for `Λ` of rank `d = Λ.k` and `N = n d = Λ.r ≥ 9`; `F` is the value `f(n)`, and
`γ = √(8 N d) f(n) / α`. If `α ≤ f(n)/√n`, then `γ ≥ √8 N ≥ (3/2) Φ_N`, and a quantum program solves Mod-GIVP within the
steps of Theorem B (b): it computes `N` linearly independent vectors of norm at most `γ η_ε(Λ)`. Here `ε` is any number
in `(0, 1/2]`; the other printed hypotheses on `f`, `α` and `q` are not needed.

<a id="lattices-1-34"></a>

## A5.1.34. `QL.P01.Proposition_13_5b`

Proposition 13.5 (b). If `α > f(n)/√n`, the spherical Gaussian of width `α` is within negligible statistical
distance of the uniform distribution on `K_ℝ / R^∨`, and no algorithm solves M-SLWE from `n^e` samples with probability
`n^(-c)`.

<a id="lattices-1-35"></a>

## A5.1.35. `QL.P01.Theorem_14_1`

Theorem 14.1. One classical program with a sampling oracle is given a lattice `U` of rank `δ ≥ 2` over `𝓞_N` whose
metric is defined over `E_N`, and `0 < η ≤ 1`, in `β` bits; let `m_* = ⌈(2N/η)^(C δ²) 2^(C δ⁴)⌉`
(`rankBound`). For every sampling oracle, every execution that ends returns (`Approximates`) (a) a chain `𝒲` of
terms of the canonical filtration that contains every term at which the slope falls by more than `3η/8`, (b) a
certificate that `p_U ≤ p_𝒲 + 3η/16` (which says that `0` and `U` belong to `𝒲`), and (c) an integral form on `U` that
is nearly a multiple of the metric. (d) The calls have rank at most `m_*` and at most `(m_* β)^C` bits. (e) The
program takes at most `2^(C log² 2N) (m_* β)^C` steps on average if the oracle is Gaussian. The constant `C` may depend
on the constant `c` of the oracle.

<a id="lattices-1-36"></a>

## A5.1.36. `QL.P01.Theorem_25_1a`

Theorem 25.1 (a). For a lattice `U` of rank `δ` over any number field, a shape `ν ≠ 0` and a chain `W` for `ν`:
`∑ a_g deg W_g ≤ μ_max(L_ν(U)) ≤ p_U(ν) + (ln 𝖽(ν)) / 2`. The metrics stand at all complex embeddings; a totally real
field with real forms is the case of real entries (over the real places: `Theorem_25_1a_detailed` in `PaperDetails`).

<a id="lattices-1-37"></a>

## A5.1.37. `QL.P01.Theorem_25_1b`

Theorem 25.1 (b). Over `E_N`, `N = 2^k`, the minimum `t` of `ln ‖φ‖_T` over the integral forms `φ` on `L_ν(U)` has
`2 ∑ a_g deg W_g ≤ 2 μ_max(L_ν(U)) ≤ t ≤ 2 p_U(ν) + ln (4 N³ r³ 𝖽(ν))`, where `r` is the rank of `L_ν(U)`.

<a id="lattices-1-38"></a>

## A5.1.38. `QL.P01.Corollary_15_14`

Corollary 15.14 (soundness). A certificate that `p_U ≤ p_𝒲 + η` proves `p_𝒲 ≤ p_U ≤ p_𝒲 + η`.

<a id="lattices-1-39"></a>

## A5.1.39. `QL.P01.Remark_24_10a`

Remark 24.10, first sentence. Theorem A and Corollary 24.8 hold for the lattices of rank `δ` over `𝓞_N` whose
metrics are defined over `E_N`, with `N` and `δ` in place of `n` and `k`. Theorem A (b): `verify` rejects every chain of
sublattices other than the canonical filtration. Corollary 24.8: the canonical filtration, its terms given by any
generators, has a certificate. Theorem A (a), (c): `find` returns the canonical filtration, by HNF bases, and a
certificate. The constant `C₀` of `verify` and of the certificate does not depend on the constant `c` of the oracle
(Remark 24.7).

<a id="lattices-1-40"></a>

## A5.1.40. `QL.P01.Corollary_25_17`

Corollary 25.17. Over `E_N`, `N = 2^k`, let `δ ≥ 2`, `0 < η ≤ 1`, and let `𝒲` consist of the terms of the canonical
filtration of `U`. For every `m ≥ 1` with `3 ln 2N + (5/4) δ² ln (m + δ) ≤ 2 η m`, and for every
`m ≥ 3 δ² ln (2 δ N / η) / η`, there is a certificate that `p_U ≤ p_𝒲 + η` with the exponent `m`.

<a id="lattices-1-41"></a>

## A5.1.41. `QL.P01.Theorem_26_1a`

Theorem 26.1 (a). `G` is the Gram matrix and the rows of `X` are the short dual vectors. The output is always a set
of lattice points within distance one of `t`, and with probability at least `1 - ε` it holds all of them.

<a id="lattices-1-42"></a>

## A5.1.42. `QL.P01.Theorem_26_1b`

Theorem 26.1 (b): a sample within `ε` of the discrete Gaussian on the dual lattice; and, over every set of gates as
in Definition A.8, a unitary circuit of size `T(m, β)` that prepares the Gaussian state within `ε`. So that the circuit
holds no advice, the classical program `W` writes it from the input in `T(m, β)` steps. An entry of a sample has at most
`β^C'` words (Convention A.9: registers have polynomially many qubits).

<a id="lattices-1-43"></a>

## A5.1.43. `QL.P01.ElementaryGatesExist`

There is a set of gates as in Definition A.8.

<a id="lattices-1-44"></a>

## A5.1.44. `QL.P01.Theorem_26_3`

Theorem 26.3. With `Z = k + ln 2n`, Las Vegas quantum programs compute (a) an integral form `b` on an ideal `𝔪` and
a number `a ≤ C n Z Nm(𝔪)^(-2/n)` with `a ‖x‖²/3 ≤ b(x, x) ≤ a ‖x‖²`, and (b) `n` independent elements of an ideal `I`
with `‖y_i‖ ≤ C n^(3/2) Z^(1/2) rd_K Nm(I)^(1/n) ≤ C n Z^(1/2) rd_K λ₁(I)`, in `k^(log n) T(n, β)` steps on average and
on `T(n, β)` qubits. As `λ₁ ≤ λ_n`, (b) solves SVP and SIVP with the factor `C n Z^(1/2) rd_K` (Table 1). `C'` is the
exponent of `β` in `T`.

<a id="lattices-1-45"></a>

## A5.1.45. `QL.P01.Abstract_ideals`

Abstract: SVP and SIVP on ideals within a factor `n^O(1) rd_K`, here `C n² rd_K`, in quasi-polynomial time, here
`n^(log n) T(n, β)` steps on average, with at most `T(n, β)` qubits held at one time. The `n` elements of `I` are
independent, and their norms are within this factor of `λ₁(I)`; as `λ₁ ≤ λ_n`, this is SVP and SIVP.

<a id="lattices-1-46"></a>

## A5.1.46. `QL.P01.Proposition_30_5`

Proposition 30.5: for an ideal `I` of a subfield `E`, as many independent elements as the degree of `E`, with
`‖y_i‖ ≤ C n Z^(1/2) rd_E λ₁(I)`; steps and qubits as in Theorem 26.3.

<a id="lattices-1-47"></a>

## A5.1.47. `QL.P01.Proposition_30_6`

Proposition 30.6: Gaussian samples from ideals. `I₀` computes an advice string, with steps and qubits as in
Theorem 26.3. Given this and `s² ≥ C n Z (n + ln(1/ε)) rd_K² Nm(I)^(2/n)`, `I₁` returns a sample within `2 ε` of
`D_(I,s,u)`, always in `T(n, β)` steps and on `T(n, β)` qubits, where `β` does not count the advice string.

<a id="lattices-1-48"></a>

## A5.1.48. `QL.P01.Theorem_31_1`

Theorem 31.1: orthogonal decomposition. The output is a matrix `U ∈ GL_m(ℤ)` with `Uᵀ G U` block diagonal and the
number of the block of each column. With probability at least `1 - ε` the blocks are the indecomposable summands and, if
`G = Bᵀ B` with `B ∈ GL_m(ℤ)`, then `Uᵀ G U = 1` and `B U` is a signed permutation matrix.

<a id="lattices-1-49"></a>

## A5.1.49. `QL.P01.Theorem_31_2a`

Theorem 31.2 (a): the indecomposable orthogonal summands of `L` that lie in `N`, given full-rank sets in `L` and in
`N♯` whose Gram-Schmidt norms `R₁`, `R₂` have squares at most `R₁sq`, `R₂sq`; `R = max(1, R₁ R₂)`.

<a id="lattices-1-50"></a>

## A5.1.50. `QL.P01.Theorem_31_2b`

Theorem 31.2 (b): the same without the full-rank sets.

<a id="lattices-1-51"></a>

## A5.1.51. `QL.P01.Theorem_31_4`

Theorem 31.4: `O(L; 𝔮)` is a finite `2`-group (35.3 (c)); generators, given full-rank sets as in 31.2 (a) and
generators (printed: a basis) of a subgroup `𝔮` of `𝔯` with (31.2); the sets `Ω_i` are given as lists.

<a id="lattices-1-52"></a>

## A5.1.52. `QL.P01.Theorem_31_5`

Theorem 31.5: for integral lattices of rank `m = u e`, `e = 2^a`, on which a root of unity of order `2 e` acts by
`Z` and `Z'`, linear isometries `φ_i : Λ → Λ'` and `α_j : Λ → Λ` that describe all linear isometries.

<a id="lattices-1-53"></a>

## A5.1.53. `QL.P01.Abstract_moduleIsometries`

Abstract (module-LIP), and the first paragraph of Section 31: for modules of rank `u ≤ log m` as in Theorem 31.5, a
linear isometry or `none`, in `m^(O(log m)) β^C` steps; with probability at least `1 - ε`, `none` only if there is no
linear isometry.

<a id="lattices-1-54"></a>

## A5.1.54. `QL.P01.Corollary_39_8`

Corollary 39.8. Let `A` be a connected CM-order with the basis `b` and the conjugation `bar`, acting by `ρ` on the
lattice `ℤ^m` with the Gram matrix `G`. If this is isometric to `A^u` with the form `∑ Tr(x_i ȳ_i)`: the matrix `Φ` of
an `A`-linear isometry in the basis `b`, with probability at least `1 - ε`, in `T_u(m, β)` steps and quantum space
`T_1(m, β)`.

<a id="lattices-1-55"></a>

## A5.1.55. `QL.P01.Theorem_31_7a`

Theorem 31.7 (a): `P(X♯, X)` is a `2`-subgroup of `O(X)` that isometries carry along (so it is normal);
generators.

<a id="lattices-1-56"></a>

## A5.1.56. `QL.P01.Theorem_31_7b`

Theorem 31.7 (b): if `P(X♯, X)` spans the endomorphisms, all isometries `X → X'` (none unless the ranks agree).

<a id="lattices-1-57"></a>

## A5.1.57. `QL.P01.Theorem_31_7c`

Theorem 31.7 (c): the hypothesis of (b) holds for Barnes-Wall lattices of rank `n = 4^j ≥ 4` with
`X♯/X ≅ 𝔽₂^(n/2)`.

<a id="lattices-1-58"></a>

## A5.1.58. `QL.P01.BarnesWallLatticesExist`

For each rank `4^j ≥ 4` there is a lattice as in 31.7 (c) (Lemma 41.5).

<a id="lattices-1-59"></a>

## A5.1.59. `QL.P01.Abstract_barnesWall`

Abstract, and the text after Theorem 31.7: all isometries `X → X'`, hence search LIP, for Barnes-Wall lattices `X`
of rank `4^j` in any scaling, within the bounds of Theorem 31.7 (b).

<a id="lattices-1-60"></a>

## A5.1.60. `QL.P01.Theorem_38_3a`

Theorem 38.3 (a): short dual vectors and a dual basis of Gram-Schmidt norm at most `12 m`.

<a id="lattices-1-61"></a>

## A5.1.61. `QL.P01.Theorem_38_3b`

Theorem 38.3 (b): all lattice points within distance `1 - τ` of `t`, in polynomial quantum space.

<a id="lattices-1-62"></a>

## A5.1.62. `QL.P01.Theorem_38_3c`

Theorem 38.3 (c): a sample of the discrete Gaussian on the dual lattice. And, over every set of gates as in
Definition A.8, a unitary circuit that prepares the Gaussian state.

<a id="lattices-1-63"></a>

## A5.1.63. `QL.P01.Theorem_38_3d`

Theorem 38.3 (d): the indecomposable unimodular summands, in `(k m)^(log R₁²) β^C` steps (for `R₁ = 12 m` in
`T_k(m, β)` steps, which is less) and in polynomial quantum space.

<a id="lattices-1-64"></a>

## A5.1.64. `QL.P01.Corollary_38_4`

Corollary 38.4: the Gaussian sampler with the bound `T₁`, under (Width for radius `1/√2`). As in Corollary 1.5,
the advice string is a set of short dual vectors.

<a id="lattices-1-65"></a>

## A5.1.65. `QL.P01.Theorem_38_5`

Theorem 38.5, for a number field `K` of degree `n` that is Galois over a totally real subfield and has `k` complex
conjugations; `Z = k + ln 2n`. Las Vegas programs compute (a) an integral form on an ideal `𝔪` that lies between
`a ‖x‖²/3` and `a ‖x‖²` for a number `a ≤ C n Z Nm(𝔪)^(-2/n)`, (b) `n` independent elements of an ideal `I` of norm at
most `C n Z^(1/2) rd_K λ₁(I)`, (c) for an ideal of a subfield, as many as its degree, with its root discriminant in
the bound, and (d) an advice string, from which `I₁` samples discrete Gaussians on `I`. They take `k^(log n) T₁(n, β)`
steps on average, `I₁` always at most `T₁(n, β)` steps, and the quantum space is `T₁(n, β)`, which also bounds
the number of qubits of Definition A.8.

<a id="lattices-1-66"></a>

## A5.1.66. `QL.P01.Abstract_lowerBoundsFail`

Section 31.4, second half: the bound for search LIP fails for `ℤ^n`, that for distinguishing
LIP for `2ℤ^m ⊥ 3ℤ^m` and `ℤ^m ⊥ 6ℤ^m`, each by one program for all `c` and all bounds `n^a` for the length of the
input.

<a id="lattices-1-67"></a>

## A5.1.67. `QL.P01.Statement_smallerBounds`

Table 31.1: if `β` is bounded by a fixed polynomial in `m`, then `T_k(m, β) < T(m, β)` for `1 ≤ k ≤ m + 1` and all
large `m`, whatever the two exponents of `β` are.

<a id="lattices-1-68"></a>

## A5.1.68. `QL.P01.Theorem_40_3a`

Theorem 40.3 (a): `P` is a `2`-group; generators of `P`, and an isometry that commutes with `π`, `π'` and maps the
flag `(V_i)` onto a given flag `(V'_i)`, or «none».

<a id="lattices-1-69"></a>

## A5.1.69. `QL.P01.Theorem_40_3b`

Theorem 40.3 (b): isometries `φ_i` that map the flag to distinct flags, and elements of `P`; with probability at
least `1 - ε` these generate `P`, and every isometry that commutes with `π`, `π'` is `φ_i α` for exactly one `i` and
`α ∈ P`.

<a id="lattices-1-70"></a>

## A5.1.70. `QL.P01.Theorem_40_3c`

Theorem 40.3 (c): `P₁` is a `2`-group; generators of `P₁`, and an isometry that commutes with `π`, `π'` and induces
a given isomorphism `Λ/πΛ → Λ'/π'Λ'`, or «none». The isomorphism is given by a matrix `Θ` that induces it.

<a id="lattices-1-71"></a>

## A5.1.71. `QL.P01.Proposition_42_1`

Proposition 42.1: for `G₁ = Uᵀ G₂ U` and `c ≥ 3`, the form `b` is integral on `𝖬 = {(u, w) | w ≡ U u mod c}`, and
`𝖬` is the orthogonal sum of the graph of `U`, with the form `G₁`, and of the `(-(c - 1) z, U z)`, with the form
`(c - 1) G₁`.

<a id="lattices-1-72"></a>

## A5.1.72. `QL.P01.Corollary_42_4`

Corollary 42.4: the output of Theorem 31.1 for an integer Gram matrix, in polynomial quantum space, if the
Gram-Schmidt norm of the standard basis is at most `√g`.

<a id="lattices-1-73"></a>

## A5.1.73. `QL.P01.Corollary_42_6a`

Corollary 42.6 (a): for the Construction A lattice `L` of a code with trivial hull, an isometry `L → L'` or `none`;
with probability at least `1 - ε`, `none` only if there is no isometry. The program is given `q`, not the code.

<a id="lattices-1-74"></a>

## A5.1.74. `QL.Minimal.RotationTheorem`

One quantum program finds an orthonormal basis of every rotation of `ℤ^m`, given by a Gram matrix of `β` bits, for
every rank `m`, in time `2^(O(log² m)) β^(O(1))`.

<a id="lattices-1-75"></a>

## A5.1.75. `QL.Minimal.UnitVectorsFromGramTheorem`

One quantum program writes `rank` rows among which, up to sign, are all vectors of norm one, for every integral
lattice of every rank, in time `2^(O(log² rank))` times a polynomial in the length of the input.

<a id="lattices-1-76"></a>

## A5.1.76. `QL.Minimal.ModuleSISTheorem`

One quantum program, told the degree and the shape of the matrix, finds a nonzero kernel vector of norm at most
`normBound` for every matrix in time `2^(O(columns⁸ log² n))`, for all shapes with more columns than rows, all powers
of two `n ≥ 32` and all moduli `q ≤ 2ⁿ` above the bound (so that `(q, 0, …, 0)` is no solution).

<a id="lattices-1-77"></a>

## A5.1.77. `QL.Minimal.ModuleLWEGeneral.AllRanksTheorem`

One program and one constant `C` for all admissible numbers and samplers: the program halts on every input within
`time C` steps and qubits, and it finds `s` with probability at least `(1 - badFraction) / 2`, over a uniform instance
and its own coins and measurements.

<a id="lattices-1-78"></a>

## A5.1.78. `QL.Minimal.ModuleLWETheorem`

One quantum program, told the degree and the shape of `A`, finds the secret for all matrices `A` but a fraction
`2^(-n / (240 rank))` and, at these, for every `s` and `e`, in time `2^(O(rank⁸ log² n))`, for all ranks, all powers of
two `n` that are large for the rank, all noise bounds and all moduli `11 rank noise² n ≤ q ≤ 2ⁿ`.

<a id="lattices-1-79"></a>

## A5.1.79. `QL.Minimal.MLDSALike.KeyRecoveryInFamiliesTheorem`

One quantum program, told the degree and the number of rows, which determines the parameter set, finds `s₁` for all
coins of key generation but a fraction `2^(-n / 2^15)`, in time `2^(O(log² n))`, for all parameter sets, all powers of
two `n ≥ 2^30` and all primes `32736 n ≤ q ≤ 2ⁿ` (the standard has `8380417 = 32736 · 256 + 1`).

<a id="lattices-1-80"></a>

## A5.1.80. `QL.Minimal.MLKEMLike.KeyRecoveryInFamiliesTheorem`

One quantum program, told the degree and the rank, which determines the parameter set, finds the secret key for all
coins of key generation but a fraction `2^(-n / 2^17)`, in time `2^(O(log² n))`, for all parameter sets, all powers of
two `n ≥ 2^29` and all primes `13 n ≤ q ≤ 2ⁿ` (the standard has `3329 = 13 · 256 + 1`).

<a id="lattices-1-81"></a>

## A5.1.81. `QL.Minimal.MLKEMLike.MessageRecoveryInFamiliesTheorem`

One quantum program, told the degree and the rank, finds every message, each for all coins of key generation and
encryption but a fraction `2^(-n / 2^19)`, in time `2^(O(log² n))`, for all parameter sets, all powers of two
`n ≥ 2^30`, all primes `13 n ≤ q ≤ 2ⁿ` and all `uBits ≤ n` that compress `u` no more than the standard does.
