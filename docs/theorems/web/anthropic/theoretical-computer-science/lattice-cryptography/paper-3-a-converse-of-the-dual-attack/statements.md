# A5.3. A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small noise rates: statements

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.3](README.md)

Formal statements and proofs: [`lean.md`](lean.md).

<a id="lattices-3-01"></a>

## A5.3.1. `QL.P03.Theorem_A`

Theorem A. From a distinguisher `D` with advantage `δ` for Gaussian noise of width `τ` modulo `L = B ℤⁿ`, a quantum
algorithm finds a nonzero vector of `L*` of norm at most `C √n ln(2n/δ) / τ` with probability `1/2`, with at most
`C n⁷ δ⁻¹ ln³(2n/δ)` coherent calls, in time linear in `1/δ` and, up to a power of `log |D|`, in the size of `D`. The
bounds for the calls and the time hold for every distinguisher (`finds 0`).

<a id="lattices-3-02"></a>

## A5.3.2. `QL.P03.Abstract_converse`

The converse of Theorem A (abstract, Section 5.1). From `B`, a nonzero `d ∈ L*` and `p` in unary, a distinguisher
is computed in polynomial time. Its advantage at every width `τ` is `exp(-π τ² ‖d‖²) / 2` up to the rounding error
`(π ‖Bᵀ d‖₁ + 4) 2^(-p)`; it is inverse polynomial if `‖d‖ ≤ c √(ln n) / τ` and `p` is large enough.

<a id="lattices-3-03"></a>

## A5.3.3. `QL.P03.Abstract_Regev`

The second result of the abstract, as Remark 12.3 states it. With Regev's parameters (`q` prime in `[n², 2n²]`,
`m = ⌈(1 + t)(n + 1) log q⌉`, `α = 1/(√n ⌈log n⌉²)`) and for large `n`, from a circuit that breaks the cryptosystem with
advantage `n^(-c)` a quantum program solves CVP in rank `n - 1` within `O(n^(3/2) ln⁴ n)`, with probability
`1 - 2^(-n)` and in polynomial time. It is also given `n`, `m`, `q` and, in unary, `c`.

<a id="lattices-3-04"></a>

## A5.3.4. `QL.P03.Theorem_B`

Theorem B. From a `δ`-solver or a `δ`-distinguisher for LWE with a modulus `q = 2^l`, a quantum algorithm solves
SIVP in rank `n` within `C n^(5/4) √ℓ α^(-1/2)`, if `α q ≥ Q` and `n ≤ ξ (k l / log (Q/α) - C √n)`, where
`ℓ = ln (n m/δ)` and `Q = C n^(5/2) √(ℓ ln n)`. It makes at most `(n m/δ)^C` coherent calls.

<a id="lattices-3-05"></a>

## A5.3.5. `QL.P03.Theorem_C`

Theorem C. A classical polynomial-time algorithm is given `N` samples of LWE, truncated to `p ≥ log (C N/α)` digits,
and a solution `z` of `SIVP_γ` for `Λ^⊥(A)` whose law `Z A`, given the samples, depends on `A` only. It finds every
secret `s` except with probability `ε + 2^(-N/8)`, if `1/α ≥ C γ √(N ln (N/ε)) q^(k/N)`, `N ≥ C`, `k ≤ 3N/4`,
`q^(k/N) ≥ C √N` and `log q ≤ 2^N`.

<a id="lattices-3-06"></a>

## A5.3.6. `QL.P03.Theorem_20_1`

Theorem 20.1, the equivalence of the title. Let `q = 2^l`, `log (1/α) ≥ C log k` and
`log (1/α) + C log k ≤ l ≤ k^K`. In all ranks `n` between `N_*/K` and `K N_*`: (a) SIVP within `2^((1+ε) ϑ n)` from a
`δ`-solver or a `δ`-distinguisher for LWE with `m ≤ k^K` samples, `δ ≥ k^(-K)`; (b) a solver for LWE with `⌈N_*⌉`
samples from a solver for SIVP within `2^((1-ε) ϑ n)`; (c) a solver for LWE with parameters `(k', q', α')`,
`ϑ' ≥ (1+ε) ϑ`, and some number `m' ≤ 5 K N_*` of samples from a circuit as in (a). With `K + 1` for `K` and
`m = ⌈N_*⌉`, (a) and (b) concern the same problem (for `N_* ≤ m ≤ k^(K+1)`: `Equivalence_of_LWE_and_SIVP` in
`PaperDetails/P03`). `C₀` is the constant in the number of digits. Each algorithm calls the circuit at most `k^C` times
and runs in time polynomial in `k`, the bit lengths and the size of the circuit; in (b) the circuit need only be correct
on instances of bit length at most `k^C`.

<a id="lattices-3-07"></a>

## A5.3.7. `QL.P03.Corollary_18_9`

Corollary 18.9. From a solver for `SVP_γ` in rank `n + 1` on instances of bit length at most `b`, a quantum
algorithm solves SIVP within `C n √γ` in rank `n`. It makes at most `C n²` calls and a number of further steps that is
polynomial in the bit lengths of the basis and of `γ`. As in Fact 2.2, these steps touch only the `b` input and `C b³`
output qubits that are read, to which the registers of `V` are cut.

<a id="lattices-3-08"></a>

## A5.3.8. `QL.P03.Abstract_exponents`

The last result of the abstract. A polynomial-time black-box reduction to a rank of at most `n + d`, for `n ≥ n₀`
and all rational `γ ∈ [n^c, 2^n]`, from SVP within `n^a γ^θ` to `SIVP_γ` with `θ < 2`, or from SIVP within `n^a γ^θ` to
`SVP_γ` with `θ < 1/2`, gives quasi-polynomial quantum time for SVP within polynomial factors, and also for SIVP, as in
Theorem 21.2. The solver takes instances of the ranks in a set `R(n, γ)`: one rank, or all ranks up to `n + d`.

<a id="lattices-3-09"></a>

## A5.3.9. `QL.P03.Theorem_5_1`

Theorem 5.1, parts (a), (b), (c). The integer `κ(n, δ) = O(ln(2n/δ))` is computed in polynomial time from `n` in
unary and `δ`. Except with probability `ε`, the first program `P₁` returns a short dual vector, or a sublattice with a
matrix as in (b) and a bit string with which the second program `P₂` decodes as in (c); `H` computes `h` from this
string. Both run the distinguisher at most `u^C` times, where `u` is the sum of `n`, `⌈1/δ⌉` and the number of binary
digits of `⌈1/ε⌉`, for every distinguisher; `P₂` on every string that `P₁` can return. `P₁` is told `u`, and `P₂` is
told `u + p`; both run in time polynomial in this number and the bit length of their input. A run costs the words of
the query and of the answer. The law of the answer on the grid point `y` is `a y`; for a circuit `D`, `a` is
`circuitAnswer D (digits p)`.

<a id="lattices-3-10"></a>

## A5.3.10. `QL.P03.Corollary_5_2`

Corollary 5.2. From a distinguisher for LWE with the fixed matrix `A`, a quantum algorithm finds `x ≠ 0` with
`Aᵀ x ≡ 0 mod q` and `‖x‖ ≤ C √m ln(2m/δ) / α` with probability `1/2`, with at most `C m⁷ δ⁻¹ ln³(2m/δ)` coherent
calls. The time is as in Theorem A.

<a id="lattices-3-11"></a>

## A5.3.11. `QL.P03.Corollary_12_1`

Corollary 12.1. From a distinguisher for decision LWE (a) or for encryptions in Regev's cryptosystem (b), quantum
programs approximate the filtration by minima in rank `n` and solve CVP in rank `n - 1` within
`γ = C √(n m log (n m/(α δ))) log (m/δ) / α`, with probability `1 - 2^(-n)` and in time polynomial in the bit length of
the input, the size of the circuit, `m`, `1/δ` and `1/α`. A shortest of the vectors that approximate the filtration
solves SVP (`Corollary_12_1_for_SVP` in `PaperDetails/P03`).

<a id="lattices-3-12"></a>

## A5.3.12. `QL.P03.Proposition_13_1`

Proposition 13.1. For `n ≥ 6` there are a lattice `L ⊂ ℝⁿ` with a basis `b`, a width `τ` and an acceptance function
on `ℝⁿ/L` (Borel, with values in `[0, 1]`, periodic) with advantage at least `0.72` at width `τ`, such that all nonzero
vectors of `L*` have norm at least `0.07 √n / τ`.

<a id="lattices-3-13"></a>

## A5.3.13. `QL.P03.Proposition_16_5`

Proposition 16.5. From a solver or a distinguisher for LWE with `q = 2^l`, a quantum algorithm approximates the
filtration by minima within `C n^(3/2) ℓ / α`, if `α q ≥ C n √ℓ` and `n log (C n √ℓ/α) ≤ k l`, where
`ℓ = ln (n m/δ)`. It makes at most `(n m/δ)^C` coherent calls. For search SVP within the same factor, as Section 14.1
presents the result, see `Proposition_16_5_detailed` in `PaperDetails/P03`.

<a id="lattices-3-14"></a>

## A5.3.14. `QL.P03.Overview_moduli`

The sentence of the Overview on moduli that are not powers of two, which is the last claim of Remark 18.7. Theorem B
holds for all moduli `q`, with `log (q/n)` in place of `l` and `α q ≥ n Q` in place of `α q ≥ Q`.

<a id="lattices-3-15"></a>

## A5.3.15. `QL.P03.Corollary_18_10`

Corollary 18.10. Let `V` solve SIS with the norm bound `β` with probability `δ`, and let `α ∈ [1/(5β), 1/(4β)]`. (a)
A distinguisher for LWE with advantage `δ/C₀`, which reads `⌈log (25 m/α)⌉` digits and has one output bit, is computed
from `V` in polynomial time (`m` in unary). (b) Under the hypotheses of Theorem B with `δ/C₀` in place of `δ`, a quantum
algorithm solves SIVP within `C n^(5/4) √(β ln (n m/δ))`, with the same `C` as in these hypotheses.

<a id="lattices-3-16"></a>

## A5.3.16. `QL.P03.Corollary_19_4`

Corollary 19.4. In rank `N = ⌈N_*⌉`, a classical polynomial-time program that runs a solver `𝒪` for `SIVP_γ`,
`γ = α^(-1/2) / (C √(N ln N))`, at most three times, each time on a basis of a lattice of rank `N`, is a `1/2`-solver
for `LWE_(k,N,q,α)`, in the printed range of the parameters and for `p ≥ log (C N/α)` digits; `W x` is the law of its
output on the samples `x`. With the algorithm of Theorem C: `Corollary_19_4_detailed` in `PaperDetails/P03`.

<a id="lattices-3-17"></a>

## A5.3.17. `QL.P03.Proposition_20_4`

Proposition 20.4. From a solver for SIVP within `2^f` in rank `N`, a quantum algorithm, given an integer
`f₀ ∈ [f, f + 2]`, solves SIVP within `2^((1+ε) f n/N)` in all ranks `r ≤ n`, with probability `1 - 2^(-r)` as in
Definition 20.2; calls and time are as in Theorem 20.1, with `N` for `k`.

<a id="lattices-3-18"></a>

## A5.3.18. `QL.P03.Theorem_21_2`

Theorem 21.2. A reduction linear in the number of gates from SIVP to SIVP that changes the rank `n` by at most the
factor `c` and lowers the ratio `(log γ)/n` by the factor `1 - ε`, up to a factor `poly(n)` in `γ`, for all parameters
in the range of `ImprovesSIVP`, gives quasi-polynomial quantum time for SIVP and SVP within polynomial factors.

<a id="lattices-3-19"></a>

## A5.3.19. `QL.P03.Corollary_21_3`

Corollary 21.3, for `n ≥ n₀` and `γ = 2^f` with `c log n ≤ f ≤ K n`. A reduction linear in the number of gates (a)
from SVP within `n^c γ^θ` to `SIVP_γ` or `GapSVP_γ`, `θ K < 2`, or (b) from SIVP within `n^c γ^θ` to `SVP_γ`,
`2 θ K < 1`, in a rank of at most `K n + c`, gives one as in Theorem 21.2, and so the conclusion of that theorem. The
given solver takes instances of the ranks in a set `R(n, f)`: one rank, or all ranks up to `K n + c`; for GapSVP every
`(B, d)` with `d > 0` is an instance. A reduction from `SVP_γ` to `SIVP_γ` or `GapSVP_γ` in the same rank, the second
question of the Overview, has `θ = K = 1` (`Reduction_in_the_same_rank` in `PaperDetails/P03`).
