# A5.2. Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP: statements

[Web catalog](../../../../README.md) › [Anthropic](../../../README.md) › [Theoretical computer science](../../README.md) › [A5](../README.md) › [A5.2](README.md)

Formal statements and proofs: [`lean.md`](lean.md).

<a id="lattices-2-01"></a>

## A5.2.1. `QL.P02.Theorem_A`

Theorem A: with an oracle for SIS of success probability at least `δ` and `q ≥ C β √(n log n)`, two classical
algorithms succeed with probability at least `1 - 2^(-n)`. (a) In rank `n`, independent lattice vectors such that every
sublattice `L' ≠ 0` lies in the span of those of norm at most `C β √n η_ε(L')`, `ε = (δ / (n m))^C`; they approximate
the filtration by minima within `C β √(n log (n m / δ))`. (b) CVP in rank `n - 1` within `C β √(n log (n m β / δ))`.
The time bounds hold for every oracle.

<a id="lattices-2-02"></a>

## A5.2.2. `QL.P02.Abstract_SIS`

Abstract, second sentence, and the text after Definition 1.2: search SVP, and also SMP, SIVP and SAP, reduce to SIS
with the hypotheses and the factor of Theorem A (a). For CVP see Theorem A (b).

<a id="lattices-2-03"></a>

## A5.2.3. `QL.P02.Theorem_B`

Theorem B, all in rank `n`: (a) SIVP from Hermite-SVP for a random lattice or its dual, with at most `C n²/δ`
non-adaptive queries; (b) the filtration by minima, and SVP, from a solver for SIVP; (c) the filtration from
Hermite-SVP for a random lattice. Each program is given only the numbers of its part.

<a id="lattices-2-04"></a>

## A5.2.4. `QL.P02.Abstract_random_lattices`

Abstract, last paragraph: SIVP within `C √n g` and search SVP within the factor of Theorem B (c) reduce to
Hermite-SVP within `g` on random lattices of rank `n`.

<a id="lattices-2-05"></a>

## A5.2.5. `QL.P02.Theorem_C`

Theorem C: given a `δ`-solver or a `δ`-distinguisher for `LWE_(k,m,q,α)` with `α q ≥ 2 √n` and `n ≤ k` as a circuit,
with copies of its quantum advice, a quantum algorithm finds with probability at least `1 - 2^(-n)` independent lattice
vectors such that every sublattice `L' ≠ 0` lies in the span of those of norm at most `(C n / α) η_ε(L')`, where
`ε = (δ / (n m ln (2/α)))^C`; as in Table 2, they approximate the filtration by minima in rank `n` within
`C n √(log (n m ln (2/α) / δ)) / α`. The time is polynomial in `m/δ` and the length of the input.

<a id="lattices-2-06"></a>

## A5.2.6. `QL.P02.Abstract_LWE`

Abstract, third sentence: search SVP reduces quantumly to search and decision LWE, with the hypotheses, the
probability and the time of Theorem C and its factor for the filtration by minima.

<a id="lattices-2-07"></a>

## A5.2.7. `QL.P02.Corollary_18_2`

Corollary 18.2: given a circuit that solves `GapSVP_γ` in rank `m + 1` on the instances of polynomial bit length, a
quantum algorithm approximates the filtration by minima in rank `n` within `O(n √(m log m) γ)`, in time polynomial in
`m` and the length of the input. For `γ ≤ n^c` one can take `m = O_c(n)`, here a multiple of `n`, and the factor is
`O_c(n^(3/2) √(log n) γ)`. The circuit may have advice.

<a id="lattices-2-08"></a>

## A5.2.8. `QL.P02.Abstract_GapSVP`

Abstract, last paragraph: for `γ ≤ n^c`, search SVP within `O_c(n^(3/2) √(log n)) γ` reduces quantumly to
`GapSVP_γ` in rank `m + 1 = O_c(n)`. The number `m` and the circuit are given, as in Corollary 18.2.

<a id="lattices-2-09"></a>

## A5.2.9. `QL.P02.Statement_minimaFiltrationSolves`

After Definition 1.2: ordered by their norms, vectors that approximate the filtration by minima within `γ` solve
`SMP_γ` and `SIVP_γ`, and the first one solves `SVP_γ`; a shortest one outside a subspace solves `SAP_γ`.

<a id="lattices-2-10"></a>

## A5.2.10. `QL.P02.Corollary_9_1ab`

Corollary 9.1 (a), (b) and the last claim, for `q` prime to 3 and `2^(m-1) ≥ 4 m q^n`: the minima of `Λ^⊥(A)`; an
oracle that solves `SVP_γ` on `Λ^⊥(A)` for a uniform `A`, or Hermite-SVP within `γ √m`, is an oracle for SIS with
`β² = ⌊9 γ² m⌋`; if `q ≥ C γ √(m n log n)`, with it the filtration by minima in rank `n` and CVP in rank `n - 1` are
found within `C γ √(m n log (n m γ / δ))`.

<a id="lattices-2-11"></a>

## A5.2.11. `QL.P02.Corollary_9_1c`

Corollary 9.1 (c) and the last claim with `δ = 1/2`, for numbers as in (a), (b): a solver for SVP, SIVP, SMP, SAP or
CVP within `γ` in rank `m` yields, with at most `m` queries and in polynomial time, an oracle for SIS with
`β² = ⌊9 γ² m⌋` and success probability at least `1/2`; if `q ≥ C γ √(m n log n)`, with the solver the filtration in
rank `n` and CVP in rank `n - 1` are found within `C γ √(m n log (2 n m γ))`.

<a id="lattices-2-12"></a>

## A5.2.12. `QL.P02.Corollary_9_1_parameters`

After Corollary 9.1, with the parameters of the Overview: for `γ` and `1/δ` polynomial in `n` its hypotheses hold
for some `m = O(n log n)` and `q ≤ poly(n)`, and the factor is `O(γ n log n)`.

<a id="lattices-2-13"></a>

## A5.2.13. `QL.P02.Theorem_10_2`

Theorem 10.2: Theorem A (a) for module lattices and Module-SIS over `ℤ[x]/(x^N + 1)`, where `N = 2^a` and `q` is a
prime power.

<a id="lattices-2-14"></a>

## A5.2.14. `QL.P02.Theorem_11_1`

Theorem 11.1: every modulus `q > β`, for an oracle whose solutions have entries of absolute value at most `β_∞`.

<a id="lattices-2-15"></a>

## A5.2.15. `QL.P02.Corollary_11_2`

Corollary 11.2: the same with an oracle that finds collisions of Ajtai's function, for `q² > m`.

<a id="lattices-2-16"></a>

## A5.2.16. `QL.P02.Corollary_11_2_parameters`

After Corollary 11.2, with the parameters of the Overview: for the least `q ≥ 2` with `q² ≥ 2 ⌈2 n log q⌉` and
`m = ⌈2 n log q⌉` we have `q = Θ(√(n log n))`, every matrix has a collision, and the factor is `O(n log n)` if `1/δ`
is polynomial in `n`.

<a id="lattices-2-17"></a>

## A5.2.17. `QL.P02.Proposition_13_5`

Proposition 13.5: let `ℒ ∼ 𝒲_n` and let `T` be independent with the Gaussian density of width `2^(-6n)`. Then
`‖T - Id‖ ≤ 2^(-5n)` except with probability `e^(-3^n)`, and `T⁻¹ S⁻¹ ℒ` is within `2^(-4n)` of a lattice that is
Haar-random up to scaling and whose determinant `τ` has the density `ω(τ) / (τ ln 2)`. Here `μ` is the law of
Haar-random lattices, and `point Λ` is the determinant and the class of `Λ`, which a lattice of rank `n` determines.

<a id="lattices-2-18"></a>

## A5.2.18. `QL.P02.Corollary_16_4`

Corollary 16.4: worst-case SIVP within `C n γ` from SIVP within `γ` on random lattices.

<a id="lattices-2-19"></a>

## A5.2.19. `QL.P02.Corollary_16_6`

Corollary 16.6: for `δ ≥ 2^(3-n)`, SIVP within `C √n g` from an oracle that succeeds on all perturbed Haar-random
lattices, after at most `C n²/δ` queries, which are bases of bit length polynomial in `n`.

<a id="lattices-2-20"></a>

## A5.2.20. `QL.P02.Theorem_17_2`

Theorem 17.2: from primal-dual pairs, vectors that approximate the filtration by minima and the smoothing
filtration relative to `ε = (δ/n)^C` (Definition 3.8).

<a id="lattices-2-21"></a>

## A5.2.21. `QL.P02.Corollary_17_5`

Corollary 17.5: CVP within `C γ⁴ n^(7/2) log n` in rank `n` reduces to SIVP in rank `n + 1`; the five problems
reduce to each other, with the rank raised by at most one and the factor `γ` replaced by `(n γ)^e`. The reductions
succeed with probability `2/3`, as the solvers do.

<a id="lattices-2-22"></a>

## A5.2.22. `QL.P02.Theorem_18_1`

Theorem 18.1, with the hypotheses and the number `ε` of Theorem C: for `n ≥ C' ln (n m ln (2/α) / δ)` and `s > 0`, a
quantum algorithm finds a basis `U` of a primitive sublattice between `L_(s)` and `L_(C' √n s / α)`, and as many
independent vectors `V` of it of norm at most `(C' n / α) s`.

<a id="lattices-2-23"></a>

## A5.2.23. `QL.P02.Proposition_23_1a`

Proposition 23.1 (a), with the number `ε` of Theorem C and the hypotheses of Theorem 18.1: for `q ≥ 2^(n/2)` and a
`δ`-distinguisher `T` that is given as an oracle, a classical algorithm finds a sublattice as in that theorem, in time
polynomial in `m/δ`, `k + p` and the length of the input.

<a id="lattices-2-24"></a>

## A5.2.24. `QL.StandardGatesExist`

There is a standard set of gates.
