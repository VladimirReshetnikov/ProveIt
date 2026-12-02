# GRH formalization ledger

This ledger tracks the Lean formalization, inside this library, of the iPRA proof of
Dirichlet GRH planned in the research report
[`Logic/PrimitiveRecursiveArithmetic/docs/grh_ipra_translation`](../docs/grh_ipra_translation/)
(`report.tex`, with the obligation table `provenance/obligations.tsv`). The target is the
closed judgment

    Prf PRAAx [] RiemannIPRA.GRH

for the literal sentence `RiemannIPRA.GRH` of
[`AnalyticNumberTheory/Riemann/Hypotheses`](Lean/IPRADerivations/AnalyticNumberTheory/Riemann/Hypotheses.lean).
That sentence states that for all `d₀, t` the compiled excess `excess(d₀, 0, 0, 1, t)` is zero.
With `m = d₀ + 1`, `n = t + 100`, `A_m(y)` the compiled prime product and `b` the binary
logarithm, this says that `|b(A_m(2n)) − 2 b(A_m(n))|² ≤ n A²` for the compiled allowance `A`.

The modules live in
[`Lean/IPRADerivations/AnalyticNumberTheory/GRH`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/),
namespace `LeanProofs.IPRA.AnalyticNumberTheory.GRH`. They reuse `Core` and `Foundations`
wherever a statement already exists there. The standalone files under the report's
`formal/lean/` were checked against a `Std`-only reconstruction of the library. Here they are
replaced by modules checked against the library itself.

**Checked** means an ordinary `Prf PRAAx` derivation (or a Lean theorem about such
derivations) with the axiom report `propext`, `Classical.choice`, `Quot.sound`.
**Open** means that no derivation exists yet. The obligation identifiers are those of the report.

## The current reduction

The strongest endpoint so far is `GRH/ProgressionEndpoint.grh_of_progression_bounds`:

    largeRange ⟶ progForward,  largeRange ⟶ progBackward   ⊢   Prf PRAAx [] RiemannIPRA.GRH

Its premises are inequalities about the products `P(y; r)` of the primes `p ≤ y`, `p ≡ 1 (mod r)`,
over the divisors `r ∣ m` with the weights `φ(r)`, `F_m(y) = Π_{r ∣ m} P(y; r)^φ(r)`, with the higher prime
powers moved into an explicit error `E_m(y) = (y^m)^(b(y)(isqrt(y) + 1))` (`GRH/ProductPhi`, `GRH/HigherBound`):
`2·F_m(2n)·E_m(2n) ≤ F_m(n)²·2^(hA)` and `F_m(n)²·E_m(n)² ≤ F_m(2n)·2^(hA)`. This is the form that GRH for the
Dirichlet characters modulo `r` controls; both are open. It is reached through the endpoint
`GRH/FactorBudget.grh_of_ratio_bounds_wide`:

    largeRange ⟶ ratioForward,  largeRange ⟶ ratioBackward   ⊢   Prf PRAAx [] RiemannIPRA.GRH

A per-modulus form is also checked (`GRH/ModulusEndpoint.grh_of_modulus_bounds`): it suffices that for
every divisor `r ∣ m`, `P(2n; r) ≤ P(n; r)²·2^B` and `P(n; r)² ≤ P(2n; r)·2^B` with
`B = 1000·isqrt(n)·(m+1)³·(1 + b(2n))²`, the dyadic form of `θ(2y; r, 1) − 2θ(y; r, 1) = O(√y log² y)`; both
premises are open.

The two premises are quantifier-free, so derivations in classical PRA also suffice
(`grh_of_classical_ratio_bounds_wide`). The algebraic premise of the earlier endpoint
`GRH/ResidueWord.grh_of_word_and_ratio_bounds_wide` is now derived in the empty context
(`GRH/FactorBudget.factor_word_bound`):

* `factorWordBound` (variables `m, p, j`, **checked**): for `p` passing the packet's prime test
  (`primeCode(p) ≥ 1`), `p ≥ 2`, `j ≥ 1` and `m ≥ 1`, `factorSum(p, j, m, p ∸ 1) ≤ m`. The prime test
  cannot be dropped: over `Z/8` the four monic divisors `X − 1, X − 3, X − 5, X − 7` of `X² − 1`
  count `4 > 2`. The compiled product reads the exponent only at primes, so the restriction costs
  nothing (`outer_factor_le` branches on the test). Here `p ∸ 1` is the base-`p` word of the lower coefficients
  of `X^m − 1` (`residue_eq`). This is the finite-field count of F2: the distinct monic irreducible
  factors of `X^m − 1` over `F_p` whose degree divides `j` have total degree at most `m`. It is
  the case `F = X^m − 1` of `factor_budget`, `factorSum(p, j, d, w) ≤ d` for every monic input
  `(d, w)` at a prime.
* `largeRange ⟶ ratioForward` and `largeRange ⟶ ratioBackward` (variables `d₀, t`, with
  `m = d₀ + 1`, `n = t + 100`): when `n > (500(m+1)³)²`,
  `2·A_m(2n) ≤ A_m(n)²·2^{hA}` and `A_m(n)² ≤ A_m(2n)·2^{hA}` for the compiled prime products
  `A_m`, `h = isqrt n` and the allowance `A`. These are the analytic content of the sentence. They
  involve no binary floor, and every cutoff `n ≤ 250000·(m+1)⁶` is already settled by the
  elementary product bound.

## Modules

| Module | Content |
|---|---|
| [`GRH/ExcessReading`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ExcessReading.lean) | `readExcess`: in any context and for arbitrary terms `d, t`, the compiled symbol `excess(d, 0, 0, 1, t)` equals `D·D ∸ n·(A·A)` as an object equation. Here `D = (a ∸ 2b) + (2b ∸ a)`, `a = b(A_m(2n))`, `b = b(A_m(n))`, and the `logProduct` and `allowance` calls stay atoms. The reading lemmas `readAdd`, `readMul`, `readSub`, `readSquare`, `readCall3`, `readCall5`, `readNumeral` identify the packet compiler's `addR`, `mulR`, `subR`, `powR` with the library's `+`, `*`, `∸` and squaring. |
| [`GRH/SignedEndpoint`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/SignedEndpoint.lean) | `forwardBound` (`a ≤ 2b + hA`) and `backwardBound` (`2b ≤ a + hA`), with `h = isqrt n`, as open formulas in the two binders. `grh_of_signed_bounds` derives the closed judgment from their empty-context derivations; `grh_of_classical_signed_bounds` does the same from classical-PRA derivations. `grh_of_classical` is the F1 adapter, and `trN_GRH` shows the sentence is its own negative translation. `excess_zero_of_gap` is the object arithmetic in any context. The proofs use `AbsDiff.absd_le`, `Pairing.sq_le_sq`, `Pairing.isqrt_le`, `NegativeTranslation.proof_translation` and `qf_conservative`. |
| [`GRH/AggregateReading`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/AggregateReading.lean) | The rest of the packet compiler read inside iPRA. `readAgg` turns `sumTo`, `prodTo`, `maxTo`, `anyTo` and `allTo` into running values `aggAt` with initial values and one successor equation per kind (`agg_sum_succ`, `agg_prod_succ`, `agg_max_succ`, `agg_any_succ`, `agg_all_succ`). `clipR` and `isZeroR` are `sg x` and `1 ∸ x` (`clip_eq_sg`, `isZero_eq`). This gives `readLeB`, `readEqB` and `readIte` for the tests, and `powR_eq` identifies the packet's power with the library's `pw`. |
| [`GRH/LogReading`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/LogReading.lean) | `blog_spec`: the compiled `logCode` is the floor binary logarithm, `2^{b(x)} ≤ x < 2^{b(x)+1}` for every term `x ≥ 1`. It is proved by one quantifier-free induction on the running maximum, closed by Bernoulli's inequality (`lt_pw_two_self`). |
| [`GRH/ProductBounds`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ProductBounds.lean) | `agg_prod_le`: a compiled product of factors at most `C` over `N` indices is at most `C^N` (bounded induction, `Core/BoundedSums.qfIndAtMost`). Also `blog_le_of_le_pw` (`A ≤ 2^E` gives `b(A) ≤ E`), `blog_mono` and the exponent comparisons for powers of two. |
| [`GRH/TrivialRange`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/TrivialRange.lean) | The report's `tgt:trivial-bound`. The compiled prime product, its bodies and the allowance are read in iPRA. Under `degreeBound` (`rootDegree(m, 0, 0, 1, p, j) ≤ m`), `bits_le` gives `b(A_m(X)) ≤ (b(X)+1)·m·b(X)·(X+1)`. Two polynomial certificates (`fwd_poly`, `bwd_poly`, checked symbolically before use) then give both signed bounds whenever `m > n` (`trivial_forward`, `trivial_backward`). `grh_of_degree_bound` needs the signed bounds only for `m ≤ n`. |
| [`GRH/RatioEndpoint`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/RatioEndpoint.lean) | The floor errors through the bit-logarithm. `bits_forward` and `bits_backward` show that the floor-free integer bounds `2·A₂ ≤ A₁²·2^P` and `2·A₁² ≤ A₂·2^P` give `b(A₂) ≤ 2b(A₁) + P` and `2b(A₁) ≤ b(A₂) + P`. This yields `grh_of_ratio_bounds` and `grh_of_degree_and_ratio_bounds`. |
| [`GRH/DegreeReduction`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/DegreeReduction.lean) | `readRootDegree` reads the three branches of the compiled `rootDegree`: `0` for `p < 2`, `m` for `j = 0`, and the factor count otherwise. `degree_of_factor` derives `degreeBound` from `factorBound`, and `grh_of_factor_and_ratio_bounds` is the endpoint stated above. |
| [`GRH/DivisionReading`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/DivisionReading.lean) | The packet's bounded-search quotient `quotientR` is the library's `quo` at every positive divisor (`quotient_eq`), and `modE` is `rem` (`mod_eq`). The proof is one quantifier-free induction on the running maximum. So `Core/Division` applies to the packet's polynomial words. |
| [`GRH/WideRange`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/WideRange.lean) | The report's prefilter. With `h = isqrt n`, `n < (h+1)²` and `h ≤ 500(m+1)³`, two further certificates (`fwd_poly_wide`, `bwd_poly_wide`, checked symbolically before use) give both signed bounds for every `n ≤ (500(m+1)³)²`. `grh_of_factor_and_ratio_bounds_wide` is the endpoint stated above. |
| [`GRH/ResidueWord`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ResidueWord.lean) | `residue_eq`: the packet's coefficient word of `X^m − 1` is `p ∸ 1` for `m ≥ 1` and `p ≥ 2`. It is read digit by digit through the library's division: digit `0` of `v = 1` gives `p − 1`, and every higher digit gives `0` (`res_term_zero`, `res_term_succ`, `agg_sum_from_one`). `factor_of_word` derives `factorBound` from the word-free `factorWordBound`; the degree `0` is an empty sum. `grh_of_word_and_ratio_bounds_wide` is the endpoint stated above. |
| [`GRH/PolyWords`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyWords.lean) | Step (a) of the plan below. The packet's `monicAt` read in iPRA: `1` at the degree, the library digit `coef p w j = (w quo p^j) rem p` below it, `0` above it (`monic_top`, `monic_coef`, `monic_high`). |
| [`GRH/BoundedTests`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/BoundedTests.lean) | The logical reading of the packet's bounded tests for any compiled body: `allTo` is `1` exactly when every body below the bound is positive (`all_elim`, `all_intro`), and one positive body makes `anyTo` equal to `1` (`any_intro`). These are the tools for `productEquals`, `divides` and `irred`. |
| [`GRH/ProductTest`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ProductTest.lean) | Step (a), continued. `productEquals = 1` exactly when every coefficient of the convolution `Σ_{i ≤ j} a_i b_{j−i}` reduced modulo `p` equals coefficient `j` of the product word (`pe_elim`, `pe_intro`). A quotient word below `p^{d−e}` gives `divides = 1` (`div_intro`), and a divisor of larger degree is rejected (`div_of_lt`). |
| [`GRH/DivisorWitness`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/DivisorWitness.lean) | The converse. A positive `anyTo` test has an explicit witness term, the running maximum of `i · sg(body(i))` (`any_elim`, by one bounded induction). So `divides = 1` yields `e ≤ d`, a quotient word `q < p^{d−e}` and `productEquals(p, e, a, d − e, q, w) = 1` (`div_elim`). With `ProductTest`, divisibility in the packet is now a statement about coefficient convolutions modulo `p`, which completes step (a). |
| [`GRH/WordDigits`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/WordDigits.lean) | Step (b) starts. Polynomial operations modulo `p` are coefficientwise digit words `Σ_{j<J} c_j p^j` with `c_j < p`. `word_spec` proves that such a word is below `p^J` and has coefficients `c_i`, by one induction on the library's `RuntimeWordAppend`. Coefficient identities therefore need no carry reasoning. |
| [`GRH/SumAlgebra`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/SumAlgebra.lean) | Algebra of the packet's sums for arbitrary bodies: congruence, additivity, scalar factors and single-term sums (`agg_sum_congr`, `agg_sum_add`, `agg_sum_mul_left`, `agg_sum_single`). Convolution identities are built from these. |
| [`GRH/PolyStep`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyStep.lean) | One step of long division by a monic word: `step_j = (R_j + (p − c)[s ≤ j] D_{j−s}) mod p`. The coefficient at `t = s + d` becomes `0` when `c = R_t` (`step_top`), and the coefficients above `t` are kept (`step_above`). |
| [`GRH/PolyDivide`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyDivide.lean) | Long division iterated as a primitive recursion (`remAt`). After `u ≤ K` steps on a word with `d + K` coefficients, every coefficient from `d + (K ∸ u)` up is `0` (`rem_high_zero`). After `K` steps the remainder has degree below `d` (`rem_final_zero`). The congruence `A ≡ R + Q·D` is next. |
| [`GRH/Convolution`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/Convolution.lean) | The convolution `Σ_{i≤j} a_i b_{j−i}` as a library sum over a packed parameter. The library's sum algebra applies to it: commutativity follows by reflecting the sum (`conv_comm`). Distributivity and associativity are in `PolyLaws` and `PolyAssoc`. |
| [`GRH/ModArith`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ModArith.lean) | Remainders respect sums, products and library sums (`rem_add_rems`, `rem_mul_rems`, `rem_sum_congr`), from the library's division with remainder. |
| [`GRH/PolyOps`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyOps.lean) | The ring operations on coefficient words modulo `p`: sum, scalar multiple, multiplication by `X^s` and product. The product's digit is the convolution reduced modulo `p`. Each operation is a word below `p^N` with the stated coefficients (`padd_coef`, `psmul_coef`, `pxpow_coef`, `pmul_coef`). |
| [`GRH/PolyRing`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyRing.lean) | Ring identities are word equalities, so they are quantifier-free. `word_ext` proves that words below `p^N` with equal coefficients are equal, by induction through the library's `div_mod_mul`. The product is commutative (`pmul_comm`). |
| [`GRH/PolyLaws`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyLaws.lean) | Distributivity `a · (b + c) = a · b + a · c` (`pmul_add_right`). Each term of the convolution is split modulo `p`, and the sum is split with the library's `sum_add` over one packed parameter. Associativity is in `PolyAssoc`. |
| [`GRH/PolyMonomial`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyMonomial.lean) | Degree and monomial facts. A word below `p^N` has no coefficient at or above `N` (`coef_high_zero`). The monomial `c · p^s` has coefficient `c` at `s` and `0` elsewhere. The full word `D + p^d` of a monic polynomial has the packet's `monicAt` coefficients (`full_coef_below`, `full_coef_top`, `full_coef_above`). |
| [`GRH/MonoConv`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/MonoConv.lean) | The product with a monomial: `conv(p, c · p^s, D, j) = c · coef(p, D, j − s)` for `s ≤ j` (`mono_conv`), by the library's delta sum. This is the term long division subtracts. |
| [`GRH/DivCongruence`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/DivCongruence.lean) | Long division loses nothing modulo `p`. With the accumulated subtractions `S_u(j) = Σ_{t<u} c_t [s_t ≤ j] D_{j−s_t}`, every coefficient satisfies `(R_{u,j} + S_u(j)) mod p = A_j` (`div_congr`). Each step adds `(p − c)X` to `R` and `cX` to `S`, which sum to `pX`. Only scalar remainder arithmetic is used. Identifying `S_K` with the convolution `Q·D` of a quotient word is next. |
| [`GRH/PolyAssoc`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyAssoc.lean) | Associativity of the product modulo `p` (`pmul_assoc`). Both iterated convolutions are the double sum `Σ_{i,l ≤ J} [l ≤ i] a_l b_{i−l} c_{J−i}`. Each row is cut back with `sum_split` and factored with `EigenvalueBound.sum_scale`, the sum is exchanged with `Core/Fubini`, and each column is reindexed `i = l + m`. This is the additive analogue of the library's Dirichlet `ConvolutionAssoc`. |
| [`GRH/DivQuotient`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/DivQuotient.lean) | The division theorem `A = R_K + Q · D̃` (`long_division`), for a monic divisor `D̃ = D + X^d` with `D < p^d`, `p ≥ 2`, and a dividend `A < p^{d+K}`. The quotient word `Q = Σ_{s<K} c_{K−1−s} p^s` is the library's `FiniteSetExponential.code` of the step multipliers. The accumulated subtractions equal `conv(Q, D̃)` exactly (`sub_eq_conv`): reflect the step index, then cut both sums from the common body `Q_i [i ≤ j] D̃_{j−i}`. |
| [`GRH/WordDegree`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/WordDegree.lean) | The degree of a word, for the monic normalization in step (c). The library's bounded search scans the coefficients from the top. The coefficient at `wdeg` is nonzero (`deg_top`), those above it vanish (`deg_above`), and a word with no nonzero coefficient is `0` (`word_zero_of_gap`). |
| [`GRH/PolyAddLaws`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PolyAddLaws.lean) | The additive group of words and the scalar laws. The sum is commutative and associative with zero, and the negation `(p − 1)·a` gives `a + (−a) = 0`. Scalars distribute over sums and move out of products (`pmul_psmul_left`, by `EigenvalueBound.sum_scale`). |
| [`GRH/DivUnique`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/DivUnique.lean) | Uniqueness of division: a multiple `B·F` of the monic `F` leaves remainder `0` (`div_unique`). With `U = B − Q`, the ring laws give `U·F = R` (`sub_mul_eq`). The top coefficient `U_s` of a nonzero `U` would reappear at `s + e` in `R` (`top_conv`, by the delta sum), but long division clears those coefficients. |
| [`GRH/PrimeReading`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PrimeReading.lean) | The packet's prime test is primality (`prime_of_test`). A positive `primeCode(p)` gives `2 ≤ p`. Its trial-division scan, an `allTo` aggregate that is at most `1` (`every_le_one`), is then exactly `1`, so `all_elim` at the index `d − 2` excludes every divisor `2 ≤ d < p`. This settles next step 2 below. |
| [`GRH/PacketDivides`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PacketDivides.lean) | The packet's `divides` and `irred` as word statements. A factorization of full words gives `divides = 1` (`divides_of_word`), and conversely the packet's quotient word factors the target (`word_of_divides`). `irred ≥ 1` gives `divides = 0` for every monic candidate of degree `1 ≤ t + 1 < e` (`irred_no_div`). The bridge `agg_eq_sum` identifies the packet's convolution with the library's. |
| [`GRH/MonicDegree`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/MonicDegree.lean) | Degrees of products with a monic polynomial. A word whose coefficients from `w` on vanish is below `p^w` (`lt_of_high`). For a monic `F` of degree `e`, `Y < p^w` and `Y·F < p^{e+v}` give `Y < p^v` (`lt_of_mul_monic`). The remainder of long division is unique (`rem_eq_of_split`), and a dividend below `p^{e+v}` has a quotient below `p^v` (`quot_small`). |
| [`GRH/ResidueMod`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ResidueMod.lean) | Residues modulo a monic `F` at one working width `N`. Product degrees (`pmul_low`); division at width `N` (`rmod`, `qmod`, `msplit`, `rmod_eq_of_split`); the residue map is additive and linear, kills multiples of `F`, and may reduce a factor first (`red_add`, `red_smul`, `red_mul_zero`, `red_mul`). |
| [`GRH/InverseStep`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/InverseStep.lean) | One step of the report's bounded inverse search. A nonzero residue `A(n)` of `n·G` modulo `H` is scaled to a monic `D` by the library's inverse of its leading coefficient (`inv_unit`, `nrm_full`), and `H rem D` is again a residue (`res_next`) of lower degree, nonzero when `deg D ≥ 1` (`next_ne_zero`, from `no_proper_factor`). A monic cofactor of a monic product is read as a full word (`cofactor_full`). |
| [`GRH/InverseSearch`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/InverseSearch.lean) | The iteration of the search (`idxAt`) and its invariant by one quantifier-free induction (`invariant`); `G rem H ≠ 0` for distinct accepted irreducibles (`res_one_ne`). `bezout_rows`: `U·G + V·H = 1` for distinct accepted irreducible labels `H = (e, Dh)`, `G = (g, Dg)` at a prime, at width `N ≥ e + (e+1) + (g+1)`, with `U < p^e`. |
| [`GRH/ScanTransfer`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ScanTransfer.lean) | The local transfer (`divides_transfer`): if distinct accepted irreducible labels `G` and `L` both divide the residual `R`, then `L` divides the packet's quotient `R / G`, through `Q = L·(U·W + V·Q)`. Products of monic words have no coefficient above the degree sum (`pmul_full_low`), a product is the same word at two widths (`pmul_shrink`), and `deg_le_of_mul`, `bezV_lt`. |
| [`GRH/ScanState`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ScanState.lean) | The residual scan over the labels of `factorSum` as two primitive recursions (`inAt`, `outAt`). The state is the residual and the charged degree `c`; a label is charged, and divided out, exactly when it is irreducible and divides the current residual. So the accounting is local: `r + c` stays the input degree (`acc_step`). `irred` and `divides` are bits (`irred_le_one`, `divides_le_one`). |
| [`GRH/ScanSurvival`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ScanSurvival.lean) | Every accepted label of the input divides the residual at its own position (`surv_outer`). Two nested quantifier-free inductions, over the lower word and over the degree, each on a single equation for the fixed label; the step is `surv_step` with `divides_transfer`. |
| [`GRH/FactorBudget`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/FactorBudget.lean) | The factor budget `factorSum(p, j, d, w) ≤ d` at a prime (`factor_budget`): the packet's partial sums stay below the charged degree (`budget_inner`, `budget_outer`, reading the sums with `readFs`, `readFsInner`). Hence `factor_word_bound : [] ⊢ factorWordBound` and the endpoint `grh_of_ratio_bounds_wide` (with `grh_of_classical_ratio_bounds_wide`). |
| [`GRH/PrimeTest`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/PrimeTest.lean) | Every prime passes the packet's test (`test_of_prime`): the comparison bit is `1` since `2 ≤ p`, and each trial-division row `2 ≤ i + 2 < p` is `1` by `PrimeGaps.prime_no_divisor`, so the universal aggregate is `1` (`BoundedTests.all_intro`). With `prime_of_test`, the test is exactly primality (`test_iff_prime`). |
| [`GRH/LinearRoots`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/LinearRoots.lean) | Evaluation at `−a` as the residue modulo the monic `X + a` (`resL`). The residue laws of `GRH/ResidueMod` make it multiplicative mod `p` (`res_mul`); `X^n` has residue `(p − a)^n` (`res_pow`), and `X^m − 1` has residue `(p − a)^m − 1` (`res_cyclo`). `X + a` divides a monic word exactly when its residue is `0` (`res_of_divides`, `divides_of_res`). |
| [`GRH/FirstLayerRead`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/FirstLayerRead.lean) | At `k = 1` the packet's mask keeps only the degree-1 row and every degree-1 label is irreducible (`irred_one`), so `factorSum(p, 1, d, w)` is the number of linear divisors, `Σ_{a<p} divides(p, 1, a, d, w)` (`first_layer_count`). |
| [`GRH/RootCount`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/RootCount.lean) | The first-layer exponent at a prime: `factorSum(p, 1, m, p ∸ 1) = gcd(m, p − 1)` (`first_layer_gcd`) and `rootDegree(m, 0, 0, 1, p, 1) = gcd(m, p − 1)` (`root_degree_one`). Roots of `X^m − 1` are roots of `X^g − 1` by Fermat and Bézout (`count_eq_gcd`); at most `g` of them by `factor_budget`; at least `g` because `X^(p−1) − 1 = J·(X^g − 1)` (`cyc_cofactor`), every nonzero residue is a root of it, and `J` has at most `p − 1 − g` roots (`count_gcd_lower`). No primitive root is used. |
| [`GRH/FirstLayerPhi`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/FirstLayerPhi.lean) | The first layer as products over progressions: `Π_{p ≤ x prime} p^gcd(m, p − 1) = Π_{r ≤ m, r ∣ m} P(x; r)^φ(r)` (`first_layer_phi`), with `P(x; r)` the product of the primes `p ≤ x` with `p ≡ 1 (mod r)` (`apProd`). From `GcdPhiSum.gcd_phi_sum`, `ProductPowers.prod_pw_of` and an exchange of two products (`prod_fubini`). |
| [`GRH/LayerSplit`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/LayerSplit.lean) | The compiled product splits off its first layer: `A_m(x) = F_m(x) · H_m(x)` (`prime_product_split`), where the first-layer exponent is `gcd(m, p − 1)` at each prime (`RootCount.root_degree_one`) and `H_m(x)` (`higherLayers`) collects the prime powers `p^k ≤ x`, `k ≥ 2`. |
| [`GRH/ProductPhi`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ProductPhi.lean) | `A_m(x) = (Π_{r ∣ m} P(x; r)^φ(r)) · H_m(x)` for `m ≥ 1`, `x ≥ 2` (`prime_product_phi`). |
| [`GRH/HigherBound`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/HigherBound.lean) | `degreeBound` is closed (`degree_bound_closed`), so `TrivialRange.primeProduct_le` and `bits_le` hold unconditionally (`primeProduct_le_closed`, `bits_le_closed`). The higher layers are small: only primes `p ≤ isqrt(x)` contribute, so `H_m(x) ≤ (x^m)^(b(x)(isqrt(x) + 1))` (`higher_layers_le`, binary-log form `higher_bits_le`). |
| [`GRH/ProgressionEndpoint`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ProgressionEndpoint.lean) | GRH from bounds on primes in progressions: the two ratio premises follow from `progForward` (`2·F_m(2n)·E_m(2n) ≤ F_m(n)²·2^(hA)`) and `progBackward` (`F_m(n)²·E_m(n)² ≤ F_m(2n)·2^(hA)`), with `F_m(y) = Π_{r ∣ m} P(y; r)^φ(r)` and the explicit error `E_m(y)` of the higher layers (`ratio_forward_of_prog`, `ratio_backward_of_prog`); hence `grh_of_progression_bounds` and its classical form. |
| [`GRH/ModulusEndpoint`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/ModulusEndpoint.lean) | GRH from one dyadic bound per modulus: for every `r ∣ m`, `P(2n; r) ≤ P(n; r)²·2^B` and `P(n; r)² ≤ P(2n; r)·2^B` with `B = 1000·isqrt(n)·(m+1)³·(1 + b(2n))²` (`modForward`, `modBackward`, open) give `progForward` and `progBackward` (`prog_forward_of_mod`, `prog_backward_of_mod`), hence `grh_of_modulus_bounds`. Uses `Σ_{r ∣ m} φ(r) = m` (`sum_phi_div`) and products of bounds (`prod_le_prod_pw`). |
| [`GRH/RootWeight`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/RootWeight.lean) | The evaluator weights of `dsk:group-evaluator`: `rootWeight k a b n = ⌊2^k n^(−a/b)⌋`, the largest `j ≤ 2^k` with `j^b n^a ≤ 2^(kb)` (`rw_spec_le`, `rw_spec_gt`, `rw_unique`), at most `2^k`, equal to `2^k` at `n = 1`, antitone in `n` (`rw_le`, `rw_one`, `rw_anti`). |
| [`GRH/QuadraticCharacter`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/QuadraticCharacter.lean) | Real characters as pairs of bodies `(χ⁺, χ⁻)` with five hypotheses (multiplicativity of both parts, `χ⁺ + χ⁻ ≤ 1`, the values at `1`). The principal character modulo `q` and the quadratic character modulo an odd prime satisfy them (`prin_*`, `quad_*`, from `ResidueCharacter.rb_mul`). |
| [`GRH/QuadraticOrthogonality`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/QuadraticOrthogonality.lean) | The quadratic character has mean zero: `Σ_{c<p} χ⁺(c) = Σ_{c<p} χ⁻(c) = ⌊p/2⌋` (`quad_orth`), from the pointwise count `χ⁺(c) = #{x ∈ [1, h] : x² ≡ c}` (`quad_hits`); no nonresidue is needed. |
| [`GRH/RealCharClosure`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/RealCharClosure.lean) | Real characters are closed under lifting from `q₁` to `q₁·M` (`lift_*`) and under products (`mul_*`); the twisted characters `κ·χ₀` modulo `dQ` of `dsk:group-twist` are real characters (`twist_char`). |
| [`GRH/CrtTwist`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/CrtTwist.lean) | Sums are invariant under the Chinese remainder map (`crt_transport`, from the proof of `Multiplicative.phi_mul_at`); the fibers of a residue class modulo `Q` in `[0, Qd)` read every residue modulo `d` once (`crt_fiber_sum`); so the twisted tables of `dsk:group-twist` have mean zero (`twist_mean_zero`). |
| [`GRH/GroupAlgebra`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/GroupAlgebra.lean) | The group algebra of `(Z/q)^×` of `dsk:group-algebra`, without roots of unity: elements are bodies read at residues, the product is the convolution `gaMul`; unit, commutativity, mass `Σ (f ∗ g) = (Σ f)(Σ g)`, translation by a unit (`ga_id_left`, `ga_mul_comm`, `ga_mul_mass`, `ga_norm_translate`). |
| [`GRH/GroupAlgebraAssoc`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/GroupAlgebraAssoc.lean) | Associativity of the group-algebra product (`ga_mul_assoc`). |
| [`GRH/GroupAlgebraSigned`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/GroupAlgebraSigned.lean) | Signed elements (pairs of bodies), the ℓ¹ norm `gaNorm`, the signed product and difference; the norm is submultiplicative (`ga_norm_mul_le`) and the unit has norm `1` (`ga_norm_unit`). |
| [`GRH/GroupAlgebraAverage`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/GroupAlgebraAverage.lean) | The averaging element `S = Σ_g [g]` (`= vE`): `S ∗ f = (Σ f)·S` for `f` supported on the units (`ga_avg`), `S ∗ S = φ(q)·S` (`ga_avg_sq`). |
| [`GRH/GroupAlgebraEval`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/GroupAlgebraEval.lean) | Evaluation at a real character is multiplicative (`ga_eval_mul_pos`, `ga_eval_mul_neg`) and bounded by the ℓ¹ norm (`ga_eval_le_norm`); the group certificate inequality of `dsk:group-algebra`, `1 ≤ (the absolute value of Û(χ))·‖V‖₁ + ‖e − U∗V‖₁`, for every real character (`ga_certificate`). Complex characters are not covered. |
| [`GRH/EvaluatorTable`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/EvaluatorTable.lean) | The rational evaluator of `dsk:group-evaluator`, scaled to integers: the table `A_N` evaluates to the weighted truncated character sum (`tab_eval`); the regularized vector `b q v·U` has eigenvalue `b q v·Â_N` at a mean-zero real character (`reg_eval_mean_zero`) and `b q v·((u − 1) ΣA + μ N w_N)` at the principal character (`reg_eval_principal_*`); `E ∗ A = (ΣA/v)·S` (`tab_avg`). |
| [`GRH/MeanZeroBridge`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/MeanZeroBridge.lean) | The evaluator at the quadratic and the twisted characters: their unit-weighted means vanish (`quad_hz`, `twist_hz`; the twisted sum factors as `Σ κ · Σ χ₀`, `twist_sumP`), so `reg_eval_mean_zero` applies (`reg_eval_quad`, `reg_eval_twist`). |
| [`GRH/CertificateTest`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/CertificateTest.lean) | Rational certificates: the group inequality with a scaled unit, `c ≤ (the absolute value of Û(χ))·‖V‖₁ + ‖c·e − U∗V‖₁` (`ga_certificate_scaled`), and the arithmetic of Proposition `thm:cert`: the residual test `D·‖c·e − U∗V‖₁ + ‖V‖₁·E ≤ D·c` gives `E ≤ D·(the absolute value of Û(χ))` at every real character (`ga_cert_test`). |
| [`GRH/TwistVector`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/TwistVector.lean) | The twisted vector `U^κ_N` of `dsk:group-twist` as a signed table: its evaluation at a real character modulo `Q` is the weighted `χκ` series (`tw_eval_pos`, `tw_eval_neg`), and at the principal character the `κ·χ₀` series, with no principal correction (`tw_eval_principal_*`, `tw_series_twist*`). |
| [`GRH/AbelBound`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/AbelBound.lean) | Abel's inequality for signed coefficients and antitone weights, from `AbelParts.abel_parts`: partial sums bounded by `K` give `(the absolute value of Σ_{n ≤ N} a(n) g(n)) ≤ K·g(0)` (`abel_bound`, with `telescope_antitone`). |
| [`GRH/CharPartialSums`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/CharPartialSums.lean) | The partial sums of a mean-zero real character are at most `q` in absolute value (`char_partial_le`, from full periods `per_block`), windows at most `2q` (`char_window_le`); the quadratic character (`quad_partial_le`). |
| [`GRH/EvaluatorTail`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/EvaluatorTail.lean) | The finite form of the evaluator's tail bound (`dsk:group-evaluator`, "either tail is at most `q N^(−u)`"): for a mean-zero real character and antitone weights, `(the absolute value of Σ_{i ≤ L} χ(s+i) G(s+i)) ≤ 2q·G(s)` (`window_tail`); for the quadratic character and the weights `⌊2^k n^(−a/b)⌋` the truncations at `N ≤ M` differ by at most `2p·w_{N+1}` (`quad_series_cauchy`, `quad_eval_cauchy`). |
| [`GRH/CertifiedLowerBound`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/CertifiedLowerBound.lean) | A successful rational residual test at truncation N bounds the absolute quadratic weighted value at every M ≥ N after paying the finite tail (`quad_certified_lower`). |
| [`GRH/TwistTail`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/TwistTail.lean) | The quadratic twist of the principal character has mean zero. Its weighted truncations at N ≤ M differ by at most 2dQ·w_{N+1} (`twist_mean`, `twist_series_cauchy`, `twist_eval_cauchy`). |
| [`GRH/TwistCertifiedLower`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/TwistCertifiedLower.lean) | The twisted vector at the principal character satisfies the finite certified lower bound at every later truncation (`twist_certified_lower`). |
| [`GRH/GaussianEval`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/GaussianEval.lean) | Evaluation at a four-class character is multiplicative in Gaussian integers, with the ℓ¹ norm on real and imaginary parts. The rational residual test bounds the evaluated norm (`gauss_eval_mul`, `gauss_eval_le_norm`, `gauss_cert_test`). |
| [`GRH/QuarticCharacter`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/QuarticCharacter.lean) | At a prime p = 4m + 1, the fourth roots of unity classify the residues a^m into the four indicator tables of a quartic character (`quartic_char`). |
| [`GRH/QuarticOrthogonality`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/QuarticOrthogonality.lean) | Each quartic class has m elements at a prime p = 4m + 1. Both Gaussian components have mean zero (`quart_orth`, `quart_mean_re`, `quart_mean_im`). |
| [`GRH/RealCharDivisor`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/RealCharDivisor.lean) | The signed divisor convolution of a real character is multiplicative. Its power row has nonnegative partial sums, and the inclusive sum through an even exponent is at least one (`real_char_divisor_multiplicative`, `real_power_factor_bounds`). |
| [`GRH/SieveWeightedCount`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/SieveWeightedCount.lean) | With x ≥ 16 and 1 ≤ r ≤ ⌊√x⌋, the weighted finite sieve count is at most 25x, and the totient power of the progression product is at most 2^(25x) (`sieve_ap_count_weighted_le`, `ap_prod_totient_le_sieve`). |
| [`GRH/WindowEndpoint`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/WindowEndpoint.lean) | The literal GRH sentence is equivalent in iPRA to the exact half-open dyadic product window, also with the window required only on the large range (`exact_window_equiv`, `exact_large_window_equiv`). |
| [`GRH/TerminalRowWeights`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/TerminalRowWeights.lean) | Local lower bounds for one-row extensions multiply into a lower bound for the total ordered weight at the final level (`ordered_weight_lower`). |
| [`GRH/SievePrimeProduct`](Lean/IPRADerivations/AnalyticNumberTheory/GRH/SievePrimeProduct.lean) | Bounds the literal progression product by a power of two using the prime count in the finite sieve (`ap_prod_le_sieve_count`). |

## Obligations

| Id | Required output | Lean status |
|---|---|---|
| F0 | The arithmetic formula and closed sequent | **Checked.** The sentence is the library's `RiemannIPRA.GRH`. `readExcess` reads its matrix inside iPRA. |
| F1 | Classical PRA to iPRA adapter | **Checked.** `grh_of_classical`, and the classical forms of every endpoint for its quantifier-free premises. |
| E1 | The two signed integer inequalities at `n` and `2n` give the sentence | **Checked.** `grh_of_signed_bounds`, its floor-free form `grh_of_ratio_bounds`, and the elementary range `n ≤ 250000·(m+1)⁶` (under `degreeBound`). The ratio bounds for larger `n` are open. The dyadic progression-product bound now uses the exact finite sieve count (`SievePrimeProduct`). The uniform bound on the full weighted product remains open. The exact dyadic window gives a second equivalent form of the endpoint on the remaining large range (`WindowEndpoint.exact_large_window_equiv`). The finite sieve estimate also bounds the totient-weighted progression product at each eligible divisor (`SieveWeightedCount.ap_prod_totient_le_sieve`). |
| F2 | Factor count equals the exponent gcd; character identity | **Partly checked.** The compiled product, the prime and power tests and `rootDegree` are read inside iPRA. The exponent bound `degreeBound` is reduced to `factorBound` and then, through the coefficient word `residue_eq`, to `factorWordBound`, the finite-field count for `X^m − 1` over `F_p`. That count is now derived in the empty context (`factor_word_bound`), so the degree budget needed by the endpoint is checked at every layer. The exact identity `rootDegree = gcd(m, p^k − 1)` is checked for `k = 1` (`root_degree_one`) and open for `k ≥ 2`; the character identity is open. The direct route needs neither. |
| F3 | Ordinary split primes imply the literal sentence | Not needed on the direct route. |
| E0 | One-sided contour bound for the character sums | **Open** (paper proof in the report). |
| Z0–Z4 | Evaluator, margin at `s = 1`, auxiliary prime, zero-free rectangles, disk equation | **Open** (paper proofs; Z4 is optional). The exact arithmetic of the evaluator and of the group certificates is checked for real characters: the group inequality (`GroupAlgebraEval.ga_certificate`), the weights (`RootWeight`), the table and the eigenvalues of the regularized vector (`EvaluatorTable`), orthogonality and the mean-zero twisted tables (`QuadraticOrthogonality`, `CrtTwist`), the eigenvalues at the quadratic and twisted characters (`MeanZeroBridge`), the twisted vector (`TwistVector`), the residual test of `thm:cert` (`CertificateTest`), and the finite tail bound (`AbelBound`, `CharPartialSums`, `EvaluatorTail`). The quadratic and principal-twisted finite lower bounds are checked (`CertifiedLowerBound`, `TwistTail`, `TwistCertifiedLower`). The Gaussian residual test and the quartic character and its mean-zero laws are checked (`GaussianEval`, `QuarticCharacter`, `QuarticOrthogonality`). The comparison with `F_χ(u)` and uniform existence of successful certificates remain open. The real-character smoothing route has the literal divisor convolution and the power-row estimate (`RealCharDivisor`). The factorization step relating those rows at prime powers remains open. |
| S0–S2 | Admissible scales, central comparison, eventual one-sided prime bound | **Open** (paper proofs; the S2 bound is open in the report itself). |
| A, B, C0–C2 | Theta-lift inputs: columns, translates, projection, twists, heights | **Open** (partly proved on paper; the common determinant estimate is open in the report itself). The finite product estimate for the weighted count of ordered row choices is checked (`TerminalRowWeights.ordered_weight_lower`). The extension bounds for the actual rows and the passage to the determinant price remain open. |
| F4 | Closed proof in a PRA-conservative system | **Open.** |
| F5 | `Prf PRAAx [] RiemannIPRA.GRH` | **Open.** It follows through `grh_of_ratio_bounds_wide` (or `grh_of_classical_ratio_bounds_wide`) once the two ratio bounds for `n > 250000·(m+1)⁶` are derived; no algebraic premise remains. |

## The translation report's own derivations

The translation report
([`docs/grh_ipra_translation`](../docs/grh_ipra_translation/))
contains object derivations of its own. Its later material, merged from six continuation reports, cites
them under [`artifacts/part-1` … `part-6`](../docs/grh_ipra_translation/artifacts/).
They are standalone Lean files in the namespace `GRHPort`, either over a pinned reconstruction of the
calculus or with their own reading layer over the library's calculus. Some are built against the
root project. They are not library modules, so they are not counted as checked here. Their relation
to this formalization (part numbers refer to the artifact bundles):

| Report result | Library status |
|---|---|
| Part 3 `LogFloor`: the floor inequalities of the compiled `logCode`, `logCode 0 = 0`, positivity of `primeProduct` | Covered by `GRH/LogReading` (`blog_spec`) and `GRH/ProductBounds` (`blog_zero`). Positivity of the product is not yet in the library and is not needed by the current endpoint. |
| Part 3 `RawEndpoint`: the closed judgment from `A_m(2n) + A_m(2n) ≤ A_m(n)²·2^{hA}` and `A_m(n)² ≤ A_m(2n)·2^{hA}` | Same premises as `GRH/RatioEndpoint`. Its weaker backward premise (no factor `2`) has been adopted there. |
| Part 3 `UnitDegree`: the cyclotomic exponent at degree one (`rootDegree` of a linear factor) | Not yet in the library; a candidate to port for the exact exponent. |
| Part 4 `native/`: division, digit extraction, the linear-factor convolution and test, bounded quotient words, the equivalence of the first-power factor test with a modular root equation, and `rootDegree(m, 0, 0, 1, p, 1) = Σ_{a<p} [((p−a) mod p)^m = 1]` | Division and digits are covered by `GRH/DivisionReading`, `GRH/PolyWords` and `GRH/WordDigits`, and the general product test by `GRH/ProductTest`. The linear-factor and root-indicator results are candidates to port for the exact first-power count. |
| Part 4 `root_count.tex`: the first-power count is `gcd(m, p − 1)`, from two root bounds through `(X^g − 1)·J(X) = X^{p−1} − 1`, with no primitive root; the higher-power upper bound follows from the invariant `F = P·Q` with `P` the product of the accepted distinct irreducibles | The upper bound is the plan for `factorWordBound` below, steps (a)–(d). The root-count argument is the plan for the exact first-power exponent (next step 3). |
| Part 5 `field/PrimeField.lean`: `properDivisorRejected`, `commonDivisorOne` (the accepted literal prime bit excludes every proper divisor) and `canonicalInverseAtPrime` (`[x·x^{p−2}] = 1` for `1 ≤ x < p`) | The prime-bit reading is step (c) groundwork, written as `GRH/PrimeReading` on this library's reading layer, which leads to the library's `Primes.prime`. Scalar inverses come from the library's `AnalyticNumberTheory/PowerResidue.inv_spec` with `EuclidLemma.gcd_prime`, with no Fermat step. |
| Part 5 `integration/ProjectReduction.packetGcdAtPrime`: from the prime bit alone, the first-layer exponent satisfies `C_p(m) = C_p(gcd(m, p − 1))`; with `ExponentDescent`, `PacketIntersection` and `packetCoprimeAtPrime` | A candidate to port for the exact first-power exponent (next step 3). It does not bound the higher layers. |
| Part 5 `native/RHProduct`: `primeProduct(1, 0, 0, 1, x) = H(x)` (the lcm product) and the object equivalence of `RiemannIPRA.RH` with its gap inequality | Concerns `m = 1` (ordinary RH), outside the `factorWordBound` route. |
| Part 5 §"A power-sum proof of the missing field count" and its ledger (F2) | Superseded for the first layer by part 6 (next row). The higher-power degree budget, which is `factorWordBound` here, still has no object derivation; steps (c) and (d) below address it. |
| Part 6 `arithmetic_art/PacketRootCount.first_layer_closed` (report, Section "The complete first layer at every accepted prime"): `C_p(m) = gcd(m, p − 1)` for every `m ≥ 1` and every prime accepted by `primeCode`, checked against the root project (audits `propext`, `Classical.choice`, `Quot.sound`) | The exact first-power exponent (next step 3, `k = 1`) exists as a checked `GRHPort` derivation; porting it into the library would settle `k = 1`. It does not bound the higher layers. |
| Part 6 `higher_art/GuardedBudget.factorBoundGuarded` and `CompositeWitness`: the residual-degree rule needs a prime guard (a composite-modulus counterexample), and a guarded receiver | Agrees with this ledger's restriction of `factorWordBound` to `primeTest` (the `Z/8` example above). |
| Part 6, report Section "A degree proof by bounded annihilator searches" (paper proof): the higher-layer budget by an injection of residue tuples into words of width `m` and the library's `Pigeonhole.pigeonhole` | An alternative to steps (c)–(d) below that avoids the full descent. It still needs the fact that, for distinct accepted irreducibles `g ≠ h`, a nonzero residue modulo `g` times `h` stays nonzero modulo `g`. That is a weak form of step (c). |
| Part 6 `bit_art/` (`bufferedEnclosures`, `bufferedProducts`, `packet_from_buffered_budgets`): the two raw comparisons from two buffered bit-log inequalities | A form of the `RatioEndpoint` premises with two spare binary units; a candidate if the ratio bounds are derived in bit-log form. |
| Part 7 `arithmetic/` (`EqualDegree.irreducibleDivisor`, `PolynomialMasks`, `RadixWords`, `PackRows`): an accepted divisor bit gives its bounded quotient word and all its multiplication equations; canonical radix words; one accepted irreducible label cannot divide a different one | `GRH/PacketDivides` covers the quotient word (`word_of_divides`) and the exclusion of proper divisors (`irred_no_div`). The equal-degree identification `irreducibleDivisor` is a candidate to port; step (c) uses it. |
| Part 7, report Section "A shorter route to the missing degree budget" (paper proof, finite replay `peel.py`) | The plan for steps (c) and (d) below. |

## Next steps

1. `factorWordBound` (**done**): at a prime `p`, the distinct monic irreducible divisors of `X^m − 1`
   over `F_p` have total degree at most `m`. The library had no polynomial algebra modulo `p`: no Lagrange root
   bound (`qr:roots` is open in the number theory audit), no polynomial gcd or Bezout, and no unique
   factorization. The plan, which matches the report's root-count section (artifacts part 4):
   (a) read `monicAt`, `productEquals` and `divides` as coefficient statements about base-`p`
       words. Done: `PolyWords`, `BoundedTests`, `ProductTest`, `DivisorWitness`.
   (b) build the ring of coefficient words modulo `p` and division with remainder by a monic
       divisor. Done: words and coefficients (`WordDigits`), sums (`SumAlgebra`), the operations
       (`PolyOps`), extensionality and commutativity (`PolyRing`), distributivity (`PolyLaws`),
       monomials (`PolyMonomial`, `MonoConv`), the division step, its degree descent and its
       congruence (`PolyStep`, `PolyDivide`, `DivCongruence`), associativity (`PolyAssoc`), the
       additive group and scalars (`PolyAddLaws`), the division theorem `A = R + Q·D̃`
       (`DivQuotient`), its uniqueness (`DivUnique`), the degree of a word (`WordDegree`), the
       prime test as `Primes.prime` (`PrimeReading`), and `divides`/`irred` as word statements
       (`PacketDivides`). All are checked; see the module table.
   (c) the Bézout identity `U·G + V·H = 1` for two distinct accepted irreducible monic labels at a
       prime, by the report's bounded inverse search (formal chapter, `frm:bezout-supplier`): the
       residues `(n·G) rem H` of the multipliers `n < p^e` are scaled to monics by the library's
       inverse, and `H rem D` is again a residue of lower degree, nonzero by irreducibility, until
       the degree is `0`. Done: `MonicDegree`, `ResidueMod`, `InverseStep`, `InverseSearch`
       (`bezout_rows`).
   (d) the scan of `factorSum`. Done: `ScanTransfer` (`divides_transfer`, the local transfer
       `Q = L·(U·W + V·Q)`), `ScanState`, `ScanSurvival` and `FactorBudget`. The scan charges a
       label only when it divides the current residual, so the accounting `r + c = d` is local and
       no invariant quantifies over the unvisited labels; survival of every accepted label is a
       separate induction for one fixed label. Result: `factor_word_bound : [] ⊢ factorWordBound`.
2. The `primeCode` test read as `Primes.prime` (**done**): a positive test gives `prime`
   (`GRH/PrimeReading.prime_of_test`), and every prime passes the test (`GRH/PrimeTest.test_of_prime`),
   so the test is exactly primality (`test_iff_prime`). The analytic route needs both directions
   to see the product `A_m` as a product over primes.
3. The exact exponent `rootDegree(m, 0, 0, 1, p, k) = gcd(m, p^k − 1)` (**done for `k = 1`**:
   `GRH/RootCount.root_degree_one`, a native proof; `k ≥ 2` is open) and the character identity
   (the reading of `A_m` used by the analytic route). For `k = 1` the report's artifacts (part 4) give the
   route: the root-indicator identity, then the count `gcd(m, p − 1)` by two root bounds.
4. The character layer of the disk certificates (`dsk:group-algebra`, `dsk:group-evaluator`,
   `dsk:group-twist`), **done for real characters**: the group algebra of `(Z/q)^×` with its product, norm and
   averaging element (`GroupAlgebra`, `GroupAlgebraAssoc`, `GroupAlgebraSigned`, `GroupAlgebraAverage`),
   evaluation at real characters and the certificate inequality (`GroupAlgebraEval`), the principal,
   quadratic and twisted characters with orthogonality (`QuadraticCharacter`, `QuadraticOrthogonality`,
   `RealCharClosure`, `CrtTwist`), the evaluator (`RootWeight`, `EvaluatorTable`) at the quadratic and
   twisted characters (`MeanZeroBridge`), the twisted vector (`TwistVector`), the residual test of
   `thm:cert` (`CertificateTest`) and the finite tail bound (`AbelBound`, `CharPartialSums`,
   `EvaluatorTail`). The quadratic and principal-twisted lower bounds persist at later truncations
   (`CertifiedLowerBound`, `TwistTail`, `TwistCertifiedLower`). For complex characters, the quartic
   readback and orthogonality (`QuarticCharacter`, `QuarticOrthogonality`) and the Gaussian residual
   inequality (`GaussianEval`) are checked. The analytic bounds `|Û(χ) − F_χ(u)| ≤ ε` remain open.
