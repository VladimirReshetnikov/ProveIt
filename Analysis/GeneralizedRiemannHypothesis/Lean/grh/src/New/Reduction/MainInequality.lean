import New.Determinant.Twist.LongForms
import New.Reduction.ShortAndEnough

/-!
# The main inequality

One covolume, corrected by an index, is bounded from both sides. Write `dim` for the dimension of
the target (`targetDim`), `mainAmount` for the main amount and `rem` for the total remainder
(`totalRemainder`), weighted sums over primes less their expected values. Theorems A and B give a
family of `n ≤ dim` target forms, a bound `V` for the logarithm of the squared covolume of its lifts
(`TwistedLattice.CovolumeLe`) and a bound `δ` for its index after local rescaling
(`TwistedLattice.IndexLe`). Write `G` for the lower bound `D.gainBudget` on the rounded gains.
Up to errors, Theorem C and the short-form bound give

    mainAmount ≤ (V + 2 δ - 2 n G) / dim ≤ mainAmount - (n / dim) m rem.

Notions from other files:

* `Data P`: the data for the parameters `P` (a modulus `q₀` and a prime `d`). They bundle
  scales `x`, `x₁`, `b` in prescribed ranges (`D.logB = log b`), the number `D.m` of lifts, a set
  of places of the CM field `D.E`, the `b`-places, which carry the weight `b`, and primes for the
  levels. `D.a = x b`, and `D.f` is the number of infinite places of `D.E`.
* `D.projectedPoincare g`: the translate `g 𝔭` by `g : D.chosenGL` of a fixed linear map `𝔭` from
  the source `D.ramifiedSourceForms` to the target `D.targetForms`.
* `D.integralRamified`: the source forms that are integral at every `ι : PrimePadicIso`.
* `D.errorUnit`: the unit of loss `f a log³ b`.

## The inputs

* Theorem A: (a) `span_short_integralRamified_eq_top` (size) and (b) `indexLe_projectedPoincare`
  (index).
* Theorem B: `enough_forms`.
* Theorem C: `integral_forms_long`, from a twist for each prime
  (`TwistedLattice.covolume_add_index_nonneg`) and the height of `Z(1) / Z(ξ_ι)`
  (`heightLe_chainDeterminant_one_div`).
* Hadamard's bound for the covolume: `TwistedLattice.covolumeLe_of_normSqAt_le`.
* The sign of the main amount: `mainAmount_nonneg`.

## What cancels, and where

* The main amount, between the upper and the lower bound: the comparison step of
  `star_inequality`.
* The rounded gains `2 n G` in the size of the chain and in the lower bound from the product
  formula cancel in `star_inequality`.
* The constant `c₁ = (logDerivMean d 1 1).re`, between the period and the expected value
  `a (log (a / κ̄) + c₁)` of the prime sums:
  `jetSize_sub_mainPrimeSum_le`.
* The excesses `a log (κ̄ M rd_E / 2π)` of the `m` lifts, against `a log N`, up to `O(a log b)`.
  Here `κ̄` is the geometric mean of the weights `κ` over the `f` places and `rd_E` is the root
  discriminant of `E`:
  `mul_jetSize_sub_mainPrimeSum_sub_le`.
* The main terms `log x`, `log x₁` and `c₁` of the prime sums, against their expected value:
  `totalRemainder_eq`.
* A constant that depends on `q₀`, between the two cut-offs: `sum_aPlaces_primeSum`.

## The errors per dimension

| source   | where             | amount                              |
|----------|-------------------|-------------------------------------|
| size     | Theorem A (a)     | `f a log⁴ b`                        |
| index    | Theorems A (b), B | `6 f a log⁴ b`                      |
| covolume | Theorem C         | `3 f a log⁴ b`                      |

The table includes the doubled index. The three terms sum to `10 f a log⁴ b`. The family
has `11 n ≥ 10 dim`, giving `m rem ≤ 11 f a log⁴ b`.

## Relation to the literature

Earlier bounds for sums over primes by size against divisibility: Pritsker, The Gelfond–Schnirelman
method in prime number theory, 2005; Granville–Stark, ABC implies no Siegel zeros for L-functions of
characters with negative discriminant, 2000; Bombieri, Counting points on curves over finite fields,
Sém. Bourbaki 430, 1973; van Frankenhuijsen, The Riemann hypothesis for function fields over a
finite field, 2008.
-/

namespace New

open Real Finset Data Module Submodule

/-- **Main inequality.** For the data `D` we have `m rem ≤ 11 f a log⁴ b`.

The parameters `P` are a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. The scales are
integers with `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`log log b ≥ 10¹² P.constantBound`. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ 11 * (D.f * D.a * D.logB ^ 4) := by
  -- Choose many independent images of short integral forms, bound their covolume and index from
  -- above, and compare with the lower bound `integral_forms_long`.
  obtain ⟨h_dim_pos, t, ht_card, h_fill⟩ : 0 < D.targetDim ∧ ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 3 * D.targetDim * D.logB ∧
      ((1 : ℝ) - (2 * D.x₁ ^ 2 * D.b + 1)⁻¹) * D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.projectedPoincare g).range) :=
    D.enough_forms
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss + 2 * D.gainBudget
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincare g φ)).normSqAt σ ≤ exp logNormSq}
  have h_span : span ℂ short = ⊤ := D.span_short_integralRamified_eq_top
  -- The family: among the forms `D.projectedPoincare g φ` with `g ∈ t` and `φ` short, a basis of
  -- their span.
  obtain ⟨n, y, h_indep, h_many, hy⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ ((1 : ℝ) - (2 * D.x₁ ^ 2 * D.b + 1)⁻¹) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.projectedPoincare g '' short := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.projectedPoincare g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.projectedPoincare g).range := by
      simp only [images, span_iUnion₂, span_image, h_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  -- Covolume: each form has squared length at most `exp logNormSq`.
  have h_cov : D.targetLattice.CovolumeLe y (n * logNormSq) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  -- Index: each translate in `t` contributes `errorUnit` per dimension of the source.
  have h_index : D.targetLattice.IndexLe y (D.targetDim * (3 * loss)) D.gainExponent := by
    have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    have hy_int (i : Fin n) : ∃ g ∈ t, y i ∈ D.projectedPoincare g '' D.integralRamified := by
      obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
      exact ⟨g, hg, φ, hφ_int, hφ_eq⟩
    refine (D.indexLe_projectedPoincare t hy_int).mono ?_
    calc #t * finrank ℂ D.ramifiedSourceForms * D.errorUnit
        ≤ 3 * D.targetDim * D.logB * D.errorUnit := by grw [ht_card]
      _ = D.targetDim * (3 * loss) := by dsimp [loss, errorUnit]; ring
  -- Comparison: as `mainAmount + loss ≥ 0` and `n ≤ targetDim`, the terms `targetDim · mainAmount`
  -- cancel.
  have h_long :
      D.targetDim * (D.mainAmount - 3 * loss) + 2 * n * D.gainBudget ≤
        n * logNormSq + 2 * (D.targetDim * (3 * loss)) :=
    integral_forms_long h_indep h_many h_index D.eventually_gainBudget_le h_cov
  have h_loss_pos : 0 < loss := HasLogBound.pos D
  have h_main : n * (D.mainAmount + loss) ≤ D.targetDim * (D.mainAmount + loss) :=
    mul_le_mul_of_nonneg_right hn_le (add_nonneg D.mainAmount_nonneg h_loss_pos.le)
  have h_both : n * (D.m * D.totalRemainder) ≤ D.targetDim * (10 * loss) := by
    dsimp only [logNormSq] at h_long
    linarith only [h_long, h_main]
  -- The completed dimensions account for less than one eleventh of the target.
  have h_share : (2 * D.x₁ ^ 2 * D.b + 1)⁻¹ ≤ (11 : ℝ)⁻¹ := D.le_of_hasLogBound
  have h_rank : (10 : ℝ) * D.targetDim ≤ 11 * n := by
    have h := mul_le_mul_of_nonneg_right h_share D.targetDim.cast_nonneg
    linarith only [h, h_many]
  have hn_pos : 0 < (n : ℝ) := by linarith [show (0 : ℝ) < D.targetDim by exact_mod_cast h_dim_pos]
  apply le_of_mul_le_mul_left _ hn_pos
  linarith only [h_both, mul_le_mul_of_nonneg_right h_rank h_loss_pos.le]

end New
