import Lib.General.Algebra.HeckeTransferIntegerCoefficients
import New.UpperBound.Divisibility.ValuationAtNonSplitPrimes

/-!
# The character dependence of the original Hecke transfer coefficients
-/

noncomputable section

open NumberField

namespace New.Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-- The integer part of the source reciprocal coefficient, given by
the same finite prefix at character value one. -/
noncomputable def heckeTransferIntegerReciprocalCoefficient (q z rank width cutoff i : ℕ) : ℤ :=
  (PowerSeries.inverseOnePrefix
    (fun j ↦ PowerSeries.coeff j (PowerSeries.heckeTransferFactors q z rank width (1 : ℤ)))
    cutoff).getD i 0

/-- Each source reciprocal coefficient uses one power of the literal
unramified character. The integer part is independent of the character. -/
theorem IsMarked.heckeTransferInversePrefix_getD_integer_factor (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (ϑ : D.TameChar) (z e : ℕ)
    {cutoff i : ℕ} (hi : i ≤ cutoff) :
    let χ : embValRing := ⟨(D.chainChar ϑ (e + 1)).baseChange.atUniformizer l,
      (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩
    (hΛ.heckeTransferInversePrefix hl ϑ z e cutoff).getD i 0 =
      χ ^ i * (heckeTransferIntegerReciprocalCoefficient l.q z (D.n e) (D.t + 1) cutoff i :
        embValRing) := by
  let χ : embValRing := ⟨(D.chainChar ϑ (e + 1)).baseChange.atUniformizer l,
    (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩
  have hFactors : (hΛ.heckeTransferPolynomial hl ϑ z e : PowerSeries embValRing) =
      PowerSeries.heckeTransferFactors l.q z (D.n e) (D.t + 1) χ := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [heckeTransferPolynomial, PowerSeries.heckeTransferFactors, map_prod, map_sub,
      map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
      Polynomial.coe_X, χ]
  have hCoeff (j : ℕ) :
      PowerSeries.coeff j (PowerSeries.heckeTransferFactors l.q z (D.n e) (D.t + 1) χ) =
        (hΛ.heckeTransferPolynomial hl ϑ z e).coeff j := by
    rw [← hFactors, Polynomial.coeff_coe]
  simpa only [heckeTransferInversePrefix, heckeTransferIntegerReciprocalCoefficient, hCoeff] using
    PowerSeries.inverseOnePrefix_heckeTransferFactors_getD l.q z (D.n e) (D.t + 1) χ hi

/-- At a live position of the original triangular table, the character
dependence is its degree-drop power. -/
theorem IsMarked.heckeTransferCoefficient_eq_integer_factor (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (ϑ : D.TameChar) (z e : ℕ)
    {cutoff i i' : ℕ} (hi : i ≤ cutoff) (hi' : i' ≤ i) :
    let χ : embValRing := ⟨(D.chainChar ϑ (e + 1)).baseChange.atUniformizer l,
      (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩
    hΛ.heckeTransferCoefficient hl ϑ z e cutoff i i' =
      χ ^ (i - i') * (((-1) ^ (i + i') * (l.q : ℤ) ^ i'.choose 2 *
        heckeTransferIntegerReciprocalCoefficient l.q z (D.n e) (D.t + 1) cutoff
          (i - i') : ℤ) : embValRing) := by
  dsimp only
  rw [heckeTransferCoefficient, ite_eq_left ⟨hi, hi'⟩,
    hΛ.heckeTransferInversePrefix_getD_integer_factor hl ϑ z e ((Nat.sub_le i i').trans hi)]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_add]
  ac_rfl

end New.Data
