import Lib.General.Algebra.HeckeTransferIntegerTable
import New.UpperBound.Divisibility.ValuationAtNonSplitPrimes

/-!
# The character dependence of the original Hecke transfer coefficients
-/

open NumberField Finset

namespace New.Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-- The integer part of the source reciprocal coefficient, given by
the same finite prefix at character value one. -/
def heckeTransferIntegerReciprocalCoefficient (q z rank width cutoff i : ℕ) : ℤ :=
  (PowerSeries.heckeTransferIntegerReciprocalPrefix q z rank width cutoff).getD i 0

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
  simpa only [heckeTransferInversePrefix, heckeTransferIntegerReciprocalCoefficient,
    PowerSeries.heckeTransferIntegerReciprocalPrefix_eq, hCoeff] using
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

/-- The original coefficient is read from the computed integer table
and multiplied by the appropriate power of its character. -/
theorem IsMarked.heckeTransferCoefficient_eq_integerTable (hΛ : D.IsMarked Λ)
    {l : FinPlace D.E} (hl : l ∈ Λ) (ϑ : D.TameChar) (z e : ℕ)
    {cutoff i i' : ℕ} (hi : i ≤ cutoff) (hi' : i' ≤ i) :
    let χ : embValRing := ⟨(D.chainChar ϑ (e + 1)).baseChange.atUniformizer l,
      (hΛ.norm_baseChange_atUniformizer hl ϑ (e + 1)).le⟩
    let table := PowerSeries.heckeTransferIntegerTable l.q z (D.n e) (D.t + 1) cutoff
    hΛ.heckeTransferCoefficient hl ϑ z e cutoff i i' =
      χ ^ (i - i') * (((table.getD i []).getD i' 0 : ℤ) : embValRing) := by
  dsimp only
  rw [PowerSeries.heckeTransferIntegerTable_getD l.q z (D.n e) (D.t + 1) cutoff hi hi']
  exact hΛ.heckeTransferCoefficient_eq_integer_factor hl ϑ z e hi hi'

/-- At the original cutoff, the actual lifted form satisfies
the transfer identity with the computed signed integer table and
the literal unramified character powers. -/
theorem IsWeakChainDatum.sum_heckeTransferIntegerTable_lift_eq_smul
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (H : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hΛ : D.IsMarked Λ) {l : FinPlace D.E} (hl : l ∈ Λ)
    (hl_split : star l ≠ l) {z : ℕ} (hq : l.q = z ^ 2) (e : ℕ)
    (x : D.Translations) (hx : x ∈ Ψ.support)
    (φ : D.FormX e) (hφ : φ ∈ sphericalAt (algFormRep D.columnCount (D.lastEntry e)) l)
    {i : ℕ} (hi : i ≤ D.ceilLogLifts p) :
    let χ := (D.chainChar ϑ (e + 1)).baseChange.atUniformizer l
    let table := PowerSeries.heckeTransferIntegerTable l.q z (D.n e) (D.t + 1) (D.ceilLogLifts p)
    let Θ := (D.liftKernel ϑ e).lift (D.translateDatum x e)
    ∑ i' ≤ i, (χ ^ (i - i') * ((table.getD i []).getD i' 0 : ℤ)) •
        heckeSplit (algFormRep D.columnCount (D.lastEntry (e + 1))) hl_split i' (Θ φ) =
      (z ^ ((D.t + 1) * i) * l.q ^ i.choose 2 : ℂ) •
        Θ (heckeSplit (algFormRep D.columnCount (D.lastEntry e)) hl_split i φ) := by
  have hCut : D.ceilLogLifts p ≤ D.k := D.nat_le_of_hasLogBound
  obtain ⟨_, hLift⟩ := H.sum_heckeTransferCoefficient_lift_eq_smul hQ hΛ hl hl_split hq e
    (D.ceilLogLifts p) x hx φ hφ
  dsimp only
  refine Eq.trans (sum_congr rfl fun i' hi' ↦ ?_) (hLift i (hi.trans (hCut.trans (D.k_le_n e))) hi)
  congr 1
  simpa using congrArg (fun a : embValRing ↦ (a : ℂ))
    (hΛ.heckeTransferCoefficient_eq_integerTable hl ϑ.toTameChar z e hi (mem_Iic.1 hi')).symm

end New.Data
