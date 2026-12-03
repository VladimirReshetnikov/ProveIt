import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Mathlib.FieldTheory.Normal.Closure

/-!
# A class-number and tame exponent for base-change values

The class-number power of a finite idele is principal times a unit.
A common exponent of the tame residue characters removes the unit
from the corresponding power of the base-change value.
-/

noncomputable section

open NumberField Finset

namespace New.AutChar.HasWeight

variable {E : Type} [Field E] [CMType E] {μ : AutChar E}
  {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

/-- The algebraic base change of weight sum zero reads the original
finite-idele value. -/
theorem baseChangeAlgebraic_finPart_apply (h : μ.HasWeight e ψ) (y : (𝔸f E)ˣ) :
    (h.baseChangeAlgebraic.val.fst y : ℂ) = μ.baseChange.finPart y := by
  simp [baseChangeAlgebraic, IsHeckeOfType.toAlgebraic]

/-- The common tame exponent kills the base change on every finite
idele that is a unit at each finite place. -/
theorem baseChange_finPart_pow_eq_one_of_ideleUnit (h : μ.HasWeight e ψ)
    (T : ℕ) (hT : ∀ w, ψ w ^ T = 1) (y : (𝔸f E)ˣ) (hy : y ∈ idelesUnitOff ∅) :
    (μ.baseChange.finPart y : ℂ) ^ T = 1 := by
  let U := divStar (finIdeleIncl y)
  let S := h.finite_ramification.toFinset
  have hS (w : FinPlace E) (hw : w ∉ S) : ψ w = 1 := by
    simpa [S] using hw
  have hInt : (U : 𝔸 E).snd ∈ Ô E :=
    snd_mem_Ô_of_mem_integralU1 (divStar_mem_integralU1_empty hy)
  have hArch : (U : 𝔸 E).fst = 1 := (unitary _).one_mem.2
  have hRead : (μ.baseChange.finPart y : ℂ) = μ.val U := by
    simp [HeckeChar.finPart, baseChange_apply_coe_toFun, U]
  rw [hRead, h.apply_eq U hInt, finprod_tame_eq_prod_reduceU1 U hS hInt, hArch]
  simp only [Pi.one_apply, one_zpow, prod_const_one, one_mul, ← prod_pow]
  refine prod_eq_one fun w _ ↦ ?_
  rw [← MulChar.pow_apply_coe, hT w, MulChar.one_apply (Units.isUnit _)]

/-- A principal unit quotient for the class-number power determines
the same embedding product for every character with the given tame
exponent. -/
theorem baseChange_finPart_pow_eq_embeddingProduct_of_unitQuotient (h : μ.HasWeight e ψ)
    (T : ℕ) (hT : ∀ w, ψ w ^ T = 1) {y : (𝔸f E)ˣ} {γ : Eˣ}
    (hγ : y ^ classNumber E / principalIdele γ ∈ idelesUnitOff ∅) :
    (μ.baseChange.finPart y : ℂ) ^ (classNumber E * T) =
      (∏ τ : E →+* ℂ, τ (γ : E) ^ (-h.baseChangeAlgebraic.val.snd.toAdd τ)) ^ T := by
  let u := y ^ classNumber E / principalIdele γ
  have hDecomp : principalIdele γ * u = y ^ classNumber E := by
    rw [mul_comm]
    exact div_mul_cancel _ _
  have hUnit := h.baseChange_finPart_pow_eq_one_of_ideleUnit T hT u hγ
  have hValue : (μ.baseChange.finPart y : ℂ) ^ classNumber E =
      (∏ τ : E →+* ℂ, τ (γ : E) ^ (-h.baseChangeAlgebraic.val.snd.toAdd τ)) *
        (μ.baseChange.finPart u : ℂ) := by
    rw [← h.baseChangeAlgebraic_finPart_apply y, ← Units.val_pow_eq_pow_val, ← map_pow,
      ← hDecomp, map_mul, Units.val_mul, h.baseChangeAlgebraic.property.2 γ,
      h.baseChangeAlgebraic_finPart_apply u]
  rw [pow_mul, hValue, mul_pow, hUnit, mul_one]

/-- The class-number and tame power of the literal base-change value
is a product of field embeddings of one principal generator. -/
theorem baseChange_finPart_pow_eq_embeddingProduct (h : μ.HasWeight e ψ)
    (T : ℕ) (hT : ∀ w, ψ w ^ T = 1) (y : (𝔸f E)ˣ) :
    ∃ γ : Eˣ, y ^ classNumber E / principalIdele γ ∈ idelesUnitOff ∅ ∧
      (μ.baseChange.finPart y : ℂ) ^ (classNumber E * T) =
        (∏ τ : E →+* ℂ, τ (γ : E) ^ (-h.baseChangeAlgebraic.val.snd.toAdd τ)) ^ T := by
  obtain ⟨_, ⟨γ, rfl⟩, u, hu, hDecomp⟩ :=
    Subgroup.mem_sup.1 (pow_classNumber_mem_principal_sup y)
  have hγ : y ^ classNumber E / principalIdele γ ∈ idelesUnitOff ∅ := by
    rwa [← hDecomp, mul_div_cancel_left]
  exact ⟨γ, hγ, h.baseChange_finPart_pow_eq_embeddingProduct_of_unitQuotient T hT hγ⟩

/-- Every embedding of the source CM field takes values in its normal
closure over the rationals, so the same power lies in that field. -/
theorem baseChange_finPart_pow_mem_normalClosure (h : μ.HasWeight e ψ)
    (T : ℕ) (hT : ∀ w, ψ w ^ T = 1) (y : (𝔸f E)ˣ) :
    (μ.baseChange.finPart y : ℂ) ^ (classNumber E * T) ∈ IntermediateField.normalClosure ℚ E ℂ := by
  obtain ⟨γ, _, hPower⟩ := h.baseChange_finPart_pow_eq_embeddingProduct T hT y
  rw [hPower]
  refine pow_mem (prod_mem fun τ _ ↦ zpow_mem ?_ _) _
  let f : E →ₐ[ℚ] ℂ := (RingHom.equivRatAlgHom E ℂ) τ
  exact f.fieldRange_le_normalClosure ⟨(γ : E), rfl⟩

end New.AutChar.HasWeight
