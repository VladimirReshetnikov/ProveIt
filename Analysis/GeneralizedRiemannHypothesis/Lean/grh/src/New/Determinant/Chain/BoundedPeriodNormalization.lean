import Lib.CM.FiniteChowlaSelbergField
import New.Derivatives.Field.FiniteVacuumRoot
import New.Determinant.Chain.SeesawPeriodPhase

/-!
# A bounded comparison normalization for the original terminal forms

Use the constructive Chowla–Selberg witness and the original vacuum
root in one field. The comparison uses the compensated source seesaw
constant, which preserves the completed Gram determinant.
-/

noncomputable section

namespace New

open NumberField IntermediateField Module Polynomial Real NeZero

namespace Parameters

variable (P : Parameters) (s : ℕ)

/-- The original vacuum root and a Chowla–Selberg comparison unit can
be represented in a single bounded field. Their quotient is the
comparison for the source `periodFactor`. -/
theorem exists_bounded_periodFactorField :
    ∃ L : IntermediateField P.K ℂ, Module.Finite P.K L ∧
      finrank P.K L ≤ (classNumber P.K) * (12 * classNumber P.K) ^ (classNumber P.K + 2) *
        (Core.numInfPlaces (P.E s) * classNumber (P.E s)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ c ∈ L ∧ P.vacuumRoot s ∈ L ∧ P.vacuumRoot s / c ∈ L ∧
        (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ c‖ = 1) ∧
        ∀ σ : Gal(ℂ/P.K),
          (P.cmCurve.galConjugate σ).area * ‖σ c‖ ^ 2 =
            π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d) := by
  obtain ⟨L₀, hFinite, hDim, c, hc, hLocal, hArea⟩ := P.cmCurve.exists_bounded_chowlaSelbergUnit
  let e := Core.numInfPlaces (P.E s) * classNumber (P.E s)
  let u := P.vacuumRoot s
  let a : P.K := ⟨u ^ e, P.vacuumRoot_pow_classNumber_mem s⟩
  have he : e ≠ 0 := (Nat.mul_pos Fintype.card_pos (classNumber_pos _)).ne'
  have hu : IsIntegral P.K u := ⟨X ^ e - Polynomial.C a, monic_X_pow_sub_C a he, by simp [a]⟩
  let L₁ := P.K⟮u⟯
  have hFinite' : Module.Finite P.K L₁ := IntermediateField.adjoin.finiteDimensional hu
  have hDim' : finrank P.K L₁ ≤ e := by
    rw [IntermediateField.adjoin.finrank hu]
    exact P.natDegree_minpoly_vacuumRoot_le s
  let L : IntermediateField P.K ℂ := L₀ ⊔ L₁
  have hMem₀ : c ∈ L := (le_sup_left : L₀ ≤ L) hc
  have hMem₁ : u ∈ L := (le_sup_right : L₁ ≤ L)
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  have hc0 : c ≠ 0 := fun hzero => by
    simpa [hzero, pi_ne_zero, ne] using hArea 1
  exact ⟨L, inferInstance,
    (IntermediateField.finrank_sup_le L₀ L₁).trans (Nat.mul_le_mul hDim hDim'),
    c, hc0, hMem₀, hMem₁, L.div_mem hMem₁ hMem₀, hLocal, hArea⟩

end Parameters

namespace Data

variable {P : Parameters} (D : Data P)

/-- A period comparison in a bounded field gives the same completed
terminal Gram determinant at each complex automorphism. -/
theorem exists_bounded_periodUnit_for_completed_target {J A : Type}
    [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]
    (s : J → D.chosenGL) (φ : J → D.ramifiedSourceForms) (z : A → D.targetForms) :
    ∃ L : IntermediateField P.K ℂ, Module.Finite P.K L ∧
      finrank P.K L ≤ (classNumber P.K) * (12 * classNumber P.K) ^ (classNumber P.K + 2) *
        (Core.numInfPlaces (P.E D.towerExp) * classNumber (P.E D.towerExp)) ∧
      ∃ (c : ℂ) (hc0 : c ≠ 0), c ∈ L ∧ P.vacuumRoot D.towerExp / c ∈ L ∧
        (∀ ι : PrimePadicIso, ‖ι.iso (D.periodChainPhase c)‖ = 1) ∧
        ∀ σ : ℂ ≃+* ℂ,
          (formGram (D.targetLattice.gramMatrix.map (↑)) (D.targetLattice.conjCoord σ ∘
            Sum.elim (fun j => D.projectedPoincareWithPeriodUnit c hc0 (s j) (φ j)) z)).det =
          (formGram (D.targetLattice.gramMatrix.map (↑)) (D.targetLattice.conjCoord σ ∘
            Sum.elim (fun j => D.projectedPoincare (s j) (φ j)) z)).det := by
  obtain ⟨L, hFinite, hDim, c, hc0, hc, _, hPeriod, hLocal, hArea⟩ :=
    P.exists_bounded_periodFactorField D.towerExp
  refine ⟨L, hFinite, hDim, c, hc0, hc, hPeriod, ?_,
    D.det_completed_targetWithPeriodUnit c hc0 hArea s φ z⟩
  intro ι
  let : Fact (Nat.Prime ι.prime) := ⟨ι.prime.prop⟩
  let : PadicPlace ι.prime := ι.place
  have h := hLocal ι.prime
  change ‖ι.place.ιₚ c‖ = 1 at h
  rw [ι.norm_place] at h
  exact D.norm_iota_periodChainPhase c ι h

end Data

end New

end
