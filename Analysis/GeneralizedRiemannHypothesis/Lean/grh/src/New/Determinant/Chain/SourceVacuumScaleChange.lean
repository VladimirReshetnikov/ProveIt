import New.Determinant.Chain.VacuumScaleGramChange
import New.Reduction.ShortAndEnough

/-!
# Comparing the original short columns after a rank-one vacuum change

The change is homogeneous in the literal translated and glued vacuum
data. Dividing the original seesaw constant by that scalar preserves
the seesaw relation with its previous chain datum. Taking the inverse
then scales the projected target forms and gives the exact completed
Gram magnitude change.
-/

noncomputable section

namespace New.Data

open Space

variable {P : Parameters} (D : Data P)

/-- Translate the original vacuum with the alternative rank-one scale. -/
def translateDatumWithVacuumScale (c : ℂ) (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
  (D.homX j).heisenbergFinPart (x j)
    ⟨c ^ Fintype.card (D.X (j+1) × D.X j) • (D.homX j).vacElem,
      SMulMemClass.smul_mem _ (by simp)⟩

/-- The exact scalar change on each original translated vacuum datum. -/
theorem translateDatumWithVacuumScale_eq (c : ℂ) (x : D.Translations) (j : ℕ) :
    D.translateDatumWithVacuumScale c x j =
      (c / P.vacuumScale D.towerExp) ^ Fintype.card (D.X (j+1) × D.X j) • D.translateDatum x j := by
  have hc : c / P.vacuumScale D.towerExp * P.vacuumScale D.towerExp = c :=
    div_mul_cancel₀ _ (P.vacuumScale_ne_zero D.towerExp)
  simpa only [hc, translateDatumWithVacuumScale] using
    (translateDatum_mul_vacuumScale (D := D) (c / P.vacuumScale D.towerExp) x j)

/-- Keep the original chain coefficients and glue the changed vacua. -/
def gluedTensorWithVacuumScale (c : ℂ) (Ψ : D.Translations →₀ ℂ) : D.ChainTensor :=
  Ψ.sum fun x w => w • TensorChain.pure
    (D.gluedDoubleLiftDatum (D.translateDatumWithVacuumScale c x)) (D.ϱ+1)

/-- The common scalar for all original upper lifts for this change. -/
def vacuumScaleChainRatio (c : ℂ) : ℂ :=
  (c / P.vacuumScale D.towerExp) ^ D.upperVacuumExponent

set_option maxHeartbeats 800000 in
/-- The exact common scalar in the glued tensor of the upper chain. -/
theorem gluedTensorWithVacuumScale_eq (c : ℂ) (Ψ : D.Translations →₀ ℂ) :
    D.gluedTensorWithVacuumScale c Ψ = D.vacuumScaleChainRatio c • D.gluedTensor Ψ := by
  have hTranslate (x : D.Translations) : D.translateDatumWithVacuumScale c x =
      fun j => (c / P.vacuumScale D.towerExp) ^ Fintype.card (D.X (j+1) × D.X j) • D.translateDatum x j :=
    funext (D.translateDatumWithVacuumScale_eq c x)
  have hPhase : D.gluedTensorWithVacuumScale c Ψ =
      D.phaseGluedTensor (c / P.vacuumScale D.towerExp) Ψ := by
    simp only [gluedTensorWithVacuumScale, phaseGluedTensor, hTranslate]
    rfl
  rw [hPhase, D.phaseGluedTensor_eq]
  have h := D.upperChainPhase_one_eq_pow (c / P.vacuumScale D.towerExp)
  simp only [upperChainPhase, one_pow, one_mul] at h
  rw [vacuumScaleChainRatio, ← h]
  rfl

/-- The source upper lift using the alternative rank-one scale. -/
def compositeLiftWithVacuumScale (c : ℂ) (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ)
    (φ : D.SourceForm) : AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  restrictToYOfEq D.m_eq_two_mul_varrho_add_two (D.chainOfTensor ϑ φ (D.gluedTensorWithVacuumScale c Ψ))

/-- The vacuum change factors out of the original glued upper lift. -/
theorem compositeLiftWithVacuumScale_eq (c : ℂ) (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ)
    (φ : D.SourceForm) :
    D.compositeLiftWithVacuumScale c ϑ Ψ φ = D.vacuumScaleChainRatio c • D.compositeLift ϑ Ψ φ := by
  simp only [compositeLiftWithVacuumScale, D.gluedTensorWithVacuumScale_eq, map_smul, compositeLift]

private theorem vacuumScaleChainRatio_ne_zero (c : ℂ) (hc : c ≠ 0) : D.vacuumScaleChainRatio c ≠ 0 :=
  pow_ne_zero _ (div_ne_zero hc (P.vacuumScale_ne_zero D.towerExp))

/-- Compensation for the vacuum change in the original seesaw. -/
def seesawConstWithVacuumScale (c : ℂ) (hc : c ≠ 0) : ℂˣ :=
  D.seesawConst / Units.mk0 (D.vacuumScaleChainRatio c) (D.vacuumScaleChainRatio_ne_zero c hc)

set_option maxHeartbeats 800000 in
/-- The same translations and coefficients work in the compensated
seesaw, and the changed glued tensor retains joint invariance. -/
theorem exists_seesawWithVacuumScale (c : ℂ) (hc : c ≠ 0) (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
      (D.gluedTensorWithVacuumScale c Ψ).IsInvariant ϑ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare φ) =
        (D.seesawConstWithVacuumScale c hc : ℂ) • D.compositeLiftWithVacuumScale c ϑ.toTameChar Ψ φ := by
  obtain ⟨Ψ, hΨ, heq⟩ := (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  refine ⟨Ψ, hΨ, ?_, fun φ => ?_⟩
  · rw [D.gluedTensorWithVacuumScale_eq]
    intro b hb
    simp only [_root_.map_smul, hΨ.isInvariant b hb]
  · rw [poincare, heq φ, D.compositeLiftWithVacuumScale_eq, smul_smul,
      seesawConstWithVacuumScale, Units.val_div_eq_div_val]
    change (D.seesawConst : ℂ) • D.compositeLift ϑ.toTameChar Ψ φ =
      ((D.seesawConst : ℂ) / D.vacuumScaleChainRatio c * D.vacuumScaleChainRatio c) •
        D.compositeLift ϑ.toTameChar Ψ φ
    rw [div_mul_cancel₀ _ (D.vacuumScaleChainRatio_ne_zero c hc)]

/-- The original projection with the inverse of the compensated seesaw
constant. -/
def projectedPoincareWithVacuumScale (c : ℂ) (hc : c ≠ 0) (s : D.chosenGL) :
    D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.goodPoincare s ∘ₗ (((D.seesawConstWithVacuumScale c hc)⁻¹ : ℂˣ).val • D.ramifiedSourceForms.subtype)

/-- The actual short projection changes by the common vacuum ratio. -/
theorem projectedPoincareWithVacuumScale_eq (c : ℂ) (hc : c ≠ 0) (s : D.chosenGL)
    (φ : D.ramifiedSourceForms) :
    D.projectedPoincareWithVacuumScale c hc s φ = D.vacuumScaleChainRatio c • D.projectedPoincare s φ := by
  simp only [projectedPoincareWithVacuumScale, projectedPoincare, scaledInclusion,
    LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
    seesawConstWithVacuumScale, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
  change ((D.seesawConst : ℂ) / D.vacuumScaleChainRatio c)⁻¹ • D.goodPoincare s φ =
    (D.vacuumScaleChainRatio c * (D.seesawConst : ℂ)⁻¹) • D.goodPoincare s φ
  rw [inv_div, div_eq_mul_inv]

/-- At every marked complex automorphism, the completed Gram norm
changes by the specified power of the ratio of rank-one vacuum scales. -/
theorem norm_det_completed_targetWithVacuumScale {J A : Type} [Fintype J] [Fintype A]
    [DecidableEq J] [DecidableEq A] (c : ℂ) (hc : c ≠ 0) (s : J → D.chosenGL)
    (φ : J → D.ramifiedSourceForms) (z : A → D.targetForms) (σ : ℂ ≃+* ℂ) :
    ‖(formGram (D.targetLattice.gramMatrix.map (↑)) (D.targetLattice.conjCoord σ ∘
      Sum.elim (fun j => D.projectedPoincareWithVacuumScale c hc (s j) (φ j)) z)).det‖ =
    ‖σ (c / P.vacuumScale D.towerExp)‖ ^ (D.upperVacuumExponent * (2 * Fintype.card J)) *
      ‖(formGram (D.targetLattice.gramMatrix.map (↑)) (D.targetLattice.conjCoord σ ∘
      Sum.elim (fun j => D.projectedPoincare (s j) (φ j)) z)).det‖ := by
  simp only [D.projectedPoincareWithVacuumScale_eq]
  simpa only [vacuumScaleChainRatio, map_pow, norm_pow, ← pow_mul] using
    D.targetLattice.norm_det_completed_scale_short σ (fun j => D.projectedPoincare (s j) (φ j))
      z (D.vacuumScaleChainRatio c)

end New.Data

end
