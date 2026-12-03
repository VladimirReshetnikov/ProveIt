import New.Determinant.Chain.SourcePeriodLiftPhase
import New.Reduction.ShortAndEnough

/-!
# Period normalization of the source seesaw and completed Gram matrix

The same chain datum works with the period changed if the seesaw
constant is divided by the phase of the upper lift. Its inverse acts
on the actual projected target columns, hence on their completed
terminal value matrix with the auxiliary columns held fixed.
-/

noncomputable section

namespace New.Data

open Finset Real

open scoped BigOperators

variable {P : Parameters} (D : Data P)

/-- The homogeneous phase of the actual composite lift associated with
a comparison unit in the Chowla–Selberg formula. -/
def periodChainPhase (c : ℂ) : ℂ := D.upperChainPhase (P.chowlaSelbergUnit / c) 1

private theorem periodChainPhase_ne_zero (c : ℂ) (hc0 : c ≠ 0) : D.periodChainPhase c ≠ 0 := by
  have hcs : P.chowlaSelbergUnit ≠ 0 := by
    intro h
    exact (Parameters.jetScale_ne_zero (P := P) (s := D.towerExp))
      (by simp [Parameters.jetScale, Parameters.periodFactor, h])
  simp only [periodChainPhase, upperChainPhase, one_pow, mul_one]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (div_ne_zero hcs hc0)

/-- The full product phase is a unit at any marked absolute value where
the ratio of Chowla–Selberg units has norm one. -/
theorem norm_map_periodChainPhase {F : Type*} [NormedField F] (c : ℂ) (f : ℂ →+* F)
    (h : ‖f (P.chowlaSelbergUnit / c)‖ = 1) : ‖f (D.periodChainPhase c)‖ = 1 := by
  simp only [periodChainPhase, upperChainPhase, one_pow, mul_one, map_prod, norm_prod,
    map_pow, norm_pow, h, Finset.prod_const_one]

/-- The phase is a unit at each original prime-place embedding where
the comparison Chowla–Selberg unit satisfies its local condition. -/
theorem norm_iota_periodChainPhase (c : ℂ) (ι : PrimePadicIso) (hc : ‖ι.iso c‖ = 1) :
    ‖ι.iso (D.periodChainPhase c)‖ = 1 :=
  D.norm_map_periodChainPhase c (ι.iso : ℂ →+* PadicAlgCl ι.prime)
    (P.norm_iota_chowlaSelbergUnit_div_eq_one c ι hc)

/-- The original composite lift with the comparison unit in the source
period and all original translation labels and vacuum data. -/
def compositeLiftWithPeriodUnit (ϑ : D.TameChar) (Ψ : D.Translations →₀ ℂ)
    (φ : D.SourceForm) (c : ℂ) :
    AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  restrictToYOfEq D.m_eq_two_mul_varrho_add_two
      (TensorChain.lift (TensorChain.liftInPairs (fun j => (D.liftKernelWithPeriodUnit ϑ c j).lift))
        φ.val (D.ϱ+1) (D.gluedTensor Ψ))

/-- A seesaw constant for the comparison period, obtained from the
original witnessed constant and the exact upper-chain phase. -/
def seesawConstWithPeriodUnit (c : ℂ) (hc0 : c ≠ 0) : ℂˣ :=
  D.seesawConst / Units.mk0 (D.periodChainPhase c) (D.periodChainPhase_ne_zero c hc0)

/-- Keep the same source chain datum and transport the original seesaw
identity by compensating for the period change in the upper lift. -/
theorem exists_seesawWithPeriodUnit (c : ℂ) (hc0 : c ≠ 0) (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare φ) =
        (D.seesawConstWithPeriodUnit c hc0 : ℂ) • D.compositeLiftWithPeriodUnit ϑ.toTameChar Ψ φ c := by
  obtain ⟨Ψ, hΨ, heq⟩ := (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  refine ⟨Ψ, hΨ, fun φ => ?_⟩
  rw [poincare, heq φ, compositeLiftWithPeriodUnit, D.compositeLiftWithPeriodUnit_eq, smul_smul,
    seesawConstWithPeriodUnit, Units.val_div_eq_div_val]
  change (D.seesawConst : ℂ) • D.compositeLift ϑ.toTameChar Ψ φ =
    ((D.seesawConst : ℂ) / D.periodChainPhase c * D.periodChainPhase c) •
      D.compositeLift ϑ.toTameChar Ψ φ
  rw [div_mul_cancel₀ _ (D.periodChainPhase_ne_zero c hc0)]

/-- The actual projected Poincaré form, using the inverse of the
compensated seesaw constant. -/
def projectedPoincareWithPeriodUnit (c : ℂ) (hc0 : c ≠ 0) (s : D.chosenGL) :
    D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.goodPoincare s ∘ₗ (((D.seesawConstWithPeriodUnit c hc0)⁻¹ : ℂˣ).val • D.ramifiedSourceForms.subtype)

/-- The new inverse seesaw constant scales the actual target form by
the same homogeneous factor as the original upper lift. -/
theorem projectedPoincareWithPeriodUnit_eq (c : ℂ) (hc0 : c ≠ 0) (s : D.chosenGL)
    (φ : D.ramifiedSourceForms) :
    D.projectedPoincareWithPeriodUnit c hc0 s φ = D.periodChainPhase c • D.projectedPoincare s φ := by
  simp only [projectedPoincareWithPeriodUnit, projectedPoincare, scaledInclusion,
    LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul,
    seesawConstWithPeriodUnit, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
  change ((D.seesawConst : ℂ) / D.periodChainPhase c)⁻¹ • D.goodPoincare s φ =
    (D.periodChainPhase c * (D.seesawConst : ℂ)⁻¹) • D.goodPoincare s φ
  rw [inv_div, div_eq_mul_inv]

/-- Changing the period unit in every short form by the witnessed
comparison and keeping the same auxiliaries preserves the completed
Gram determinant for the actual untwisted target coordinate metric. -/
theorem det_completed_targetWithPeriodUnit {J A : Type} [Fintype J] [Fintype A]
    [DecidableEq J] [DecidableEq A] (c : ℂ) (hc0 : c ≠ 0)
    (hc : ∀ τ : Gal(ℂ/P.K),
      (P.cmCurve.galConjugate τ).area * ‖τ c‖ ^ 2 =
        π * rexp (chowlaSelbergConst P.d) * (2 * π / √P.d))
    (s : J → D.chosenGL) (φ : J → D.ramifiedSourceForms) (z : A → D.targetForms)
    (σ : ℂ ≃+* ℂ) :
    (formGram (D.targetLattice.gramMatrix.map (↑)) (D.targetLattice.conjCoord σ ∘
      Sum.elim (fun j => D.projectedPoincareWithPeriodUnit c hc0 (s j) (φ j)) z)).det =
    (formGram (D.targetLattice.gramMatrix.map (↑)) (D.targetLattice.conjCoord σ ∘
      Sum.elim (fun j => D.projectedPoincare (s j) (φ j)) z)).det := by
  let y : J ⊕ A → D.targetForms := Sum.elim (fun j => D.projectedPoincare (s j) (φ j)) z
  let u : J ⊕ A → ℂ := Sum.elim (fun _ => D.periodChainPhase c) (fun _ => 1)
  have hy : Sum.elim (fun j => D.projectedPoincareWithPeriodUnit c hc0 (s j) (φ j)) z =
      fun j => u j • y j := by
    funext j
    cases j with
    | inl j => exact D.projectedPoincareWithPeriodUnit_eq c hc0 (s j) (φ j)
    | inr j => exact (one_smul ℂ (z j)).symm
  have hu (j : J ⊕ A) : ‖σ (u j)‖ = 1 := by
    cases j with
    | inl j =>
      exact D.norm_map_periodChainPhase c (σ : ℂ →+* ℂ)
        (P.norm_chowlaSelbergUnit_div_eq_one c hc0 hc σ)
    | inr j => simp [u]
  rw [hy]
  exact D.targetLattice.det_formGram_conjCoord_phase σ y u hu

end New.Data

end
