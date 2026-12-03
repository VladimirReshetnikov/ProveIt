import New.Reduction.ShortAndEnough

/-!
# The class-representative coordinates of the lifted projected source forms

The lower-lift seesaw identity and the good-projection right translation
formula give a finite sum for each exact lattice coordinate.
-/

noncomputable section

namespace New.Data

open LevelPlaces.LevelForm

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} {D : Data P}

/-- Evaluate one coordinate of a glued-vacuum response at the actual
representative used by the good projection. -/
def thetaVacuumCoordinate (ϑ : D.MFoldTwist) (φ : D.ramifiedSourceForms)
    (g : Gf D.E (D.Y D.m)) (i : WeylIndex (D.Y D.m) D.columnsY) (x : D.Translations) : ℂ :=
  (restrictToYOfEq D.m_eq_two_mul_varrho_add_two
    (chainOfTensor ϑ.toTameChar (φ : D.SourceForm) (D.gluedVacuum x))).val g i

/-- The finite response sum at the source's actual translated representative. -/
theorem compositeLift_coordinate_sum (ϑ : D.MFoldTwist) (Ψ : D.Translations →₀ ℂ)
    (φ : D.ramifiedSourceForms) (g : Gf D.E (D.Y D.m)) (i : WeylIndex (D.Y D.m) D.columnsY) :
    (compositeLift ϑ.toTameChar Ψ (φ : D.SourceForm)).val g i =
      Ψ.sum fun x a ↦ a * thetaVacuumCoordinate ϑ φ g i x := by
  simp only [compositeLift, gluedTensor, Finsupp.sum, map_sum, map_smul,
    thetaVacuumCoordinate]
  simp

/-- The actual target class and Weyl coordinate of the projected, then
lifted, form is a double finite weighted sum at the original indices. -/
theorem exists_theta_projectedPoincare_valueCoord_sum (ϑ : D.MFoldTwist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTwist Ψ ∧
      ∀ (s : D.chosenGL) (φ : D.ramifiedSourceForms)
        (u : ValueIndex (S := D.levelPlaces ϑ.toTameChar) (lastResidueLevel ϑ.toTameChar) D.columnsY),
      valueCoord (D.Θ ϑ (D.projectedPoincare s φ)) u =
        ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) *
          Ψ.sum fun x a ↦ a * thetaVacuumCoordinate ϑ φ
            (u.1.out * firstBlockLift ϑ.toTameChar (t * s)) u.2 x := by
  obtain ⟨Ψ, hΨ, hseesaw⟩ := D.exists_lowerChain_poincare_eq ϑ.toTwist
  refine ⟨Ψ, hΨ, ?_⟩
  intro s φ u
  let z := D.poincare (D.scaledInclusion φ)
  change (lowerChain ϑ.toTameChar (D.goodProjTranslate s z).val).val u.1.out u.2 = _
  rw [lowerChain_goodProjTranslate_apply, hseesaw φ]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, compositeLift_coordinate_sum]

end New.Data

end
