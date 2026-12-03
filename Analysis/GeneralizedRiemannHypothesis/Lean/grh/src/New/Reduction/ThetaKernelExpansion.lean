import New.Reduction.ShortAndEnough

/-!
# The finite kernel paths in a projected target coordinate

Expand the glued chain datum to the original weak chain datum. Its lower
lift is a finite sum over intermediate class paths and translation support.
The final branching operator acts on that same kernel sum at the border
embedding.
-/

noncomputable section

namespace New.Data

open LevelPlaces.LevelForm NumberField Matrix Space
open scoped BigOperators Matrix

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} {D : Data P}

/-- The original restriction of the finite kernel sum at a target point. -/
def restrictedKernelSum (ϑ : D.MFoldTwist) (Ψ : D.Translations →₀ ℂ)
    (φ : D.SourceForm) (y : Gf D.E (D.Y D.m)) : WeylIndex (D.Y D.m) D.columnsY → ℂ :=
  let g : ∀ j : ℕ, Gf D.E (D.X j) := Pi.mulSingle D.m (D.borderU y)
  let a : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  a • D.branching.map (↑) *ᵥ
    (∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ x ∈ Ψ.support,
      Ψ x • kernelProduct (D.liftKernel ϑ.toTameChar) (D.translateDatum x) φ (classPoints c g) D.m)

/-- The actual weak chain coordinate is its finite kernel-path sum, including
the normalization scalar and the original branching matrix. -/
theorem restrictedChain_eq_restrictedKernelSum (ϑ : D.MFoldTwist) {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsWeakChainDatum ϑ.toTwist Ψ) (φ : D.SourceForm) (y : Gf D.E (D.Y D.m)) :
    (restrictedChain ϑ.toTameChar Ψ φ).val y = restrictedKernelSum ϑ Ψ φ y := by
  let g : ∀ j : ℕ, Gf D.E (D.X j) := Pi.mulSingle D.m (D.borderU y)
  let a : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have sum := chainCombination_eq_sum hΨ.isJointlyInvariant φ g
  have atBorder : (chainCombination ϑ.toTameChar Ψ D.translateDatum D.m φ).val (D.borderU y) =
      ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ x ∈ Ψ.support,
        Ψ x • kernelProduct (D.liftKernel ϑ.toTameChar) (D.translateDatum x) φ (classPoints c g) D.m := by
    simpa [g] using sum
  change a • D.branching.map (↑) *ᵥ
    ((chainCombination ϑ.toTameChar Ψ D.translateDatum D.m φ).val (D.borderU y)) = _
  unfold restrictedKernelSum
  rw [atBorder]

/-- A target value coordinate of the actual projected source form, expanded
into good projection and finite source kernel paths with the true branch
normalization at each translated representative. -/
theorem exists_theta_projectedPoincare_kernel_sums (ϑ : D.MFoldTwist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsWeakChainDatum ϑ.toTwist Ψ ∧
      ∀ (s : D.chosenGL) (φ : D.ramifiedSourceForms)
        (u : ValueIndex (S := D.levelPlaces ϑ.toTameChar) (lastResidueLevel ϑ.toTameChar) D.columnsY),
      valueCoord (D.Θ ϑ (D.projectedPoincare s φ)) u =
        ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) *
          restrictedKernelSum ϑ Ψ φ (u.1.out * firstBlockLift ϑ.toTameChar (t * s)) u.2 := by
  obtain ⟨Ψ, hΨ, hseesaw⟩ := D.exists_lowerChain_poincare_eq ϑ.toTwist
  obtain ⟨Ψ', hΨ', hrestriction⟩ := hΨ.exists_isWeakChainDatum_compositeLift_eq
  refine ⟨Ψ', hΨ', ?_⟩
  intro s φ u
  let z := D.poincare (D.scaledInclusion φ)
  change (lowerChain ϑ.toTameChar (D.goodProjTranslate s z).val).val u.1.out u.2 = _
  rw [lowerChain_goodProjTranslate_apply, hseesaw φ, hrestriction (φ : D.SourceForm)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    restrictedChain_eq_restrictedKernelSum ϑ hΨ' (φ : D.SourceForm)]

end New.Data

end
