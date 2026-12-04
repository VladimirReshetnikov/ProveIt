import New.UpperBound.Divisibility.MarkedSourceIntegralMap

/-!
# The marked map on the original localizations

The complex embedding of each letter or Schur input determines
which localization supplies its unit denominator.
-/

noncomputable section

namespace New.Data

open Padic NumberField Module IntermediateField

set_option autoImplicit false
set_option maxHeartbeats 470000

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Move a source coefficient from the valuation ring for its own
embedding into the common local field of the marked power basis. -/
def markedSourceValuationMap (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x))
    (f : D.E →+* ℂ) (v : FinPlace D.E) (hv : placeOfEmb (ιₚ.comp f) = v) :
    let V := v.valuationSubringAtPrime D.E
    let L := adjoin ℚ_[p] (Set.range σ)
    {lift : V →+* integralClosure ℤ_[p] L // ∀ x : V,
      padicIntegralClosureMap L (lift x) = ιₚ (f x)} := by
  let V := v.valuationSubringAtPrime D.E
  let R := D.integralSourceCoefficients (p := p)
  let L := adjoin ℚ_[p] (Set.range σ)
  have integral (x : V) : f x ∈ embValRing := by
    have hx : (x : D.E) ∈ v.valuationSubringAtPrime D.E := x.prop
    rw [v.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff, ← hv] at hx
    exact (isEquiv_placeOfEmb (ιₚ.comp f)).le_one_iff_le_one.2 hx
  let g : V →+* embValRing := (f.comp V.subtype).codRestrict embValRing integral
  let inSource : V →+* R := g.codRestrict R fun x ↦
    (RingHom.equivRatAlgHom D.E ℂ f).fieldRange_le_normalClosure ⟨x, rfl⟩
  let marked := D.markedSourceIntegralMap τ σ hσ
  refine ⟨marked.val.comp inSource, fun x ↦ ?_⟩
  exact marked.prop (inSource x)

end New.Data

end
