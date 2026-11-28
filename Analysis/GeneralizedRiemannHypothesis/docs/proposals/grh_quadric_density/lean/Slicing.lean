import Mathlib.MeasureTheory.Measure.Prod
import ConditionalHaar

/-! From bounds conditional on the first block of coordinates to a pointwise
bound for the continuous density of the whole two-block form. -/

open MeasureTheory
open scoped ENNReal

namespace QuadricDensity

/-- The conditional inequality before averaging in x. The linear half-form maps
onto an open content subgroup H of the integer ring. Compose it with a surjective
trace on the whole integer ring. -/
theorem trace_after_content_le
    {G R B : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [AddGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R]
    [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    (μ : Measure G) (ρ : Measure R) (ν : Measure B)
    [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] [ρ.IsAddHaarMeasure]
    [IsProbabilityMeasure ρ] [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (H : AddSubgroup R) [H.FiniteIndex] (hH : IsOpen (H : Set R))
    (D : G →+ H) (hD : Continuous D) (hsD : Function.Surjective D)
    (T : R →+ B) (hT : Continuous T) (hsT : Function.Surjective T) :
    μ.map (fun y ↦ T (D y : R)) ≤ (H.index : ℝ≥0∞) • ν := by
  have h := map_scaled_restrict_le ρ (H : Set R) (H.index : ℝ≥0∞) hT.measurable
  have hDval : Measurable (fun y : G ↦ (D y : R)) := (continuous_subtype_val.comp hD).measurable
  rw [← map_eq_index_smul_restrict μ ρ H hH D hD hsD,
    Measure.map_map hT.measurable hDval,
    map_addHaar_probability ρ ν T hT hsT] at h
  exact h

/-- Fubini bound for the measurable family of conditional laws. -/
theorem map_prod_le_of_conditional
    {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]
    (μ : Measure X) (η : Measure Y) [SFinite η] (ν : Measure B)
    {F : X × Y → B} (hF : Measurable F) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hSlice : ∀ᵐ x ∂μ, η.map (fun y ↦ F (x,y)) ≤ w x • ν) {c : ℝ≥0∞}
    (hc : ∫⁻ x, w x ∂μ ≤ c) :
    (μ.prod η).map F ≤ c • ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∫⁻ x, w x * ν s ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hSlice] with x hx
      have hsec : Measurable (fun y ↦ F (x,y)) := hF.comp measurable_prodMk_left
      change η ((fun y : Y ↦ F (x,y)) ⁻¹' s) ≤ w x * ν s
      simpa only [Measure.map_apply hsec hs, Measure.smul_apply, smul_eq_mul] using hx s
    _ = (∫⁻ x, w x ∂μ) * ν s := lintegral_mul_const _ hw
    _ ≤ _ := mul_le_mul_of_nonneg_right hc bot_le

/-- The tested density is continuous in the parameter. A bound outside a null
set of conditioned coordinates and an integrated cost therefore control every output. -/
theorem continuous_fiber_bound_of_conditional
    {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B]
    (μ : Measure X) (η : Measure Y) [SFinite η] (ν : Measure B)
    [SigmaFinite ν] [ν.IsOpenPosMeasure]
    {F : X × Y → B} (hF : Measurable F) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hSlice : ∀ᵐ x ∂μ, η.map (fun y ↦ F (x,y)) ≤ w x • ν) {c : ℝ≥0∞}
    (hc : ∫⁻ x, w x ∂μ ≤ c) {density : B → ℝ≥0∞} (hd : Continuous density)
    (hdis : ν.withDensity density = (μ.prod η).map F) :
    ∀ b, density b ≤ c := by
  apply continuous_density_le_of_withDensity_le ν hd c
  rw [hdis]
  exact map_prod_le_of_conditional μ η ν hF hw hSlice hc

end QuadricDensity

#print axioms QuadricDensity.trace_after_content_le
#print axioms QuadricDensity.continuous_fiber_bound_of_conditional
