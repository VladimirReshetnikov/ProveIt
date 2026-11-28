import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
Measure-theoretic lemmas for the hyperbolic-coordinate local density calculation.
They use Mathlib only. The local hermitian algebra is a separate application.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QuadricDensity

/-- A continuous surjective additive homomorphism carries Haar probability to Haar probability. -/
theorem map_addHaar_probability
    {G H : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]
    (μ : Measure G) (ν : Measure H) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (f : G →+ H) (hf : Continuous f) (hs : Function.Surjective f) :
    μ.map f = ν := by
  let _ : (μ.map f).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ f hf hs
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Restricting a source probability and multiplying it by the reciprocal mass gives a
dominated pushforward. This works for every measurable observable, including trace. -/
theorem map_scaled_restrict_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (s : Set X) (c : ℝ≥0∞) {f : X → Y} (hf : Measurable f) :
    (c • μ.restrict s).map f ≤ c • μ.map f := by
  rw [Measure.map_smul _ hf.aemeasurable]
  intro t
  exact mul_le_mul_of_nonneg_left (Measure.map_mono Measure.restrict_le_self hf t) bot_le

/-- Index times the restricted ambient Haar probability is itself a probability. -/
theorem index_smul_restrict_isProbability
    {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (H : AddSubgroup G) [H.FiniteIndex] (hH : MeasurableSet (H : Set G)) :
    IsProbabilityMeasure ((H.index : ℝ≥0∞) • μ.restrict (H : Set G)) := by
  constructor
  simpa [Measure.smul_apply, smul_eq_mul] using H.index_mul_measure hH μ

/-- If the image of a homomorphism is an open finite-index subgroup, its ambient
pushforward is exactly the subgroup index times the restricted ambient Haar law. -/
theorem map_eq_index_smul_restrict
    {G A : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A]
    (μ : Measure G) (ν : Measure A) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (H : AddSubgroup A) [H.FiniteIndex] (hH : IsOpen (H : Set A))
    (f : G →+ H) (hf : Continuous f) (hs : Function.Surjective f) :
    μ.map (fun x => (f x : A)) = (H.index : ℝ≥0∞) • ν.restrict (H : Set A) := by
  let νH := ν.comap (Subtype.val : H → A)
  let c : ℝ≥0∞ := H.index
  let _ : LocallyCompactSpace H := hH.locallyCompactSpace
  let _ : νH.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.comap (mH := inferInstance) (f := H.subtype) ν hH.isOpenEmbedding_subtypeVal
  let _ : (c • νH).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul νH (by simpa [c] using H.index_ne_zero_of_finite)
      (by simp [c])
  have hmap : (c • νH).map Subtype.val = c • ν.restrict (H : Set A) := by
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable]
    exact congrArg (c • ·) (map_comap_subtype_coe hH.measurableSet ν)
  let _ : IsProbabilityMeasure ((c • νH).map Subtype.val) :=
    hmap.symm ▸ index_smul_restrict_isProbability ν H hH.measurableSet
  let _ : IsProbabilityMeasure (c • νH) :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  have hpush := map_addHaar_probability μ (c • νH) f hf hs
  rw [← hmap, ← hpush, Measure.map_map measurable_subtype_coe hf.measurable]
  rfl

/-- For a continuous fibre mass, domination of its density measure gives a bound at
every parameter, including exceptional or singular fibres. -/
theorem continuous_density_le_of_withDensity_le
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [SigmaFinite ν] [ν.IsOpenPosMeasure] {f : X → ℝ≥0∞}
    (hf : Continuous f) (c : ℝ≥0∞) (h : ν.withDensity f ≤ c • ν) :
    ∀ x, f x ≤ c := by
  have h_ae : ∀ᵐ x ∂ν, f x ≤ c := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf.measurable
    intro s hs _
    simpa [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul, hs] using h s
  intro x
  have hx := (ν.dense_of_ae h_ae) x
  rwa [closure_le_eq hf continuous_const] at hx

end QuadricDensity
