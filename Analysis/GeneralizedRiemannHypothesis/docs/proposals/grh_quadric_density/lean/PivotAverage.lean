import Mathlib.MeasureTheory.Group.Prod

open MeasureTheory Set
open scoped ENNReal

namespace QuadricDensity

/-- A random translation by a(s) preserves the law of a uniform vector y.
If the output f(a(s)) has a dominated law, then f(y) has the same bound. -/
theorem map_le_of_random_pivot
    {S Y B : Type*} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace B]
    [AddCommGroup Y] [MeasurableAdd₂ Y] [AddCommGroup B] [MeasurableAdd₂ B]
    (ρ : Measure S) (η : Measure Y) (ν : Measure B)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    [η.IsAddRightInvariant] [ν.IsAddRightInvariant]
    (a : S → Y) (ha : Measurable a) (f : Y →+ B) (hf : Measurable f)
    {c : ℝ≥0∞} (hp : ρ.map (f ∘ a) ≤ c • ν) : η.map f ≤ c • ν := by
  apply Measure.le_iff.mpr
  intro t ht
  let E : Set (S × Y) := (fun p => f (p.2 + a p.1)) ⁻¹' t
  have hE : MeasurableSet E := (hf.comp (measurable_snd.add (ha.comp measurable_fst))) ht
  have hsec (s : S) : η (Prod.mk s ⁻¹' E) = η (f ⁻¹' t) :=
    measure_preimage_add_right η (a s) (f ⁻¹' t)
  have havg : (ρ.prod η) E = η.map f t := by
    simp [Measure.prod_apply hE, hsec, Measure.map_apply hf ht]
  rw [← havg, Measure.prod_apply_symm hE, Measure.smul_apply, smul_eq_mul]
  apply (lintegral_mono (g := fun _ : Y => c * ν t) _).trans_eq
  · simp
  intro y
  have h := hp ((· + f y) ⁻¹' t)
  rw [Measure.map_apply (hf.comp ha) (show MeasurableSet ((· + f y) ⁻¹' t) from (measurable_add_const (f y)) ht),
    Measure.smul_apply, smul_eq_mul, measure_preimage_add_right] at h
  simpa [E, Set.preimage, add_comm (f y)] using h


/-- Restrict a dominated ambient map to measurable subtypes. In the integral
place take both subtypes to be R and let f be multiplication by its pivot t. -/
theorem map_subtype_le_of_ambient
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (hf : Measurable f)
    {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) (h : MapsTo f s t)
    {c : ℝ≥0∞} (hdom : μ.map f ≤ c • ν) :
    (μ.comap (Subtype.val : s → X)).map (h.restrict f s t) ≤
      c • ν.comap (Subtype.val : t → Y) := by
  apply Measure.le_iff.mpr
  intro E hE
  have hres : Measurable (h.restrict f s t) := (hf.comp measurable_subtype_coe).subtype_mk
  have him := (MeasurableEmbedding.subtype_coe ht).measurableSet_image.mpr hE
  have hbound := hdom (Subtype.val '' E)
  rw [Measure.map_apply hf him] at hbound
  rw [Measure.map_apply hres hE, comap_subtype_coe_apply hs, Measure.smul_apply,
    comap_subtype_coe_apply ht]
  refine (measure_mono (t := f ⁻¹' (Subtype.val '' E)) ?_).trans hbound
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨h.restrict f s t x, hx, rfl⟩

end QuadricDensity

#print axioms QuadricDensity.map_le_of_random_pivot
#print axioms QuadricDensity.map_subtype_le_of_ambient
