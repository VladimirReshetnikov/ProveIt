import Incidence
import OpenContent
import Slicing

/-! The Haar law of the bilinear map on two independent vectors over a compact
open subring. The only almost-everywhere hypothesis concerns one coefficient in
the ambient ring. The content ideal, continuous epimorphisms and their indices
are all derived here. -/

open MeasureTheory Set
open scoped ENNReal

namespace QuadricDensity

/-- Pushing forward two independent Haar vectors by T applied to their dot
product gives a measure dominated by the ideal zeta sum times target Haar
probability. The exponent n corresponds to n+1 coefficients. -/
theorem trace_dot_law_le
    {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    (R : Subring A) (hR : IsOpen (R : Set A)) (hc : IsCompact (R : Set A))
    (ρ : Measure R) [ρ.IsAddHaarMeasure] [IsProbabilityMeasure ρ]
    (ν : Measure B) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (T : R →+ B) (hT : Continuous T) (hsT : Function.Surjective T)
    (hu : ∀ᵐ (a : R) ∂ρ, IsUnit (a : A)) (n : ℕ)
    (hz : (∑' I : {I : Ideal R // I.cardQuot ≠ 0}, (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ n) ≠ ⊤) :
    let η := Measure.pi (fun _ : Fin (n+1) => ρ)
    (η.prod η).map (fun xy => T (∑ i, xy.1 i * xy.2 i)) ≤
      (∑' I : {I : Ideal R // I.cardQuot ≠ 0}, (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ n) • ν := by
  classical
  let : SecondCountableTopology R := TopologicalSpace.Subtype.secondCountableTopology (R : Set A)
  let : CompactSpace R := isCompact_iff_compactSpace.mp hc
  let η := Measure.pi (fun _ : Fin (n+1) => ρ)
  let Spec := {I : Ideal R // I.cardQuot ≠ 0}
  let J := {I : Ideal R // I.cardQuot ≠ 0 ∧ IsOpen (I : Set R)}
  let H : J → AddSubgroup R := fun I => I.val.toAddSubgroup
  let e : J → Spec := fun I => ⟨I.val, I.property.1⟩
  have hInject : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun j : Spec => j.val) h)
  let : Countable Spec := countable_univ_iff.1
    ((Summable.countable_support_ennreal hz).mono fun I _ => by simp)
  let : Countable J := hInject.countable
  have hF : Continuous (fun xy : (Fin (n+1) → R) × (Fin (n+1) → R) =>
      T (∑ i, xy.1 i * xy.2 i)) :=
    hT.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))
  apply map_prod_le_of_conditional η η ν hF.measurable
    (measurable_incidence H (fun I => I.property.2.measurableSet) (n+1))
  · have hu0 : ∀ᵐ x ∂η, IsUnit (x (0 : Fin (n+1)) : A) :=
      (measurePreserving_eval (fun _ : Fin (n+1) => ρ) 0).quasiMeasurePreserving.ae hu
    filter_upwards [hu0] with x hx
    let I := LinearMap.range (halfForm x)
    obtain ⟨hop, hfin, hmem, hcont, hsurj⟩ :=
      halfForm_open_content R hR hc x (0 : Fin (n+1)) hx
    let j : J := ⟨I, hfin, hop⟩
    let : I.toAddSubgroup.FiniteIndex := I.toAddSubgroup.finiteIndex_iff.mpr hfin
    have hbound := trace_after_content_le η ρ ν I.toAddSubgroup hop
      (halfForm x).rangeRestrict.toAddMonoidHom hcont hsurj T hT hsT
    apply hbound.trans
    have hj := index_le_incidence H (n+1) x j hmem
    intro S
    exact mul_le_mul_of_nonneg_right hj bot_le
  · exact integral_admissible_ideal_incidence_le ρ (fun I => IsOpen (I : Set R))
      (fun _ h => h.measurableSet) n hz

/-- Adding any independent random shift preserves domination by a fixed
multiple of invariant measure. This absorbs the unpaired square in odd rank. -/
theorem map_add_independent_le
    {X Z B : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace B] [AddGroup B] [MeasurableAdd₂ B]
    (μ : Measure X) [SFinite μ] (η : Measure Z) [IsProbabilityMeasure η]
    (ν : Measure B) [ν.IsAddLeftInvariant] {f : X → B} (hf : Measurable f)
    {v : Z → B} (hv : Measurable v) {c : ℝ≥0∞} (h : μ.map f ≤ c • ν) :
    (η.prod μ).map (fun zx => v zx.1 + f zx.2) ≤ c • ν := by
  apply map_prod_le_of_conditional η μ ν ((hv.comp measurable_fst).add (hf.comp measurable_snd))
    (w := fun _ => c) measurable_const
  · filter_upwards with z
    have hshift : Measurable (fun b : B => v z + b) := measurable_const_add _
    have hm := Measure.map_mono h hshift
    rw [Measure.map_map hshift hf, Measure.map_smul _ hshift.aemeasurable,
      map_add_left_eq_self] at hm
    exact hm
  · simp

end QuadricDensity

#print axioms QuadricDensity.trace_dot_law_le
#print axioms QuadricDensity.map_add_independent_le
