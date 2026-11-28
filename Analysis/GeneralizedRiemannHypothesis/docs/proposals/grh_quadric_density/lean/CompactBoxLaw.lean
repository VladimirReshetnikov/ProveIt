import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Centered-box Haar bound for a trace of a dot product, with n+1 entries in each half.
The coefficient ideal is the image of the linear map on the second half. -/

open MeasureTheory Set
open scoped ENNReal

namespace CompactBoxLaw

/-- Apply a surjective observable to a linear law supported on an open subgroup. -/
private theorem conditional_bound
    {X R B : Type*} [AddGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X]
    [AddGroup R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [MeasurableSpace R] [BorelSpace R] [LocallyCompactSpace R]
    [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    (η : Measure X) (ρ : Measure R) (ν : Measure B)
    [η.IsAddHaarMeasure] [IsProbabilityMeasure η] [ρ.IsAddHaarMeasure] [IsProbabilityMeasure ρ]
    [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (H : AddSubgroup R) [H.FiniteIndex] (ho : IsOpen (H : Set R))
    (D : X →+ H) (hD : Continuous D) (sD : Function.Surjective D)
    (T : R →+ B) (hT : Continuous T) (sT : Function.Surjective T) :
    η.map (fun y => T (D y : R)) ≤ (H.index : ℝ≥0∞) • ν := by
  let c : ℝ≥0∞ := H.index
  let ρH := ρ.comap (Subtype.val : H → R)
  let : LocallyCompactSpace H := ho.locallyCompactSpace
  let : ρH.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.comap (mH := inferInstance) (f := H.subtype) ρ ho.isOpenEmbedding_subtypeVal
  let : (c • ρH).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul ρH (by simpa [c] using H.index_ne_zero_of_finite) (by simp [c])
  have hmap : (c • ρH).map Subtype.val = c • ρ.restrict (H : Set R) := by
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable]
    exact congrArg (c • ·) (map_comap_subtype_coe ho.measurableSet ρ)
  let : IsProbabilityMeasure ((c • ρH).map Subtype.val) := by
    constructor
    simpa [hmap, Measure.smul_apply, smul_eq_mul, c] using H.index_mul_measure ho.measurableSet ρ
  let : IsProbabilityMeasure (c • ρH) :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  let : (η.map D).IsAddHaarMeasure := Measure.isAddHaarMeasure_map_of_isFiniteMeasure η D hD sD
  let : (ρ.map T).IsAddHaarMeasure := Measure.isAddHaarMeasure_map_of_isFiniteMeasure ρ T hT sT
  have hpush : η.map D = c • ρH := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  have htrace : ρ.map T = ν := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hdom : (η.map D).map Subtype.val ≤ c • ρ := by
    rw [hpush, hmap]
    intro s
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self (s := (H : Set R)) s) bot_le
  have h := Measure.map_mono hdom hT.measurable
  rwa [Measure.map_map measurable_subtype_coe hD.measurable,
    Measure.map_map hT.measurable (measurable_subtype_coe.comp hD.measurable),
    Measure.map_smul _ hT.measurable.aemeasurable, htrace] at h

/-- The mean cost of all open finite-index ideals containing every coordinate. -/
private lemma mean_incidence
    {R J : Type*} [CommRing R] [MeasurableSpace R] [MeasurableAdd R] [Countable J]
    (ρ : Measure R) [ρ.IsAddLeftInvariant] [IsProbabilityMeasure ρ]
    (H : J → AddSubgroup R) [∀ j, (H j).FiniteIndex]
    (hs : ∀ j, MeasurableSet (H j : Set R)) (n : ℕ) :
    ∫⁻ x, ∑' j, (univ.pi (fun _ : Fin (n+1) => (H j : Set R))).indicator
      (fun _ => ((H j).index : ℝ≥0∞)) x ∂Measure.pi (fun _ => ρ) =
      ∑' j, ((H j).index : ℝ≥0∞)⁻¹ ^ n := by
  rw [lintegral_tsum (fun j => (measurable_const.indicator
    (MeasurableSet.univ_pi (fun _ => hs j))).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_indicator_const (MeasurableSet.univ_pi (fun _ => hs j)), Measure.pi_pi]
  have h : ((H j).index : ℝ≥0∞) * ρ (H j : Set R) = 1 := by
    simpa using (H j).index_mul_measure (hs j) ρ
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ', ← mul_assoc, h, one_mul]
  simp [ENNReal.eq_inv_of_mul_eq_one_left h]

/-- The even-rank integral-box bound, stated on the two hyperbolic halves. -/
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
  let e : J → Spec := fun j => ⟨j.val, j.property.1⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun j : Spec => j.val) h)
  let : Countable Spec := countable_univ_iff.1
    ((Summable.countable_support_ennreal hz).mono fun I _ => by simp)
  let : Countable J := he.countable
  let H : J → AddSubgroup R := fun j => j.val.toAddSubgroup
  let : ∀ j, (H j).FiniteIndex := fun j => (H j).finiteIndex_iff.mpr j.property.1
  let box (j : J) := univ.pi (fun _ : Fin (n+1) => (H j : Set R))
  have hbox (j : J) : MeasurableSet (box j) := MeasurableSet.univ_pi fun _ => j.property.2.measurableSet
  let w (x : Fin (n+1) → R) := ∑' j, (box j).indicator (fun _ => ((H j).index : ℝ≥0∞)) x
  have hw : Measurable w := Measurable.tsum fun j => measurable_const.indicator (hbox j)
  let F (xy : (Fin (n+1) → R) × (Fin (n+1) → R)) := T (∑ i, xy.1 i * xy.2 i)
  have hF : Measurable F := (hT.comp (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd))).measurable
  have hu0 : ∀ᵐ x ∂η, IsUnit (x (0 : Fin (n+1)) : A) :=
    (measurePreserving_eval (fun _ : Fin (n+1) => ρ) 0).quasiMeasurePreserving.ae hu
  apply Measure.le_iff.mpr
  intro s hs
  change (η.prod η).map F s ≤ _
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.smul_apply, smul_eq_mul]
  calc
    _ ≤ ∫⁻ x, w x * ν s ∂η := by
      apply lintegral_mono_ae
      filter_upwards [hu0] with x hx
      let D : (Fin (n+1) → R) →ₗ[R] R :=
        { toFun y := ∑ i, x i * y i
          map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
          map_smul' r y := by simp [Finset.mul_sum, mul_left_comm] }
      let I : Ideal R := D.range
      have hmem (i : Fin (n+1)) : x i ∈ I := by
        exact ⟨Pi.single i 1, by simp [D, Pi.single_apply]⟩
      obtain ⟨u, hu⟩ := hx
      have hopen : IsOpen (I : Set R) := by
        let U := (fun b : R => (↑u⁻¹ : A) * b.val) ⁻¹' (R : Set A)
        have hU : IsOpen U := hR.preimage (continuous_const.mul continuous_subtype_val)
        apply I.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
        apply Filter.mem_of_superset (hU.mem_nhds (by simp [U]))
        intro b hb
        let v : R := ⟨(↑u⁻¹ : A) * b.val, hb⟩
        have hv : v * x 0 = b := by
          apply Subtype.ext
          change ((↑u⁻¹ : A) * b.val) * (x 0).val = b.val
          rw [← hu, mul_comm _ (u : A), ← mul_assoc, u.mul_inv, one_mul]
        exact hv ▸ I.mul_mem_left v (hmem 0)
      let : Finite (R ⧸ I.toAddSubgroup) := I.toAddSubgroup.quotient_finite_of_isOpen hopen
      let : I.toAddSubgroup.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
      let j : J := ⟨I, I.toAddSubgroup.index_ne_zero_of_finite, hopen⟩
      have hD : Continuous D := by
        change Continuous (fun y : Fin (n+1) → R => ∑ i, x i * y i)
        exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      have bound := conditional_bound η ρ ν I.toAddSubgroup hopen D.rangeRestrict.toAddMonoidHom
        (hD.subtype_mk _) D.surjective_rangeRestrict T hT hsT
      have hidx : (I.toAddSubgroup.index : ℝ≥0∞) ≤ w x := by
        have hin : x ∈ box j := mem_univ_pi.mpr hmem
        simpa only [indicator_of_mem hin] using
          (ENNReal.le_tsum (f := fun j => (box j).indicator (fun _ => ((H j).index : ℝ≥0∞)) x) j)
      have hsection : Measurable (fun y => F (x,y)) := hF.comp measurable_prodMk_left
      change η ((fun y => F (x,y)) ⁻¹' s) ≤ w x * ν s
      rw [← Measure.map_apply hsection hs]
      exact (bound s).trans (mul_le_mul_of_nonneg_right hidx bot_le)
    _ = (∫⁻ x, w x ∂η) * ν s := lintegral_mul_const _ hw
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      rw [show (∫⁻ x, w x ∂η) = ∑' j, ((H j).index : ℝ≥0∞)⁻¹ ^ n from
        mean_incidence ρ H (fun j => j.property.2.measurableSet) n]
      exact ENNReal.tsum_comp_le_tsum_of_injective he (fun j : Spec => (j.val.cardQuot : ℝ≥0∞)⁻¹ ^ n)

end CompactBoxLaw

#print axioms CompactBoxLaw.trace_dot_law_le
