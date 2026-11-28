import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Haar integration of a countable sum of subgroup-box indicators. Applied to the
open finite-index ideals that occur as contents, this yields the ideal zeta majorant. -/

open MeasureTheory Set
open scoped ENNReal

namespace QuadricDensity

variable {G J : Type*} [AddGroup G]

/-- The cost of all subgroups in the family containing every coordinate. -/
noncomputable def incidence (H : J → AddSubgroup G) (n : ℕ) (x : Fin n → G) : ℝ≥0∞ :=
  ∑' j, (Set.univ.pi (fun _ : Fin n => (H j : Set G))).indicator
    (fun _ => ((H j).index : ℝ≥0∞)) x

/-- A single subgroup containing the coordinates contributes its entire index. -/
theorem index_le_incidence (H : J → AddSubgroup G) (n : ℕ) (x : Fin n → G)
    (j : J) (hx : ∀ i, x i ∈ H j) :
    ((H j).index : ℝ≥0∞) ≤ incidence H n x := by
  unfold incidence
  have hx' : x ∈ (Set.univ.pi (fun _ : Fin n => (H j : Set G))) := Set.mem_univ_pi.mpr hx
  simpa only [Set.indicator_of_mem hx'] using
    (ENNReal.le_tsum (f := fun j => (Set.univ.pi (fun _ : Fin n => (H j : Set G))).indicator
      (fun _ => ((H j).index : ℝ≥0∞)) x) j)

variable [MeasurableSpace G] [Countable J]

theorem measurable_incidence (H : J → AddSubgroup G)
    (hH : ∀ j, MeasurableSet (H j : Set G)) (n : ℕ) :
    Measurable (incidence H n) :=
  Measurable.tsum (fun j => measurable_const.indicator (MeasurableSet.univ_pi
    (fun _ => hH j)))

/-- For n+1 independent Haar coordinates the expected incidence cost is the sum
of inverse nth powers of subgroup indices. Only the subgroups indexed by J
need to be measurable and finite-index. -/
theorem integral_incidence [MeasurableAdd G] (μ : Measure G) [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (H : J → AddSubgroup G) [∀ j, (H j).FiniteIndex]
    (hH : ∀ j, MeasurableSet (H j : Set G)) (n : ℕ) :
    ∫⁻ x, incidence H (n+1) x ∂Measure.pi (fun _ : Fin (n+1) => μ) =
      ∑' j, ((H j).index : ℝ≥0∞)⁻¹ ^ n := by
  unfold incidence
  rw [lintegral_tsum (fun j => (measurable_const.indicator (MeasurableSet.univ_pi
    (fun _ => hH j))).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_indicator_const (MeasurableSet.univ_pi (fun _ => hH j)), Measure.pi_pi]
  have hmass : ((H j).index : ℝ≥0∞) * μ (H j : Set G) = 1 := by
    simpa using (H j).index_mul_measure (hH j) μ
  have hinv : μ (H j : Set G) = ((H j).index : ℝ≥0∞)⁻¹ := by
    have hzero : ((H j).index : ℝ≥0∞) ≠ 0 := by simpa using (H j).index_ne_zero_of_finite
    calc
      _ = (((H j).index : ℝ≥0∞)⁻¹ * (H j).index) * μ (H j : Set G) := by
        rw [ENNReal.inv_mul_cancel hzero (by simp), one_mul]
      _ = _ := by rw [mul_assoc, hmass, mul_one]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ', ← mul_assoc, hmass, one_mul, hinv]


/-- Among all finite-index ideals, use only those satisfying P. The zeta series is
written out so the lemma can be checked without importing the GRH development.
Finite zeta gives countability; measurability is required only on the selected family. -/
theorem integral_admissible_ideal_incidence_le
    {R : Type*} [CommRing R] [MeasurableSpace R] [MeasurableAdd R]
    (μ : Measure R) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (P : Ideal R → Prop) (hP : ∀ I, P I → MeasurableSet (I : Set R)) (n : ℕ)
    (hf : (∑' I : {I : Ideal R // I.cardQuot ≠ 0}, (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ n) ≠ ⊤) :
    (∫⁻ x, incidence
      (fun I : {I : Ideal R // I.cardQuot ≠ 0 ∧ P I} => I.val.toAddSubgroup) (n+1) x
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) ≤
      ∑' I : {I : Ideal R // I.cardQuot ≠ 0}, (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ n := by
  let J := {I : Ideal R // I.cardQuot ≠ 0 ∧ P I}
  let K := {I : Ideal R // I.cardQuot ≠ 0}
  let e : J → K := fun j => ⟨j.val, j.property.1⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun k : K => k.val) h)
  have : Countable K := countable_univ_iff.1
    ((Summable.countable_support_ennreal hf).mono fun I _ => by simp)
  have : Countable J := he.countable
  let H : J → AddSubgroup R := fun I => I.val.toAddSubgroup
  have : ∀ j, (H j).FiniteIndex := fun j =>
    (H j).finiteIndex_iff.mpr j.property.1
  rw [integral_incidence μ H (fun j => hP j.val j.property.2)]
  exact ENNReal.tsum_comp_le_tsum_of_injective he (fun I : K => (I.val.cardQuot : ℝ≥0∞)⁻¹ ^ n)

end QuadricDensity

#print axioms QuadricDensity.integral_incidence

#print axioms QuadricDensity.integral_admissible_ideal_incidence_le
