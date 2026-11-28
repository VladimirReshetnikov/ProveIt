import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra behind conditioning a standard Hermitian form on half its variables.
The finite counting theorem uses normalized counting measure with its denominators cleared. -/

namespace ConditionalContent

open scoped BigOperators

section Traces
variable {R : Type*} [CommRing R] [StarRing R]

/-- The additive trace to the self-adjoint subgroup. -/
def traceHom : R →+ selfAdjoint R where
  toFun w := ⟨w + star w, by change star (w + star w) = _; simp [add_comm]⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_assoc, add_left_comm]

/-- An integral element of trace one gives a section, including in residue characteristic two. -/
theorem traceHom_surjective (τ : R) (hτ : τ + star τ = 1) :
    Function.Surjective (traceHom (R := R)) := by
  intro b
  refine ⟨τ * b.val, Subtype.ext ?_⟩
  change τ * b.val + star (τ * b.val) = b.val
  have hb : star b.val = b.val := b.property
  rw [star_mul, hb, mul_comm b.val (star τ), ← add_mul, hτ, one_mul]

/-- The linear half of the split form, for fixed hyperbolic coordinates x. -/
def contentHom {ι : Type*} [Fintype ι] (x : ι → R) : (ι → R) →+ R where
  toFun y := ∑ i, star (x i) * y i
  map_zero' := by simp
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]

/-- If t is a common divisor of the coefficients and an integral linear
combination of them, the image of the linear half-form is precisely tR. -/
theorem content_image {ι : Type*} [Fintype ι] (x a r : ι → R) (t : R)
    (ha : ∀ i, star (x i) = t * a i) (hr : contentHom x r = t) :
    Set.range (contentHom x) = Set.range (t * ·) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨∑ i, a i * y i, ?_⟩
    simp [contentHom, ha, Finset.mul_sum, mul_assoc]
  · rintro ⟨u, rfl⟩
    refine ⟨fun i ↦ r i * u, ?_⟩
    change ∑ i, star (x i) * (r i * u) = t * u
    rw [← hr]
    simp [contentHom, Finset.sum_mul, mul_assoc]

/-- Converting a self-adjoint coordinate to a skew coordinate by an integral skew unit. -/
theorem skew_trace_surjective (δ : Rˣ) (hδ : star (δ : R) = -(δ : R))
    (τ : R) (hτ : τ + star τ = 1) (b : skewAdjoint R) :
    ∃ w : R, (δ : R) * (w + star w) = b.val := by
  have hInv : star (↑δ⁻¹ : R) = -(↑δ⁻¹ : R) := by
    apply (Units.mul_right_inj δ).mp
    have h := congrArg star (δ.mul_inv : (δ : R) * ↑δ⁻¹ = 1)
    simp only [star_mul, star_one, hδ, mul_neg] at h
    rw [mul_neg, δ.mul_inv, mul_comm]
    exact neg_eq_iff_eq_neg.mp h
  have hb : star b.val = -b.val := b.property
  let a : selfAdjoint R := ⟨(↑δ⁻¹ : R) * b.val, by
    change star ((↑δ⁻¹ : R) * b.val) = (↑δ⁻¹ : R) * b.val
    rw [star_mul, hb, hInv, neg_mul_neg, mul_comm]⟩
  obtain ⟨w, hw⟩ := traceHom_surjective τ hτ a
  refine ⟨w, ?_⟩
  have hw' : w + star w = (↑δ⁻¹ : R) * b.val := congrArg Subtype.val hw
  rw [hw', ← mul_assoc, δ.mul_inv, one_mul]

/-- One integral hyperbolic block. The linear coordinate change sends the standard norm
to the polar pairing. -/
theorem hyperbolic_block (c τ x y : R) (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    star (x + star τ * y) * (x + star τ * y) +
      star (c * (x - τ * y)) * (c * (x - τ * y)) = star x * y + star y * x := by
  rw [star_mul]
  have h : star (x - τ * y) * star c * (c * (x - τ * y)) =
      -(star (x - τ * y) * (x - τ * y)) := by
    rw [mul_assoc, ← mul_assoc (star c), hc]
    ring
  rw [h]
  simp only [star_add, star_sub, star_mul, star_star]
  linear_combination (star x * y + star y * x) * hτ

/-- The same two-column change has determinant a unit in the integer ring. -/
theorem hyperbolic_block_det_unit (c τ : R) (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    IsUnit (1 * (-(τ * c)) - star τ * c) := by
  have hdet : 1 * (-(τ * c)) - star τ * c = -c := by
    linear_combination -c * hτ
  rw [hdet]
  have hh : IsUnit (star c * c) := hc ▸ (isUnit_one : IsUnit (1 : R)).neg
  exact (isUnit_of_mul_isUnit_right hh).neg

end Traces

section Counting
variable {V R S : Type*} [AddCommGroup V] [AddCommGroup R] [AddCommGroup S]

/-- A fiber in the image has size equal to the kernel. Multiplying by the target size
expresses the result using the index of the image. -/
theorem fiber_count (L : V →+ S) (y : V) :
    Nat.card (L ⁻¹' {L y}) * Nat.card S = Nat.card V * L.range.index := by
  rw [Nat.card_congr (L.fiberEquivKer y), ← L.range.card_mul_index,
    ← Nat.mul_assoc, AddSubgroup.card_ker_mul_card_range]

/-- A bound for every target, including those outside the image. -/
theorem fiber_bound [Finite R] (D : V →+ R) (T : R →+ S)
    (hT : Function.Surjective T) (b : S) :
    Nat.card ((T.comp D) ⁻¹' {b}) * Nat.card S ≤ Nat.card V * D.range.index := by
  by_cases hb : ∃ y, (T.comp D) y = b
  · obtain ⟨y, rfl⟩ := hb
    rw [fiber_count, AddMonoidHom.range_comp]
    have hIndex : 0 < D.range.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd hIndex (D.range.index_map_dvd hT))
  · have : IsEmpty ((T.comp D) ⁻¹' {b}) :=
      ⟨fun y ↦ hb ⟨y.val, y.property⟩⟩
    rw [Nat.card_of_isEmpty, Nat.zero_mul]
    exact Nat.zero_le _

/-- The bound for the conditional Hermitian pairing at a fixed x.
The b argument can absorb any constant from an odd leftover coordinate. -/
theorem hermitian_fiber_bound {A ι : Type*} [CommRing A] [StarRing A] [Finite A]
    [Fintype ι] (τ : A) (hτ : τ + star τ = 1) (x : ι → A) (b : selfAdjoint A) :
    Nat.card ((traceHom.comp (contentHom x)) ⁻¹' {b}) * Nat.card (selfAdjoint A) ≤
      Nat.card (ι → A) * (contentHom x).range.index :=
  fiber_bound (contentHom x) traceHom (traceHom_surjective τ hτ) b

end Counting

end ConditionalContent

#print axioms ConditionalContent.content_image
#print axioms ConditionalContent.skew_trace_surjective
#print axioms ConditionalContent.hyperbolic_block
#print axioms ConditionalContent.hyperbolic_block_det_unit
#print axioms ConditionalContent.hermitian_fiber_bound
