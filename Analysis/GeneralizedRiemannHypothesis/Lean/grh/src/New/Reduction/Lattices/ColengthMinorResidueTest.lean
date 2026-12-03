import New.Reduction.Lattices.ColengthSelectedMinor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The precision needed to test a colength certificate

The determinant criterion with cost `e` is determined by the entries
modulo `p^(e+1)`, including at the equality case of the cost bound.
-/

namespace New

open Matrix Submodule
open scoped Pointwise

variable {O : Type*} [CommRing O] [IsLocalRing O]

private theorem dvd_of_sub_dvd_mul_nonunit {p a x y : O} (hp : ¬IsUnit p)
    (hxy : a * p ∣ x - y) (hx : x ∣ a) : y ∣ a := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨c, hc⟩ := hxy
  have hP : p ∈ IsLocalRing.maximalIdeal O := hp
  have hNonunit : b * p * c ∈ nonunits O :=
    (IsLocalRing.maximalIdeal O).mul_mem_right c
      ((IsLocalRing.maximalIdeal O).mul_mem_left b hP)
  obtain ⟨u, hu⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hNonunit
  have hy : y = x * (1 - b * p * c) := by
    calc
      _ = x - (x - y) := by rw [sub_sub_cancel]
      _ = x - (x * b * p * c) := by rw [hc]
      _ = _ := by ring
  refine ⟨(↑u⁻¹ : O) * b, ?_⟩
  rw [hy, ← hu]
  simp [mul_assoc]

/-- One extra prime digit makes divisibility of the fixed cost
invariant under a change of representative. -/
theorem dvd_primePow_iff_of_sub_dvd_succ {p x y : O} (hp : ¬IsUnit p) (e : ℕ)
    (hxy : p^(e+1) ∣ x-y) : x ∣ p^e ↔ y ∣ p^e := by
  rw [pow_succ] at hxy
  refine ⟨dvd_of_sub_dvd_mul_nonunit hp hxy, dvd_of_sub_dvd_mul_nonunit hp ?_⟩
  rw [← neg_sub, dvd_neg]
  exact hxy

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The determinant divisibility test can read the selected matrix
entries modulo one prime power beyond the tested cost. -/
theorem det_dvd_primePow_iff_of_entries_congr {p : O} (hp : ¬IsUnit p) (e : ℕ)
    (A B : Matrix I I O) (hAB : ∀ i j, p^(e+1) ∣ A i j - B i j) :
    A.det ∣ p^e ↔ B.det ∣ p^e := by
  let K := Ideal.span ({p^(e+1)} : Set O)
  let q := Ideal.Quotient.mk K
  have hMap : A.map q = B.map q := by
    ext i j
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hAB i j))
  have hDet : q A.det = q B.det := by
    rw [RingHom.map_det, RingHom.map_det]
    change (A.map q).det = (B.map q).det
    rw [hMap]
  exact dvd_primePow_iff_of_sub_dvd_succ hp e (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq.1 hDet))

variable [IsDomain O] [ValuationRing O]

omit [IsLocalRing O] in
/-- The colength bound at cost `e` for the augmented matrix is a finite
residue test, with the same cost and the same source modulus. -/
theorem colengthDvd_modulo_primePow_iff_of_entries_congr {p : O} (hp : ¬IsUnit p)
    (j e : ℕ) (A B : Matrix I I O) (hAB : ∀ i j, p^(e+1) ∣ A i j - B i j) :
    ColengthDvd (⊤ : Submodule O (I → O)) (A.mulVecLin.range ⊔ p^j • ⊤) (p^e) ↔
      ColengthDvd (⊤ : Submodule O (I → O)) (B.mulVecLin.range ⊔ p^j • ⊤) (p^e) := by
  rw [colengthDvd_modulo_iff_exists_selected_minor, colengthDvd_modulo_iff_exists_selected_minor]
  refine exists_congr fun s ↦ det_dvd_primePow_iff_of_entries_congr hp e _ _ fun i b ↦ ?_
  rcases h : s b with a | a
  · simpa [colengthAugmentedMatrix, h] using hAB i a
  · simp [colengthAugmentedMatrix, h]

end New
