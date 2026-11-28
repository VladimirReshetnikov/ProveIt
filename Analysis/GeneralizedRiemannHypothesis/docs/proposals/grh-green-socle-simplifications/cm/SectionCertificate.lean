import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Ring


/-! Finite one-sided evaluation on the cubic Y² + c X Y = X³ + X. -/

namespace CMSectionCertificate

open Polynomial

variable {k : Type*} [Field k]

noncomputable def cubicNorm (c : k) (A B : k[X]) : k[X] :=
  A ^ 2 - A * B * (C c * X) - B ^ 2 * (X ^ 3 + X)

theorem cubicNorm_degree (c : k) (A B : k[X]) :
    (cubicNorm c A B).degree = max (2 • A.degree) (2 • B.degree + 3) := by
  let W : WeierstrassCurve.Affine k := ⟨c, 0, 0, 1, 0⟩
  have h := WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis (W' := W) A B
  rw [WeierstrassCurve.Affine.CoordinateRing.norm_smul_basis] at h
  simpa [cubicNorm, W] using h

/-- One point per abscissa suffices, even in characteristic two.
The weighted degree conditions are required only for nonzero summands. -/
theorem finite_one_sided_test {m : ℕ} (c : k) (A B : k[X])
    (ha : 2 * A.natDegree ≤ m) (hb : B ≠ 0 → 3 + 2 * B.natDegree ≤ m)
    (x y : Fin (m + 1) → k) (hx : Function.Injective x)
    (hcubic : ∀ i, y i ^ 2 + c * x i * y i = x i ^ 3 + x i)
    (hvan : ∀ i, A.eval (x i) + y i * B.eval (x i) = 0) :
    A = 0 ∧ B = 0 := by
  have hd := cubicNorm_degree c A B
  have hmax : max (2 • A.degree) (2 • B.degree + 3) ≤ (m : WithBot ℕ) := by
    refine max_le ?_ ?_
    · apply (nsmul_le_nsmul_right degree_le_natDegree 2).trans
      rw [two_nsmul]
      exact WithBot.coe_le_coe.mpr (show A.natDegree + A.natDegree ≤ m by omega)
    · by_cases hz : B = 0
      · simp [hz]
      · rw [degree_eq_natDegree hz]
        rw [two_nsmul]
        exact WithBot.coe_le_coe.mpr (show B.natDegree + B.natDegree + 3 ≤ m by
          have := hb hz
          omega)
  have hn : cubicNorm c A B = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro i
      simp only [cubicNorm, eval_sub, eval_pow, eval_C, eval_mul, eval_X, eval_add]
      rw [eq_neg_of_add_eq_zero_left (hvan i), ← hcubic i]
      ring
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (natDegree_le_iff_degree_le.mpr (hd.trans_le hmax))
  rw [hn, degree_zero, eq_comm, max_eq_bot] at hd
  constructor
  · by_contra h
    simp only [degree_eq_natDegree h, two_nsmul] at hd
    exact (WithBot.coe_ne_bot (α := ℕ) (a := A.natDegree + A.natDegree)) hd.1
  · by_contra h
    simp only [degree_eq_natDegree h, two_nsmul] at hd
    exact (WithBot.coe_ne_bot (α := ℕ) (a := B.natDegree + B.natDegree + 3)) hd.2

/-- Primitive coefficients cannot all disappear at the sample points under a ring
map into a residue field. The ring map and the integral lifts are explicit. -/
theorem all_coefficients_reduce_to_zero {R : Type*} [CommRing R] (red : R →+* k)
    {m : ℕ} (c : R) (A B : R[X])
    (ha : 2 * A.natDegree ≤ m) (hb : B ≠ 0 → 3 + 2 * B.natDegree ≤ m)
    (x y : Fin (m + 1) → R) (hx : Function.Injective (red ∘ x))
    (hcubic : ∀ i, y i ^ 2 + c * x i * y i = x i ^ 3 + x i)
    (hvan : ∀ i, red (A.eval (x i) + y i * B.eval (x i)) = 0) :
    (∀ n, red (A.coeff n) = 0) ∧ (∀ n, red (B.coeff n) = 0) := by
  have hA : (A.map red).natDegree ≤ A.natDegree := natDegree_map_le
  have hB : (B.map red).natDegree ≤ B.natDegree := natDegree_map_le
  obtain ⟨h₁, h₂⟩ := finite_one_sided_test (red c) (A.map red) (B.map red)
    (by omega) (fun h ↦ by
      have hz : B ≠ 0 := fun hzero ↦ h (by simp [hzero])
      have hbound := hb hz
      omega) (red ∘ x) (red ∘ y) hx
    (fun i ↦ by simpa using congrArg red (hcubic i))
    (fun i ↦ by simpa using hvan i)
  exact ⟨fun n ↦ by simpa using congrArg (fun P : k[X] ↦ P.coeff n) h₁,
    fun n ↦ by simpa using congrArg (fun P : k[X] ↦ P.coeff n) h₂⟩

/-- Quantitative finite sampling over a nonarchimedean field. The ring of
integers and its residue map are specified by their usual norm descriptions. -/
theorem coefficients_bounded_by_samples {K : Type*} [NormedField K]
    (O : Subring K) (hO : ∀ a : K, a ∈ O ↔ ‖a‖ ≤ 1)
    (red : O →+* k) (hred : ∀ a : O, red a = 0 ↔ ‖(a : K)‖ < 1)
    {m : ℕ} (c : O) (A B : K[X]) (ha : 2 * A.natDegree ≤ m)
    (hb : B ≠ 0 → 3 + 2 * B.natDegree ≤ m)
    (x y : Fin (m + 1) → O) (hx : Function.Injective (red ∘ x))
    (hcubic : ∀ i, y i ^ 2 + c * x i * y i = x i ^ 3 + x i)
    {s : ℝ} (hs : 0 ≤ s)
    (hsample : ∀ i, ‖A.eval (x i : K) + (y i : K) * B.eval (x i : K)‖ ≤ s) :
    (∀ n, ‖A.coeff n‖ ≤ s) ∧ (∀ n, ‖B.coeff n‖ ≤ s) := by
  classical
  let U := insert 0 (A.coeffs ∪ B.coeffs)
  obtain ⟨w, hw, hmax⟩ := U.exists_max_image (fun z : K ↦ ‖z‖) ⟨0, Finset.mem_insert_self ..⟩
  have le_w (P : K[X]) (hP : P = A ∨ P = B) (n : ℕ) : ‖P.coeff n‖ ≤ ‖w‖ := by
    by_cases h : P.coeff n = 0
    · simp [h]
    · apply hmax
      exact Finset.mem_insert_of_mem <| Finset.mem_union.mpr <|
        hP.elim (fun ha ↦ Or.inl (ha ▸ coeff_mem_coeffs h)) (fun hb ↦ Or.inr (hb ▸ coeff_mem_coeffs h))
  suffices hw_s : ‖w‖ ≤ s from ⟨fun n ↦ (le_w A (.inl rfl) n).trans hw_s,
    fun n ↦ (le_w B (.inr rfl) n).trans hw_s⟩
  by_contra! hsmall
  have hwpos : 0 < ‖w‖ := hs.trans_lt hsmall
  have hwne : w ≠ 0 := norm_pos_iff.mp hwpos
  have liftPoly (P : K[X]) (hP : P = A ∨ P = B) :
      ∃ Q : O[X], Q.map O.subtype = C w⁻¹ * P := by
    apply (mem_lifts _).mp <| (lifts_iff_coeff_lifts _).mpr ?_
    intro n
    rw [coeff_C_mul]
    refine ⟨⟨_, (hO _).mpr ?_⟩, rfl⟩
    change ‖w⁻¹ * P.coeff n‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_eq_div, div_le_one hwpos]
    exact le_w P hP n
  obtain ⟨a, ha'⟩ := liftPoly A (.inl rfl)
  obtain ⟨b, hb'⟩ := liftPoly B (.inr rfl)
  have degree_a : a.natDegree = A.natDegree := by
    rw [← natDegree_map_eq_of_injective O.subtype_injective, ha', natDegree_C_mul (inv_ne_zero hwne)]
  have degree_b : b.natDegree = B.natDegree := by
    rw [← natDegree_map_eq_of_injective O.subtype_injective, hb', natDegree_C_mul (inv_ne_zero hwne)]
  have hvan (i : Fin (m+1)) : red (a.eval (x i) + y i * b.eval (x i)) = 0 := by
    apply (hred _).mpr
    change ‖O.subtype (a.eval (x i) + y i * b.eval (x i))‖ < 1
    have he : O.subtype (a.eval (x i) + y i * b.eval (x i)) =
        w⁻¹ * (A.eval (x i : K) + (y i : K) * B.eval (x i : K)) := by
      rw [map_add, map_mul, ← eval_map_apply, ← eval_map_apply, ha', hb']
      simp only [eval_mul, eval_C, Subring.subtype_apply]
      ring
    rw [he, norm_mul, norm_inv, inv_mul_eq_div, div_lt_one hwpos]
    exact (hsample i).trans_lt hsmall
  have hb_nonzero : b ≠ 0 → B ≠ 0 := by
    rintro h rfl
    simp at hb'
    exact h ((map_injective O.subtype O.subtype_injective) (by simpa using hb'))
  obtain ⟨hra, hrb⟩ := all_coefficients_reduce_to_zero red c a b
    (by simpa [degree_a] using ha) (fun h ↦ by simpa [degree_b] using hb (hb_nonzero h))
    x y hx hcubic hvan
  have coeff_ne (Q : O[X]) (P : K[X]) (hl : Q.map O.subtype = C w⁻¹ * P)
      (hr : ∀ n, red (Q.coeff n) = 0) : w ∉ P.coeffs := by
    intro hwc
    obtain ⟨n, -, hn⟩ := mem_coeffs_iff.mp hwc
    have he : (Q.coeff n : K) = 1 := by
      simpa [← hn, hwne] using congrArg (fun f : K[X] ↦ f.coeff n) hl
    have hlt := (hred (Q.coeff n)).mp (hr n)
    simp [he] at hlt
  exact ((Finset.mem_union.mp <| Finset.mem_of_mem_insert_of_ne hw hwne).elim
    (coeff_ne a A ha' hra) (coeff_ne b B hb' hrb))

/-- Equality of the coefficient and sample norms, expressed by equality of
their closed balls at every nonnegative radius s. -/
theorem sample_bound_iff_coefficient_bound {K : Type*} [NormedField K]
    (O : Subring K) (hO : ∀ a : K, a ∈ O ↔ ‖a‖ ≤ 1)
    (hadd : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (red : O →+* k) (hred : ∀ a : O, red a = 0 ↔ ‖(a : K)‖ < 1)
    {m : ℕ} (c : O) (A B : K[X]) (ha : 2 * A.natDegree ≤ m)
    (hb : B ≠ 0 → 3 + 2 * B.natDegree ≤ m)
    (x y : Fin (m + 1) → O) (hx : Function.Injective (red ∘ x))
    (hcubic : ∀ i, y i ^ 2 + c * x i * y i = x i ^ 3 + x i)
    {s : ℝ} (hs : 0 ≤ s) :
    (∀ i, ‖A.eval (x i : K) + (y i : K) * B.eval (x i : K)‖ ≤ s) ↔
      (∀ n, ‖A.coeff n‖ ≤ s) ∧ ∀ n, ‖B.coeff n‖ ≤ s := by
  refine ⟨coefficients_bounded_by_samples O hO red hred c A B ha hb x y hx hcubic hs, ?_⟩
  rintro ⟨hA, hB⟩ i
  have polyBound (P : K[X]) (hc : ∀ n, ‖P.coeff n‖ ≤ s) : ‖P.eval (x i : K)‖ ≤ s := by
    rw [eval_eq_sum_range]
    generalize Finset.range (P.natDegree + 1) = S
    induction S using Finset.induction_on with
    | empty => simpa using hs
    | @insert n S hn ih =>
      rw [Finset.sum_insert hn]
      apply (hadd _ _).trans (max_le _ ih)
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        ((hO _).mp (x i).property))).trans (hc n)
  apply (hadd _ _).trans (max_le (polyBound A hA) _)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((hO _).mp (y i).property)).trans (polyBound B hB)

#print axioms sample_bound_iff_coefficient_bound
end CMSectionCertificate
