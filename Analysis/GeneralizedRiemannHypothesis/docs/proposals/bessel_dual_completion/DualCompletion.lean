import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Dual vectors for a finite sequence of moments

The scalar lemma computes the pairings with a candidate dual by finite
convolution. The second section completes dual frames for a symmetric
bilinear form over a field of characteristic zero.
-/

namespace DualCompletion
open Finset


section Coefficients
open Polynomial Lagrange
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

/-- Every coefficient of a polynomial of degree below the grid size, expressed
on the left grid by interpolation. -/
theorem coefficient_pairing (a : J → K) (ha : Function.Injective a)
    (f : K[X]) (hf : f.degree < Fintype.card J) (j : ℕ) :
    ∑ i, f.eval (a i) * (nodal (univ.erase i) a).coeff j /
      (nodal univ a).derivative.eval (a i) = f.coeff j := by
  have hid := Lagrange.eq_interpolate (s := univ) ha.injOn (by simpa using hf)
  rw [Lagrange.interpolate_eq_sum] at hid
  have hc := congrArg (fun p : K[X] => p.coeff j) hid
  rw [finsetSum_coeff] at hc
  refine (sum_congr rfl fun i _ => ?_).trans hc.symm
  rw [coeff_C_mul, eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal]
  change _ = _ * (nodal (univ.erase i) a).coeff j
  ring

theorem monomial_coefficient_pairing (a : J → K) (ha : Function.Injective a)
    {h : ℕ} (hh : h < Fintype.card J) (j : ℕ) :
    ∑ i, a i ^ h * (nodal (univ.erase i) a).coeff j /
      (nodal univ a).derivative.eval (a i) = if h = j then 1 else 0 := by
  have hdeg : (X^h : K[X]).degree < Fintype.card J := by simpa using hh
  simpa [coeff_X_pow, eq_comm] using coefficient_pairing a ha (X^h) hdeg j

/-- Subtracting any common scalar from the erased-node coefficients leaves
the pairing unchanged below top degree. -/
theorem shifted_coefficient_pairing (a : J → K) (ha : Function.Injective a)
    {h : ℕ} (hh : h+1 < Fintype.card J) (j : ℕ) (b : K) :
    ∑ i, a i ^ h * ((nodal (univ.erase i) a).coeff j - b) /
      (nodal univ a).derivative.eval (a i) = if h = j then 1 else 0 := by
  have hdeg : (X^h : K[X]).degree < #(univ : Finset J) := by
    have : h < Fintype.card J := by omega
    simpa using this
  have htop := Lagrange.coeff_eq_sum ha.injOn hdeg
  have hneq : Fintype.card J - 1 ≠ h := by omega
  have h0 : ∑ i, a i ^ h / (nodal univ a).derivative.eval (a i) = 0 := by
    simpa [eval_nodal_derivative_eval_node_eq (mem_univ _), eval_nodal, coeff_X_pow, hneq]
      using htop.symm
  calc
    _ = (∑ i, a i ^ h * (nodal (univ.erase i) a).coeff j /
        (nodal univ a).derivative.eval (a i)) -
        b * ∑ i, a i ^ h / (nodal univ a).derivative.eval (a i) := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h0, mul_zero, sub_zero, monomial_coefficient_pairing a ha (by omega)]

/-- Any common scalar may be subtracted from the erased coefficients when the
test polynomial has zero leading-slot coefficient. -/
theorem polynomial_shifted_pairing (a : J → K) (ha : Function.Injective a)
    (f : K[X]) (hf : f.degree < Fintype.card J) (htop : f.coeff (Fintype.card J - 1) = 0)
    (j : ℕ) (c : K) :
    ∑ i, f.eval (a i) * ((nodal (univ.erase i) a).coeff j - c) /
      (nodal univ a).derivative.eval (a i) = f.coeff j := by
  have h0 := Lagrange.coeff_eq_sum (s := univ) ha.injOn (by simpa using hf)
  have hz : ∑ i, f.eval (a i) / (nodal univ a).derivative.eval (a i) = 0 := by
    simpa [eval_nodal_derivative_eval_node_eq (mem_univ _), eval_nodal, htop] using h0.symm
  calc
    _ = (∑ i, f.eval (a i) * (nodal (univ.erase i) a).coeff j /
        (nodal univ a).derivative.eval (a i)) -
        c * ∑ i, f.eval (a i) / (nodal univ a).derivative.eval (a i) := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hz, mul_zero, sub_zero, coefficient_pairing a ha f hf j]

/-- Divided-difference test for the Gram block of the new dual columns.
Setting f to a coefficient tail and c to the other tail at beta gives the
uncorrected dual Gram by reading a single coefficient. -/
theorem divided_difference_pairing (a : J → K) (ha : Function.Injective a)
    (β : K) (hab : ∀ i, a i ≠ β) (f : K[X]) (j : ℕ) (c : K)
    (hf : (f /ₘ (X-C β)).degree < Fintype.card J)
    (htop : (f /ₘ (X-C β)).coeff (Fintype.card J - 1) = 0) :
    ∑ i, (f.eval (a i)-f.eval β) * ((nodal (univ.erase i) a).coeff j - c) /
      ((a i-β) * (nodal univ a).derivative.eval (a i)) =
        (f /ₘ (X-C β)).coeff j := by
  refine (sum_congr rfl fun i _ => ?_).trans (polynomial_shifted_pairing a ha _ hf htop j c)
  have he := congrArg (fun P : K[X] => P.eval (a i)) (f.modByMonic_add_div (X-C β))
  simp only [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X] at he
  rw [show f.eval (a i)-f.eval β = (a i-β) * (f /ₘ (X-C β)).eval (a i) by rw [← he]; ring]
  rw [mul_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr (hab i))]

/-- Evaluating the polynomial coefficient tail at a left node recovers the
erased nodal coefficient used by the dual vector. -/
theorem erased_coefficient_tail (a : J → K) (i : J) (j : ℕ) :
    (nodal (univ.erase i) a).coeff j =
      ∑ k ∈ Icc (j+1) (Fintype.card J),
        a i ^ (k - (j+1)) * (nodal univ a).coeff k := by
  rw [nodal_erase_eq_nodal_div (mem_univ i), ← divByMonic_eq_div _ (monic_X_sub_C _),
    coeff_divByMonic_X_sub_C, natDegree_nodal, card_univ]

end Coefficients

section Convolution
variable {K : Type*} [Ring K]

/-- The negative sign in the definition of the moments is the convention for
the Bessel block with one right node. -/
theorem reciprocal_moments (N : ℕ) (h c m : ℕ → K)
    (hm : ∀ k, m k = if N ≤ k then -h (k-N) else 0)
    (hrec : ∀ t ≤ N, ∑ r ∈ range (t+1), c r * h (t-r) = if t = 0 then 1 else 0)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    -(∑ r ∈ range (N-j+1), c r * m (i+(N-j-r))) = if i = j then 1 else 0 := by
  by_cases hji : j ≤ i
  · have hsub : range (i-j+1) ⊆ range (N-j+1) :=
      range_subset_range.mpr (by omega)
    have hremove : (∑ r ∈ range (i-j+1), c r * m (i+(N-j-r))) =
        ∑ r ∈ range (N-j+1), c r * m (i+(N-j-r)) := by
      apply sum_subset hsub
      intro r hr hr'
      have hlt := mem_range.mp hr
      have hge : ¬r < i-j+1 := fun h => hr' (mem_range.mpr h)
      simp [hm, show ¬N ≤ i+(N-j-r) by omega]
    rw [← hremove]
    have hn : ∀ r ∈ range (i-j+1), c r * m (i+(N-j-r)) =
        -(c r * h (i-j-r)) := by
      intro r hr
      have hlt := mem_range.mp hr
      simp [hm, show N ≤ i+(N-j-r) by omega, show i+(N-j-r)-N = i-j-r by omega]
    rw [sum_congr rfl hn, sum_neg_distrib, neg_neg, hrec (i-j) (by omega)]
    have heq : i-j = 0 ↔ i=j := by omega
    simp [heq]
  · have hz : (∑ r ∈ range (N-j+1), c r * m (i+(N-j-r))) = 0 := by
      apply sum_eq_zero
      intro r hr
      simp [hm, show ¬N ≤ i+(N-j-r) by omega]
    simp [hz, show i ≠ j by omega]

end Convolution

section Completion
variable {K E I : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  [Fintype I] [DecidableEq I]

/-- Subtract half of the Gram block along the isotropic frame. -/
noncomputable def corrected (B : E →ₗ[K] E →ₗ[K] K) (w z : I → E) (j : I) : E :=
  z j - (1/2 : K) • ∑ a, B (z j) (z a) • w a

theorem corrected_pairings (B : E →ₗ[K] E →ₗ[K] K)
    (hsym : ∀ u v, B u v = B v u) (w z : I → E)
    (hww : ∀ i j, B (w i) (w j) = 0)
    (hwz : ∀ i j, B (w i) (z j) = if i=j then 1 else 0) :
    (∀ i j, B (w i) (corrected B w z j) = if i=j then 1 else 0) ∧
    (∀ j k, B (corrected B w z j) (corrected B w z k) = 0) := by
  classical
  have hwy (i j : I) : B (w i) (corrected B w z j) = if i=j then 1 else 0 := by
    simp [corrected, hwz, hww]
  have hzw (i j : I) : B (z i) (w j) = if j=i then 1 else 0 := by
    rw [hsym, hwz]
  have hzy (j k : I) : B (z j) (corrected B w z k) =
      B (z j) (z k) - (1/2 : K) * B (z k) (z j) := by
    simp [corrected, hzw, mul_ite, smul_eq_mul]
  refine ⟨hwy, fun j k => ?_⟩
  change B (z j - (1/2 : K) • ∑ a, B (z j) (z a) • w a) (corrected B w z k) = 0
  simp only [map_sub, LinearMap.sub_apply, hzy, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, hwy, smul_eq_mul]
  simp [mul_ite, hsym (z k) (z j)]
  ring

omit [CharZero K] [DecidableEq I] in
/-- The half-correction also preserves orthogonality to a distinguished middle
vector if that vector was already orthogonal to both families. -/
theorem middle_corrected (B : E →ₗ[K] E →ₗ[K] K) (w z : I → E) (v : E)
    (hw : ∀ a, B v (w a) = 0) (hz : ∀ j, B v (z j) = 0) (j : I) :
    B v (corrected B w z j) = 0 := by simp [corrected, hw, hz]

end Completion
end DualCompletion
