import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! # The finite-field Möbius enumerator

For an array satisfying the Gaussian recurrence obtained by projecting onto
the quotient by a line, the coefficients of the factored polynomial are that
array times the subspace Möbius weights. The proof works over any commutative
ring and avoids division by a Gaussian factorial.
-/

namespace HallGaussian

open Finset Polynomial

variable {R : Type*} [CommRing R]

/-- Möbius weight of an r-dimensional subspace over a field of order Q. -/
def weight (Q : R) : ℕ → R
  | 0 => 1
  | r+1 => -(Q ^ r) * weight Q r

noncomputable def enumerator (Q : R) (h : ℕ) : R[X] :=
  ∏ j ∈ range h, (1 - C (Q ^ j) * X)

theorem enumerator_succ (Q : R) (h : ℕ) :
    enumerator Q (h+1) = (enumerator Q h).comp (C Q * X) * (1-X) := by
  simp [enumerator, prod_range_succ', Polynomial.prod_comp, sub_comp, mul_comp, pow_succ, mul_assoc]

/-- The entry c h r counts r-subspaces in h dimensions in the finite-field
application. A subspace containing the fixed line gives c h r, and each
(r+1)-subspace in the quotient has Q^(r+1) graph lifts disjoint from it. -/
theorem coeff_enumerator (Q : R) (c : ℕ → ℕ → R)
    (base : ∀ r, c 0 (r+1) = 0) (lines : ∀ h, c h 0 = 1)
    (rec : ∀ h r, c (h+1) (r+1) = c h r + Q ^ (r+1) * c h (r+1))
    (h r : ℕ) : (enumerator Q h).coeff r = c h r * weight Q r := by
  classical
  induction h generalizing r with
  | zero =>
    cases r with
    | zero => simp [enumerator, lines, weight]
    | succ r => simp [enumerator, base, coeff_one]
  | succ h ih =>
    rw [enumerator_succ, mul_sub, mul_one, coeff_sub]
    cases r with
    | zero => simp [ih, lines, weight]
    | succ r =>
      simp only [comp_C_mul_X_coeff, coeff_mul_X, ih, rec, weight]
      ring

/-- Multiplication by the factors -Q^i gives the closed Möbius weight. -/
theorem weight_eq_product (Q : R) (r : ℕ) :
    weight Q r = ∏ i ∈ range r, -(Q ^ i) := by
  induction r with
  | zero => simp [weight]
  | succ r ih => simp [weight, prod_range_succ, ih, mul_comm]

theorem natDegree_enumerator_le (Q : R) (h : ℕ) : (enumerator Q h).natDegree ≤ h := by
  induction h with
  | zero => simp [enumerator]
  | succ h ih =>
    have factor : ((1 : R[X]) - C (Q^h) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    simpa only [enumerator, prod_range_succ] using
      (natDegree_mul_le (p := enumerator Q h) (q := 1 - C (Q^h) * X)).trans (Nat.add_le_add ih factor)

/-- The generating function with its cardinal coefficients, as a polynomial
identity in the weight of a simple summand. -/
theorem gaussian_identity (Q : R) (c : ℕ → ℕ → R)
    (base : ∀ r, c 0 (r+1) = 0) (lines : ∀ h, c h 0 = 1)
    (rec : ∀ h r, c (h+1) (r+1) = c h r + Q ^ (r+1) * c h (r+1))
    (h : ℕ) : (∑ r ∈ range (h+1), C (c h r * weight Q r) * X^r) = enumerator Q h := by
  conv_rhs => rw [(enumerator Q h).as_sum_range_C_mul_X_pow'
    (Nat.lt_succ_of_le (natDegree_enumerator_le Q h))]
  simp_rw [coeff_enumerator Q c base lines rec]

end HallGaussian
