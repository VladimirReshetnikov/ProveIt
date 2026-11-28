import GreenKernel
import Mathlib.Algebra.Polynomial.Roots

/-! Recover the exact rank count from an existing scalar subspace generating
identity. In the application I is the type of subspaces, d their finite rank,
Q the field order, and 'source' is New.q_binomial_submodule at the full space. -/
namespace GreenCardinality
open Finset Polynomial GreenKernel

/-- Translate the literal signed coefficient used by New.heckePolyCoeff. -/
theorem source_weight {K : Type*} [CommRing K] (Q z : K) (j : ℕ) :
    (-z)^j * Q^(j.choose 2) = weight Q j * z^j := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pow_succ, pow_succ, weight]
    linear_combination (-z * Q^j) * ih

theorem count_rank {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (d : I → ℕ) (Q : K) (hQ : Q ≠ 0) {n j : ℕ} (hj : j ≤ n)
    (source : ∀ z : K, ∑ i, weight Q (d i) * z^(d i) = ∏ l ∈ range n, (1-Q^l*z)) :
    ((univ.filter (fun i : I => d i = j)).card : K) = gaussian Q n j := by
  classical
  have pol : (∑ i : I, C (weight Q (d i)) * X^(d i)) =
      ∑ l ∈ range (n+1), C (gaussian Q n l * weight Q l) * X^l := by
    apply Polynomial.funext
    intro z
    simpa [eval_finsetSum, moment] using (source z).trans (moment_eq_prod Q z n).symm
  have coeffs := congrArg (fun p : K[X] => p.coeff j) pol
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at coeffs
  have hright : (∑ l ∈ range (n+1), if j = l then gaussian Q n l * weight Q l else 0) =
      gaussian Q n j * weight Q j := by
    simp [show j < n+1 by omega]
  rw [hright] at coeffs
  have hleft : (∑ i : I, if j = d i then weight Q (d i) else 0) =
      ((univ.filter (fun i : I => d i = j)).card : K) * weight Q j := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : j = d i <;> simp [h, eq_comm]
  rw [hleft] at coeffs
  have nonzero : ∀ m, weight Q m ≠ 0 := by
    intro m
    induction m with
    | zero => simp [weight]
    | succ m ih => simp [weight, ih, hQ]
  exact mul_right_cancel₀ (nonzero j) coeffs

/-- Specialization in the source normalization, with no coefficient
conversion left to the caller. -/
theorem count_rank_of_qPochhammer {K I : Type*} [Field K] [Infinite K] [Fintype I]
    (d : I → ℕ) (Q : K) (hQ : Q ≠ 0) {n j : ℕ} (hj : j ≤ n)
    (source : ∀ z : K, ∑ i, (-z)^(d i) * Q^((d i).choose 2) = ∏ l ∈ range n, (1-Q^l*z)) :
    ((univ.filter (fun i : I => d i = j)).card : K) = gaussian Q n j :=
  count_rank d Q hQ hj fun z => by simpa only [source_weight] using source z

#print axioms count_rank
#print axioms count_rank_of_qPochhammer
end GreenCardinality
