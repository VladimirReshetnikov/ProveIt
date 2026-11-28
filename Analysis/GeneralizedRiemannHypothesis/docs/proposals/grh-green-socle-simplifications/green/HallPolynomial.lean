import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Directional first derivative of the Hall polynomial at its augmentation.
The finite-module identification with this polynomial is proved in the report. -/
namespace HallPolynomial

open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- Local factor for a primary socle of dimension h, with direction b. -/
noncomputable def block (Q b : R) (h : ℕ) : R[X] :=
  ∏ j ∈ range h, (1 - C (Q ^ j) * (1 + C b * X))

theorem eval_block (Q b : R) (h : ℕ) : (block Q b (h+1)).eval 0 = 0 := by
  simp [block, prod_range_succ', eval_prod]

theorem derivative_block (Q b : R) (h : ℕ) :
    (derivative (block Q b (h+1))).eval 0 =
      -b * ∏ j ∈ range h, (1-Q^(j+1)) := by
  rw [block, prod_range_succ', derivative_mul]
  simp [eval_prod, derivative_mul]
  ring

/-- Any further primary blocks are harmless once two are present. -/
theorem mixed_vanishes (Q b Q' b' : R) (h h' : ℕ) (other : R[X]) :
    (derivative (block Q b (h+1) * block Q' b' (h'+1) * other)).eval 0 = 0 := by
  simp [derivative_mul, eval_block]

/-- Specializing the weighted sum to a line computes its directional derivative.
Here v u i is the multiplicity of the simple factor i in the submodule u. -/
theorem derivative_weighted_sum {U I : Type*} [DecidableEq I]
    (s : Finset U) (t : Finset I) (μ : U → R) (b : I → R) (v : U → I → ℕ) :
    (derivative (∑ u ∈ s, C (μ u) * ∏ i ∈ t, (1 + C (b i) * X)^(v u i))).eval 0 =
      ∑ u ∈ s, μ u * ∑ i ∈ t, (v u i : R) * b i := by
  simp [derivative_prod_finset, derivative_pow, derivative_mul,
    eval_finsetSum, eval_prod]

end HallPolynomial

#print axioms HallPolynomial.derivative_block
#print axioms HallPolynomial.mixed_vanishes
#print axioms HallPolynomial.derivative_weighted_sum
