import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Entire finite approximants for regularized zeta

The correcting elementary power removes the divergent integral part of
the truncated ordinary Dirichlet sum. Each finite approximant is entire.
Adjacent differences are bounded by an explicit decreasing power.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RegularizedZetaPartialSums

open Complex Filter MeasureTheory Set DirichletCharacter
open scoped Interval BigOperators

/-- The corrected partial sum before multiplication by imprimitive Euler factors. -/
noncomputable def partialSum (N : ℕ) (z : ℂ) : ℂ :=
  (z-1)*(∑ i ∈ Finset.range N, (((i : ℝ)+1 : ℝ) : ℂ)^(-z))+
    (((N : ℝ)+1 : ℝ) : ℂ)^(1-z)

/-- A single difference between successive entire approximants. -/
noncomputable def increment (N : ℕ) (z : ℂ) : ℂ := partialSum (N+1) z-partialSum N z

theorem differentiable_partial (N : ℕ) : Differentiable ℂ (partialSum N) := by
  unfold partialSum
  have hp (i : ℕ) : ((((i : ℝ)+1 : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hsum : Differentiable ℂ (fun z : ℂ => ∑ i ∈ Finset.range N, (((i : ℝ)+1 : ℝ) : ℂ)^(-z)) := by
    apply Differentiable.fun_sum
    intro i _
    exact differentiable_id.neg.const_cpow (Or.inl (hp i))
  exact ((differentiable_id.sub_const 1).mul hsum).add
    ((differentiable_const (1 : ℂ)).sub differentiable_id |>.const_cpow (Or.inl (hp N)))

theorem differentiable_increment (N : ℕ) : Differentiable ℂ (increment N) :=
  (differentiable_partial (N+1)).sub (differentiable_partial N)

@[simp] theorem partial_zero (z : ℂ) : partialSum 0 z = 1 := by
  simp [partialSum]

/-- Regularized adjacent difference, with the removable value included. -/
theorem increment_eq_bin_error (N : ℕ) (z : ℂ) :
    let x := (N : ℝ)+1
    increment N z = (z-1)*((x : ℂ)^(-z)-(∫ u : ℝ in x..(x+1), (u : ℂ)^(-z))) := by
  let x := (N : ℝ)+1
  by_cases hz : z = 1
  · subst z
    simp [increment,partialSum]
  have hzneg : -z ≠ -(1 : ℂ) := fun he => hz (neg_injective he)
  have hE : (∫ u : ℝ in x..(x+1), (u : ℂ)^(-z)) =
      (((x+1 : ℝ) : ℂ)^(1-z)-(x : ℂ)^(1-z))/(1-z) := by
    rw [integral_cpow (r := -z) (Or.inr ⟨hzneg, ?_⟩)]
    · simp only [sub_eq_add_neg,add_comm (-z) (1 : ℂ)]
    · have hx : 0 < x := by dsimp only [x]; positivity
      rw [uIcc_of_le (by linarith)]
      intro hh
      exact (not_le_of_gt hx) hh.1
  change increment N z = (z-1)*((x : ℂ)^(-z)-(∫ u : ℝ in x..(x+1), (u : ℂ)^(-z)))
  rw [increment,partialSum,partialSum,Finset.sum_range_succ,Nat.cast_succ,hE]
  change (z-1)*(_+(x : ℂ)^(-z))+((x+1 : ℝ) : ℂ)^(1-z)-
      ((z-1)*_+(x : ℂ)^(1-z)) =
    (z-1)*((x : ℂ)^(-z)-(((x+1 : ℝ) : ℂ)^(1-z)-(x : ℂ)^(1-z))/(1-z))
  have hden : 1-z ≠ 0 := fun he => hz (sub_eq_zero.mp he).symm
  field_simp [hden]
  ring

private theorem cpow_bin_error_le {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 1 ≤ x) :
    ‖(x : ℂ)^(-z)-(∫ u : ℝ in x..(x+1), (u : ℂ)^(-z))‖ ≤
      ‖z‖*x^(-z.re-1) := by
  let f := fun u : ℝ => (u : ℂ)^(-z)
  let df := fun u : ℝ => (-z)*(u : ℂ)^(-z-1)
  let C := ‖z‖*x^(-z.re-1)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he,zero_re] at hz
    exact (_root_.lt_irrefl (0 : ℝ)) hz
  have hder (u : ℝ) (hu : u ∈ Icc x (x+1)) : HasDerivAt f (df u) u :=
    hasDerivAt_ofReal_cpow_const (hx₀.trans_le hu.1).ne' (neg_ne_zero.mpr hz₀)
  have hder_norm (u : ℝ) (hu : u ∈ Icc x (x+1)) : ‖df u‖ ≤ C := by
    dsimp only [df,C]
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (hx₀.trans_le hu.1),
      Complex.sub_re,Complex.neg_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx₀ hu.1 (by linarith)) (norm_nonneg _)
  have hL (u : ℝ) (hu : u ∈ Icc x (x+1)) : ‖f x-f u‖ ≤ C := by
    have hLip := (convex_Icc x (x+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hder t ht).hasDerivWithinAt) hder_norm
      (show x ∈ Icc x (x+1) from ⟨le_rfl,by linarith⟩) hu
    rw [norm_sub_rev] at hLip
    have hdist : ‖u-x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hu.1)]; linarith [hu.2]
    exact hLip.trans ((mul_le_mul_of_nonneg_left hdist (by dsimp only [C]; positivity)).trans_eq (mul_one _))
  have hint : IntervalIntegrable f volume x (x+1) :=
    (continuousOn_of_forall_continuousAt (fun u hu => (hder u hu).continuousAt)).intervalIntegrable_of_Icc
      (by linarith)
  have hrepr : f x-(∫ u : ℝ in x..(x+1), f u) = ∫ u : ℝ in x..(x+1), (f x-f u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,intervalIntegral.integral_const]
    simp
  change ‖f x-(∫ u in x..(x+1), f u)‖ ≤ C
  rw [hrepr]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => f x-f u) (a := x) (b := x+1) (C := C) (fun u hu => by
      rw [uIoc_of_le (by linarith)] at hu
      exact hL u ⟨hu.1.le,hu.2⟩)
  simpa using hh

theorem norm_increment_le (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖increment N z‖ ≤ ‖z-1‖*‖z‖*((N : ℝ)+1)^(-z.re-1) := by
  rw [increment_eq_bin_error,norm_mul]
  have h := cpow_bin_error_le hz (show 1 ≤ (N : ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact ((mul_le_mul_of_nonneg_left h (norm_nonneg _))).trans_eq (by ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RegularizedZetaPartialSums
