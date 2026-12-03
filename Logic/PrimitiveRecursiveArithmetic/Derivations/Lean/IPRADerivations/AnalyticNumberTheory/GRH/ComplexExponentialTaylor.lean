import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Explicit error bounds for evaluating complex phases

Purely imaginary arguments preserve the norm of the exponential.
On the radius-eight disk the finite Taylor sum needs only twenty-two
terms plus one additional term per requested bit.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexExponentialTaylor

open scoped BigOperators

/-- On the imaginary axis the norm of the exponential difference is
at most the distance between the real parameters. -/
theorem norm_exp_imaginary_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I)‖ ≤ |x-y| := by
  have he : Complex.exp ((x : ℂ)*Complex.I)-Complex.exp ((y : ℂ)*Complex.I) =
      Complex.exp ((y : ℂ)*Complex.I)*(Complex.exp (Complex.I*((x-y : ℝ) : ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add,mul_one,Complex.ofReal_sub]
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)).trans_eq (Real.norm_eq_abs _)

/-- The phase exponential is globally one-Lipschitz in its real parameter. -/
theorem lipschitzWith_exp_imaginary :
    LipschitzWith 1 (fun x : ℝ => Complex.exp ((x : ℂ)*Complex.I)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul] using norm_exp_imaginary_sub_le x y

/-- The cutoff pays two additional error bits on the radius-eight disk. -/
def cutoff (p : ℕ) : ℕ := 22+p

private theorem scalar_tail_budget (p : ℕ) :
    (8 : ℝ)^(cutoff p)/((cutoff p).factorial : ℝ)*2 ≤ (1/2 : ℝ)^(p+2) := by
  induction p with
  | zero =>
    norm_num [cutoff]
  | succ p ih =>
    have hstep : (8 : ℝ)/((cutoff p : ℝ)+1) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).2
      unfold cutoff
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) p]
    have hcut : cutoff (p+1) = cutoff p+1 := by unfold cutoff; omega
    rw [hcut,pow_succ (8 : ℝ),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    calc
      _ = ((8 : ℝ)^cutoff p/((cutoff p).factorial : ℝ)*2)*(8/((cutoff p : ℝ)+1)) := by
        have hfact : 0 < ((cutoff p).factorial : ℝ) := by positivity
        field_simp
      _ ≤ (1/2 : ℝ)^(p+2)*(1/2) :=
        mul_le_mul ih hstep (by positivity) (by positivity)
      _ = _ := by rw [← pow_succ,show p+2+1 = p+1+2 by omega]

/-- The actual finite Taylor sum approximates the exponential uniformly
on the radius-eight disk to two bits beyond the requested precision. -/
theorem norm_exp_sub_taylor_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 8) :
    ‖Complex.exp z-∑ i ∈ Finset.range (cutoff p), z^i/(i.factorial : ℂ)‖ ≤
      (1/2 : ℝ)^(p+2) := by
  have hgeo : ‖z‖/(cutoff p).succ ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    unfold cutoff
    push_cast
    linarith only [hz,Nat.cast_nonneg (α := ℝ) p]
  refine (Complex.exp_bound' hgeo).trans ?_
  calc
    _ ≤ (8 : ℝ)^(cutoff p)/((cutoff p).factorial : ℝ)*2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity))
        (by norm_num)
    _ ≤ _ := scalar_tail_budget p

/-- The finite phase evaluation pays the truncation error and the
absolute error in its input angle. -/
theorem norm_taylor_phase_error_le (p : ℕ) {x y : ℝ} (hx : |x| ≤ 8) :
    ‖(∑ i ∈ Finset.range (cutoff p), ((x : ℂ)*Complex.I)^i/(i.factorial : ℂ))-
      Complex.exp ((y : ℂ)*Complex.I)‖ ≤ (1/2 : ℝ)^(p+2)+|x-y| := by
  have hz : ‖(x : ℂ)*Complex.I‖ ≤ 8 := by
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using hx
  have ht := norm_exp_sub_taylor_le p hz
  rw [norm_sub_rev] at ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp ((x : ℂ)*Complex.I)) _).trans
    (add_le_add ht (norm_exp_imaginary_sub_le x y))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexExponentialTaylor
