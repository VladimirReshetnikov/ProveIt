import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Quantitative finite Cauchy approximation

Read scalar coefficients from the actual Cauchy multilinear series.
The geometric comparison bounds the error of the finite polynomial
uniformly on any smaller closed disk.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteCauchyApproximation

open MeasureTheory Metric Polynomial Set
open scoped Interval BigOperators ENNReal NNReal

/-- The scalar coefficient of the actual Cauchy series. -/
noncomputable def coefficient (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  cauchyPowerSeries f c R n (fun _ => 1)

/-- A polynomial in the original variable with coefficients specified in the shifted basis. -/
noncomputable def shifted (co : ℕ → ℂ) (c : ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range N, C (co i) * (X-C c)^i

theorem eval_shifted (co : ℕ → ℂ) (c z : ℂ) (N : ℕ) :
    (shifted co c N).eval z = ∑ i ∈ Finset.range N, co i*(z-c)^i := by
  simp [shifted,eval_finsetSum]

theorem shifted_degree_le (co : ℕ → ℂ) (c : ℂ) (N : ℕ) :
    (shifted co c N).natDegree ≤ N := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have h := (natDegree_C_mul_le (co i) ((X-C c)^i)).trans
    (natDegree_pow_le_of_le i (natDegree_X_sub_C_le c))
  exact h.trans (by simpa using (Finset.mem_range.1 hi).le)

theorem norm_coefficient_le (f : ℂ → ℂ) (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖coefficient f c R n‖ ≤ M*(R⁻¹)^n := by
  have hIntegr : (∫ θ : ℝ in 0..2*Real.pi, ‖f (circleMap c R θ)‖) ≤ M*(2*Real.pi) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi)
      (f := fun θ : ℝ => ‖f (circleMap c R θ)‖) (C := M) (fun θ _ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
        exact hM _ (circleMap_mem_sphere c hR.le θ))
    rw [sub_zero,abs_of_pos Real.two_pi_pos,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hop :=
    (norm_cauchyPowerSeries_le f c R n).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIntegr (inv_nonneg.2 Real.two_pi_pos.le))
        (pow_nonneg (inv_nonneg.2 (abs_nonneg R)) n)
  have hcancel : (2*Real.pi)⁻¹*(M*(2*Real.pi)) = M := by field_simp
  rw [hcancel,abs_of_pos hR] at hop
  have hscalar : ‖coefficient f c R n‖ ≤ ‖cauchyPowerSeries f c R n‖ := by
    simpa only [coefficient,norm_one,Finset.prod_const_one,mul_one] using
      (cauchyPowerSeries f c R n).le_opNorm (fun _ => (1 : ℂ))
  exact hscalar.trans hop

private theorem cauchy_term (f : ℂ → ℂ) (c z : ℂ) (R : ℝ) (n : ℕ) :
    cauchyPowerSeries f c R n (fun _ => z-c) = coefficient f c R n*(z-c)^n := by
  simp [coefficient,cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,smul_eq_mul,mul_comm]

/-- Uniform value error of the actual truncated Cauchy polynomial. -/
theorem shifted_cauchy_error (f : ℂ → ℂ) (c : ℂ) {r R M : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (closedBall c R))
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (N : ℕ) {z : ℂ} (hz : ‖z-c‖ ≤ r) :
    ‖f z-(shifted (coefficient f c R) c N).eval z‖ ≤ M*(r/R)^N/(1-r/R) := by
  have hR : 0 < R := hr.trans_lt hrR
  let R₀ : ℝ≥0 := ⟨R,hR.le⟩
  have hSeries := hf.hasFPowerSeriesOnBall (R := R₀) hR
  have hball : z ∈ eball c (R₀ : ℝ≥0∞) := by
    change edist z c < (R₀ : ℝ≥0∞)
    rw [edist_dist,dist_eq_norm,ENNReal.ofReal_lt_coe_iff (norm_nonneg _)]
    exact hz.trans_lt hrR
  have hsum : HasSum (fun n => coefficient f c R n*(z-c)^n) (f z) := by
    have h := hSeries.hasSum_sub hball
    change HasSum (fun n => cauchyPowerSeries f c R n (fun _ => z-c)) (f z) at h
    simpa only [cauchy_term] using h
  have htail : HasSum (fun n => coefficient f c R (n+N)*(z-c)^(n+N))
      (f z-(shifted (coefficient f c R) c N).eval z) := by
    rw [eval_shifted]
    apply (hasSum_nat_add_iff' N).2
    simpa only [sub_add_cancel] using hsum
  let ρ := r/R
  have hρ : 0 ≤ ρ := div_nonneg hr hR.le
  have hρ₁ : ρ < 1 := (div_lt_one hR).2 hrR
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (circleMap_mem_sphere c hR.le 0))
  have hg := (hasSum_geometric_of_lt_one hρ hρ₁).mul_left (M*ρ^N)
  change _ ≤ M*ρ^N/(1-ρ)
  rw [div_eq_mul_inv]
  refine htail.norm_le_of_bounded hg fun n => ?_
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (M*(R⁻¹)^(n+N))*r^(n+N) :=
      mul_le_mul (norm_coefficient_le f c hR hM (n+N))
        (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)
    _ = (M*ρ^N)*ρ^n := by
      simp only [ρ,div_eq_mul_inv,pow_add,mul_pow]
      ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteCauchyApproximation
