import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Laplace moments on a half-plane

Differentiate under the integral sign using an integrable transform at a smaller positive rate
as a local majorant. A derivative inserts a factor of the negative integration variable.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat Real
namespace New

lemma isOpen_laplace_right (a : ℝ) : IsOpen {z : ℂ | a < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma integrableOn_laplace_linear {R : ℝ → ℝ} {C : ℝ} {s : ℂ} (hR : Measurable R)
    (hGrow : ∀ v ≥ 0, |R v| ≤ C * (1 + v)) (hs : 0 < s.re) :
    IntegrableOn (fun v : ℝ ↦ R v * cexp (-s * v)) (Ioi 0) := by
  have h (k : ℕ) : IntegrableOn (fun v : ℝ ↦ v ^ k * rexp (-s.re * v)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ))
       (by linarith [k.cast_nonneg (α := ℝ)]) one_pos hs)
  apply (((h 0).add (h 1)).const_mul C).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp, mul_re, neg_re, neg_im,
    ofReal_re, ofReal_im, mul_zero, sub_zero, Pi.add_apply, pow_zero, one_mul, pow_one]
  calc |R v| * rexp (-s.re * v) ≤ (C * (1 + v)) * rexp (-s.re * v) :=
        mul_le_mul_of_nonneg_right (hGrow v hv.le) (Real.exp_nonneg _)
       _ = _ := by ring

/-- Each derivative of a half-plane Laplace integral inserts a power of the integration
variable. Integrability at every rate in the open half-plane provides the local majorant. -/
lemma iteratedDeriv_laplaceOn {R : ℝ → ℝ} {b τ : ℝ} {Φ : ℂ → ℂ}
    (hIntegrable : ∀ s : ℂ, τ < s.re → IntegrableOn (fun v : ℝ ↦ R v * cexp ((b - s) * v)) (Ioi 0))
    (Φ_eq : ∀ s : ℂ, τ < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((b - s) * v))
    (k : ℕ) (s : ℂ) (hs : τ < s.re) :
    IntegrableOn (fun v : ℝ ↦ (-v) ^ k * R v * cexp ((b - s) * v)) (Ioi 0) ∧
      iteratedDeriv k Φ s = ∫ v in Ioi (0 : ℝ), (-v) ^ k * R v * cexp ((b - s) * v) := by
  induction k generalizing s with
  | zero => simpa [Φ_eq s hs] using hIntegrable s hs
  | succ k ih =>
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, 2 * ε < s.re - τ := exists_pos_mul_lt (sub_pos.2 hs) 2
    have h_nhds : {z : ℂ | τ < z.re} ∈ 𝓝 s := (isOpen_laplace_right _).mem_nhds hs
    let G (z : ℂ) (v : ℝ) : ℂ := (-v) ^ k * R v * cexp ((b - z) * v)
    -- On `re z > 2 ε + τ` the derivative in `z` is dominated by `‖G (ε + τ)‖ / ε`, since
    -- `ε v ≤ e^{ε v}`.
    have h_dom (v : ℝ) (hv : 0 < v) (z : ℂ) (hz : 2 * ε + τ < z.re) :
        ‖-v * G z v‖ ≤ ‖G (ε + τ) v‖ / ε := by
      have h_exp_le : v * ε * rexp ((b - z.re) * v) ≤ rexp ((b - (ε + τ)) * v) := by
        grw [lt_add_one (v * ε), Real.add_one_le_exp, ← Real.exp_add, Real.exp_le_exp]
        nlinarith
      have h_norm (w : ℂ) : ‖G w v‖ = v ^ k * |R v| * rexp ((b - w.re) * v) := by
        simp [G, abs_of_pos hv, norm_exp, mul_re]
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hv.le, h_norm, h_norm, add_re,
        ofReal_re, ofReal_re, le_div_iff₀ hε]
      calc v * (v ^ k * |R v| * rexp ((b - z.re) * v)) * ε
          = v ^ k * |R v| * (v * ε * rexp ((b - z.re) * v)) := by ring
        _ ≤ v ^ k * |R v| * rexp ((b - (ε + τ)) * v) := by gcongr
    have h_diff (v : ℝ) (z : ℂ) : HasDerivAt (fun z : ℂ ↦ G z v) (-v * G z v) z := by
      simpa [G, mul_comm, mul_left_comm, mul_assoc, mul_neg, neg_mul] using
        (((hasDerivAt_id z).const_sub (b : ℂ)).mul_const (v : ℂ)).cexp.const_mul ((-v : ℂ) ^ k * R v)
    have h_meas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (G z) (volume.restrict (Ioi 0)) :=
      .mono h_nhds fun z hz ↦ (ih z hz).left.aestronglyMeasurable
    have h_bound_int : IntegrableOn (fun v : ℝ ↦ ‖G (ε + τ) v‖ / ε) (Ioi 0) :=
      (ih (ε + τ) (by simpa using hε)).left.norm.div_const ε
    obtain ⟨h_int, h_deriv⟩ : IntegrableOn (fun v : ℝ ↦ -v * G s v) (Ioi 0) volume ∧
        HasDerivAt (fun z : ℂ ↦ ∫ v in Ioi 0, G z v) (∫ v in Ioi 0, -v * G s v) s :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le
        ((isOpen_laplace_right _).mem_nhds (lt_tsub_iff_right.1 hεs)) h_meas (ih s hs).left
        ((show Continuous (fun v : ℝ ↦ -(v : ℂ)) by fun_prop).aestronglyMeasurable.mul
          (ih s hs).left.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi h_dom) h_bound_int
        (.of_forall fun v z _ ↦ h_diff v z)
    have h_eq : iteratedDeriv k Φ =ᶠ[𝓝 s] fun z : ℂ ↦ ∫ v in Ioi 0, G z v :=
      .mono h_nhds fun z hz ↦ (ih z hz).right
    have h_succ (v : ℝ) : (-v : ℂ) ^ (k + 1) * R v * cexp ((b - s) * v) = -v * G s v := by
      simp [G, pow_succ', mul_assoc]
    simp only [h_succ, iteratedDeriv_succ]
    exact ⟨h_int, (h_deriv.congr_of_eventuallyEq h_eq).deriv⟩

/-- A derivative of a Laplace transform inserts a power of the integration variable. -/
lemma iteratedDeriv_laplace {R : ℝ → ℝ} {C : ℝ} {Φ : ℂ → ℂ} (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * (1 + v))
    (Φ_eq : ∀ s : ℂ, 0 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp (-s * v)) (k : ℕ) (s : ℂ)
    (hs : 0 < s.re) :
    IntegrableOn (fun v : ℝ ↦ (-v) ^ k * R v * cexp (-s * v)) (Ioi 0) ∧
      iteratedDeriv k Φ s = ∫ v in Ioi (0 : ℝ), (-v) ^ k * R v * cexp (-s * v) := by
  exact iteratedDeriv_laplaceOn (b := 0) (τ := 0)
    (fun w hw ↦ by simpa using integrableOn_laplace_linear hR R_le hw)
    (fun w hw ↦ by simpa using Φ_eq w hw) k s hs |>.imp (by simp) (by simp)

end New
