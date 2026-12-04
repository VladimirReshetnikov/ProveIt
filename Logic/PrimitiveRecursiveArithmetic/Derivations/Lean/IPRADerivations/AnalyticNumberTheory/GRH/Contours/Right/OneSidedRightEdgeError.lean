import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPerronInversion
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalError
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The paid right edge for the one-sided quartic contour

The smoothing kernel is an integral of positive-base powers. On the
Euler line this gives the original quadratic bound, and a binary
length budget pays for integrating the actual split approximation error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRightEdgeError

open_ipra
open Complex MeasureTheory Set
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_mul eval_pw eval_succ eval_zero)
open StandardGaussian (readGaussian)
open QuarticTaylorBudgets (strictBinaryLength read_strictBinaryLength)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorReturnedFactors (reportPolynomial)
open QuarticTaylorRightScan (precision)
open QuarticTaylorRightContour (certified_log_derivative)
open QuarticTaylorContour (cutoff_lt_two)
open QuarticCharacterReading (character)
open ComplexQuarticBoxCover (GridCertified)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im eulerPoint_ne_zero eulerPoint_add_one_ne_zero)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLocalMajorant (phi)
open scoped Interval

/-- The quadratic kernel bound from its averaged power formula. -/
theorem kernel_norm_right {y Y h : ℝ} (hy : 0 < y) (hh : 0 < h) (hY : Y = y+h) (t : ℝ) :
    ‖smoothingKernel y Y h (eulerPoint t)‖ ≤ Y^2 := by
  let z := eulerPoint t
  have hz : z.re = 2 := eulerPoint_re t
  have hyY : y ≤ Y := by linarith
  have hz₀ : z ≠ 0 := eulerPoint_ne_zero t
  have hz₁ : z+1 ≠ 0 := eulerPoint_add_one_ne_zero t
  have hh₀ : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hEq :
      smoothingKernel y Y h z = (∫ v : ℝ in y..Y, (v : ℂ)^z)/((h : ℂ)*z) := by
    rw [integral_cpow (r := z) (Or.inl (by rw [hz]; norm_num)), smoothingKernel]
    field_simp [hh₀,hz₀,hz₁]
  have hI : ‖∫ v : ℝ in y..Y, (v : ℂ)^z‖ ≤ Y^2*|Y-y| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [uIoc_of_le hyY] at hv
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hv.1),hz,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (hy.trans hv.1).le hv.2 2
  have hnorm : 1 ≤ ‖z‖ := by
    have hp := Complex.abs_re_le_norm z
    rw [hz,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hp
    linarith
  rw [hEq,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  apply (div_le_iff₀ (mul_pos hh (norm_pos_iff.2 hz₀))).2
  have hd : |Y-y| = h := by rw [abs_of_nonneg (sub_nonneg.2 hyY)]; linarith
  rw [hd] at hI
  have hp : Y^2*h*1 ≤ Y^2*h*‖z‖ :=
    mul_le_mul_of_nonneg_left hnorm (mul_nonneg (sq_nonneg Y) hh.le)
  nlinarith only [hI, hp]

variable {n : ℕ}

/-- Choose the number of comparison bits from the exact height and kernel budget. -/
def rightErrorStage (J Y : PTm n) : PTm n := strictBinaryLength (two*(succ J)*pw Y two)

theorem read_rightErrorStage (J Y : PTm n) (e : Fin n → ℕ) :
    termValue (rightErrorStage J Y) e =
      (Nat.log 2 (2*(termValue J e+1)*(termValue Y e)^2)).succ := by
  unfold rightErrorStage
  rw [read_strictBinaryLength]
  simp only [eval_mul,eval_succ,eval_pw,eval_zero,Nat.zero_add,Nat.reduceAdd]

/-- A uniform pointwise comparison at the literal right-edge stage pays
for the corresponding smoothed integral with error strictly below one. -/
theorem right_error_of_pointwise (J Y : PTm n) (e : Fin n → ℕ) {y h T : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hY : (termValue Y e : ℝ) = y+h)
    (hT : 0 ≤ T) (hTJ : T ≤ (termValue J e : ℝ)+1) (g : ℂ → ℂ)
    (hg : ∀ t : ℝ, |t| ≤ T → ‖g (eulerPoint t)‖ ≤
      (1/2 : ℝ)^(termValue (rightErrorStage J Y) e)) :
    ‖∫ t in -T..T, g (eulerPoint t)*smoothingKernel y (termValue Y e) h (eulerPoint t)‖ < 1 := by
  let s := rightErrorStage J Y
  let eps := (1/2 : ℝ)^(termValue s e)
  let B := (termValue Y e : ℝ)^2
  have hlen : |T-(-T)| = 2*T := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have hr : ∀ t ∈ Ι (-T) T,
      ‖g (eulerPoint t)*smoothingKernel y (termValue Y e) h (eulerPoint t)‖ ≤ eps*B := by
    intro t ht
    rw [uIoc_of_le (neg_le_self hT)] at ht
    rw [norm_mul]
    exact mul_le_mul (hg t (abs_le.2 ⟨ht.1.le,ht.2⟩)) (kernel_norm_right hy hh hY t)
      (norm_nonneg _) (by positivity)
  have hB : 2*((termValue J e : ℝ)+1)*B < (2 : ℝ)^(termValue s e) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ))
      (2*(termValue J e+1)*(termValue Y e)^2)
    rw [read_rightErrorStage]
    dsimp only [B]
    exact_mod_cast h
  have hpay : eps*B*(2*T) < 1 := by
    have hT' := mul_le_mul_of_nonneg_right hTJ (show 0 ≤ 2*B by positivity)
    dsimp only [eps]
    rw [div_pow, one_pow, div_mul_eq_mul_div, MulOneClass.one_mul, div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith only [hT',hB]
  exact ((intervalIntegral.norm_integral_le_of_norm_le_const hr).trans_eq
    (congrArg (fun r : ℝ => eps*B*r) hlen)).trans_lt hpay

/-- The right-side comparison error is strictly below one for the same
Euler line, smoothing kernel, and literal precision used on the contour. -/
theorem report_right_error
    (m J L H D Y : PTm n) (e : Fin n → ℕ) {y h T : ℝ}
    (hy : 0 < y) (hh : 0 < h) (hY : (termValue Y e : ℝ) = y+h)
    (hT : 0 ≤ T) (hTJ : T ≤ (termValue J e : ℝ)+1) (hTH : T ≤ (termValue H e : ℝ))
    (hm : Nat.Prime (4*termValue m e+1)) (hL : 0 < termValue L e)
    (hD : 0 < termValue D e) (hHJ : termValue H e ≤ termValue J e+8)
    {stages radii}
    (hc : GridCertified (termValue m e) (termValue L e) (termValue H e) (termValue D e) stages radii) :
    let s := rightErrorStage J Y
    let k := precision m J D s
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (leading m J k) e
    let F := (character (termValue m e) hm).LFunction
    let K := smoothingKernel y (termValue Y e) h
    ‖∫ t in -T..T, (phi ids α lead 0 (eulerPoint t)+deriv F (eulerPoint t)/F (eulerPoint t)) *
      K (eulerPoint t)‖ < 1 := by
  let s := rightErrorStage J Y
  let k := precision m J D s
  let R := reportRoots m J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (leading m J k) e
  let P := reportPolynomial m J k e
  let F := (character (termValue m e) hm).LFunction
  apply right_error_of_pointwise J Y e hy hh hY hT hTJ
    (fun z => phi ids α lead 0 z+deriv F z/F z)
  intro t ht
  have hb : ComplexQuarticBoxCover.InBox (termValue L e) (termValue H e) (eulerPoint t) := by
    refine ⟨?_,?_,?_⟩
    · rw [eulerPoint_re]
      exact (cutoff_lt_two _ hL).le
    · rw [eulerPoint_re]
      norm_num
    · rw [eulerPoint_im]
      exact ht.trans hTH
  have hcmp := (certified_log_derivative m J L H D s e hm hL hD hHJ hc hb).2
  have hϕ : phi ids α lead 0 (eulerPoint t) =
      -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t)) := by
    rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
    change -(deriv (fun w => P.eval w) (eulerPoint t)/P.eval (eulerPoint t)) =
      -(P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t))
    rw [Polynomial.deriv]
  rw [hϕ,neg_add_eq_sub,norm_sub_rev]
  exact hcmp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRightEdgeError
