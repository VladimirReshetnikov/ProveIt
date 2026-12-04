import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourKernelReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContourResidues

/-! # Literal kernel weights and uniform estimates on the left edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourKernel

open Complex Set Metric
open OneSidedHorizontalError (smoothingKernel)
open QuarticTaylorContourResidues (smoothingKernel_right)

/-- Kernel amplitude on the strip with real part at least `1/8`. -/
noncomputable def kernelCap (y h : ℕ) : ℝ :=
  8*((((y+h : ℕ) : ℝ)^3)+(y : ℝ)^3)/(h : ℝ)

/-- The Cauchy derivative budget on the narrower strip with real part at
least `1/4`. The Cauchy circle has radius `1/8`. -/
noncomputable def kernelSlope (y h : ℕ) : ℝ := 8*kernelCap y h

theorem kernel_cap (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (z : ℂ) (hl : (1 : ℝ)/8 ≤ z.re) (hr : z.re ≤ 2) :
    ‖smoothingKernel y (y+h : ℕ) h z‖ ≤ kernelCap y h := by
  let Y := y+h
  have power (N : ℕ) (hN : 0 < N) : ‖(N : ℂ)^(z+1)‖ ≤ (N : ℝ)^3 := by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hone : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hN',Complex.add_re,Complex.one_re]
    exact (Real.rpow_le_rpow_of_exponent_le hone (show z.re+1 ≤ (3 : ℝ) by linarith only [hr])).trans_eq
      (Real.rpow_natCast _ 3)
  have hz : (1 : ℝ)/8 ≤ ‖z‖ := hl.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
  have hz₁ : (1 : ℝ) ≤ ‖z+1‖ := by
    have hre : (1 : ℝ) ≤ (z+1).re := by rw [Complex.add_re,Complex.one_re]; linarith
    exact hre.trans ((le_abs_self (z+1).re).trans (Complex.abs_re_le_norm (z+1)))
  have hd : (h : ℝ)/8 ≤ ‖(h : ℂ)*z*(z+1)‖ := by
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    have hm := mul_le_mul hz hz₁ (show (0 : ℝ) ≤ 1 from zero_le_one) (norm_nonneg z)
    calc
      (h : ℝ)/8 = (h : ℝ)*(1/8*1) := by ring
      _ ≤ (h : ℝ)*(‖z‖*‖z+1‖) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ = _ := by ring
  unfold kernelCap smoothingKernel
  simp only [Complex.ofReal_natCast,norm_div]
  have numerator : ‖(Y : ℂ)^(z+1)-(y : ℂ)^(z+1)‖ ≤ (Y : ℝ)^3+(y : ℝ)^3 :=
    (norm_sub_le _ _).trans (add_le_add (power Y (Nat.add_pos_left hy h)) (power y hy))
  exact ((div_le_div_of_nonneg_right numerator (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity : (0 : ℝ) < (h : ℝ)/8) hd)).trans_eq (by ring)

/-- Distance between queries on a fixed vertical line. -/
theorem line_sub_norm (c t u : ℝ) : ‖(⟨c,t⟩ : ℂ)-⟨c,u⟩‖ = |t-u| := by
  have h : (⟨c,t⟩ : ℂ)-⟨c,u⟩ = Complex.I*((t-u : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  rw [h,norm_mul,Complex.norm_I,_root_.one_mul,Complex.norm_real,Real.norm_eq_abs]

/-- Uniform change in the exact kernel when only the ordinate varies. -/
theorem kernel_change (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (c t u : ℝ)
    (hc : c ∈ Icc (1/4 : ℝ) 1) :
    ‖smoothingKernel y (y+h : ℕ) h ⟨c,t⟩-smoothingKernel y (y+h : ℕ) h ⟨c,u⟩‖ ≤
      kernelSlope y h*|t-u| := by
  let K := smoothingKernel y (y+h : ℕ) h
  let U := {z : ℂ | 0 < z.re}
  let A : Set ℂ := Complex.reLm ⁻¹' Icc (1/4 : ℝ) 1
  have holomorphic : DifferentiableOn ℂ K U := smoothingKernel_right _ _ _
    (Nat.cast_pos.2 hy) (Nat.cast_pos.2 (Nat.add_pos_left hy h)) (Nat.cast_pos.2 hh)
  have closedDisk (z : ℂ) (hz : z ∈ A) (w : ℂ) (hw : w ∈ closedBall z (1/8)) : w.re ∈ Icc (1/8 : ℝ) 2 := by
    have hz' : z.re ∈ Icc (1/4 : ℝ) 1 := hz
    have hd : |w.re-z.re| ≤ (1 : ℝ)/8 := by
      have h := (Complex.abs_re_le_norm (w-z)).trans (by simpa only [mem_closedBall,dist_eq_norm] using hw)
      simpa only [Complex.sub_re] using h
    obtain ⟨lo,hi⟩ := abs_le.1 hd
    exact ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
  have deriv_bound (z : ℂ) (hz : z ∈ A) : ‖deriv K z‖ ≤ kernelSlope y h := by
    have disk : closedBall z (1/8 : ℝ) ⊆ U := fun w hw =>
      (by norm_num : (0 : ℝ) < 1/8).trans_le (closedDisk z hz w hw).1
    have r := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0 : ℝ) < 1/8) (holomorphic.diffContOnCl_ball disk) fun w hw => by
        have side := closedDisk z hz w (sphere_subset_closedBall hw)
        exact kernel_cap y h hy hh w side.1 side.2
    exact r.trans_eq (by unfold kernelSlope; ring)
  have differentiable (z : ℂ) (hz : z ∈ A) : HasDerivWithinAt K (deriv K z) A z := by
    have hz' : z.re ∈ Icc (1/4 : ℝ) 1 := hz
    have hu : z ∈ U := (by norm_num : (0 : ℝ) < 1/4).trans_le hz'.1
    have openU : IsOpen U := isOpen_lt continuous_const continuous_re
    exact ((holomorphic z hu).differentiableAt (openU.mem_nhds hu)).hasDerivAt.hasDerivWithinAt
  have convex : Convex ℝ A := (convex_Icc (1/4 : ℝ) 1).linear_preimage Complex.reLm
  have changeBound := convex.norm_image_sub_le_of_norm_hasDerivWithin_le differentiable deriv_bound
    (show (⟨c,u⟩ : ℂ) ∈ A from hc) (show (⟨c,t⟩ : ℂ) ∈ A from hc)
  simpa only [K,line_sub_norm] using changeBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_zero)
open StandardGaussian (readGaussian)
open ComplexPhaseReading (read_qmul)
open ComplexQuarticTableReading (imaginaryArgument)
open GaussianRationalHorner (qmul)
open RetainedRightContourRootSum (contourStep subst_contourStep)
open RetainedHorizontalContourGeometry (point)
open RetainedHorizontalContourKernel (kernel subst_kernel)
open RetainedHorizontalContourKernelReading (horizontalPoint read_point kernel_error_of_real_lower)

variable {n : ℕ}

/-- The upward cell weight for the left side, using the existing kernel
sample at real numerator `L` and signed height numerator `j−U`. -/
def rowWeight (p y h S L U j : PTm n) : PTm n := qmul (contourStep S) (kernel p y h L S j U)

ipra_subst rowWeight

private theorem read_step (S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (contourStep S) e = Complex.I/(termValue S e : ℂ) := by
  change readGaussian (point zero S one zero) e = _
  rw [read_point _ _ _ _ _ hS,eval_zero,show termValue (one : PTm n) e = 1 from rfl]
  apply Complex.ext <;> simp [horizontalPoint,imaginaryArgument,Complex.div_re,Complex.div_im]

/-- The same pointwise dyadic sample error holds after multiplication
by the exact differential `i/S`. -/
theorem row_weight_error (p y h S L U j : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : termValue L e ≤ 2*termValue S e) (hc : (1 : ℝ)/4 ≤ (termValue L e : ℝ)/termValue S e) :
    let z := horizontalPoint (termValue L e) (termValue S e) (termValue j e) (termValue U e)
    let Y := termValue y e+termValue h e
    ‖(Complex.I/(termValue S e : ℂ))*smoothingKernel (termValue y e) Y (termValue h e) z-
      readGaussian (rowWeight p y h S L U j) e‖ ≤
      8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*termValue S e*(2 : ℝ)^(termValue p e)) := by
  have err := kernel_error_of_real_lower p y h L S j U e hy hh hS hL hc
  dsimp only
  rw [rowWeight,read_qmul,read_step _ _ hS,← mul_sub,norm_mul,norm_div,Complex.norm_I,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left err (by positivity)).trans_eq (by ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourKernel
