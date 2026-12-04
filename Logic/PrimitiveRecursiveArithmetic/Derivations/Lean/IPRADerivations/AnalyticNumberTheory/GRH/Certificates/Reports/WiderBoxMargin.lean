import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.ZeroFreeDiskMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticBoxCover
import Mathlib.Data.Nat.Log

/-!
# The report's explicit Harnack precision

The wider box needs only qualitative zero exclusion. Its clearance at the
left side and the value bounds on each disk give an explicit power-of-two
margin at every point between the contour's left edge and the Euler line.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxMargin

open Metric Set
open ComplexQuarticBoxCover (left InBox)

/-- The contour offset to the right of the critical line. -/
noncomputable def offset (L : ℕ) : ℝ := 1/(16*(L : ℝ))

/-- The enlarged rectangle used in the report's Harnack estimate. -/
def InWiderBox (L H : ℕ) (z : ℂ) : Prop :=
  1/2+offset L/2 ≤ z.re ∧ z.re ≤ 7/2 ∧ |z.im| ≤ (H : ℝ)+2

/-- The report's common magnitude majorant for either character branch. -/
def majorant (q H : ℕ) : ℕ := 256*(q+1)*(H+8)^2

theorem majorant_pos (q H : ℕ) : 0 < majorant q H :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos q)) (Nat.pow_pos (by omega))

/-- The bit precision in the report's wider-box Harnack estimate. -/
def precisionExponent (q L H : ℕ) : ℕ := 96*L*Nat.clog 2 (2*majorant q H)

/-- Twice the reciprocal of the Harnack margin, for the literal mesh guard. -/
def resolution (q L H : ℕ) : ℕ := 2^(precisionExponent q L H+1)

theorem resolution_pos (q L H : ℕ) : 0 < resolution q L H := by
  unfold resolution
  positivity

private theorem norm_lower_of_log_ratio {F M : ℝ} (hF : 0 < F) (hM : 1 ≤ M)
    {k : ℕ} (h : Real.log (M/F) ≤ (k : ℝ)*Real.log 2) :
    ((2 : ℝ)^k)⁻¹ ≤ F := by
  have hM' : 0 < M := zero_lt_one.trans_le hM
  rw [Real.log_div hM'.ne' hF.ne'] at h
  have hp : 0 < (2 : ℝ)^k := by positivity
  apply (Real.log_le_log_iff (inv_pos.mpr hp) hF).1
  rw [Real.log_inv,Real.log_pow]
  linarith only [h,Real.log_nonneg hM]

private theorem logarithm_majorant (q H : ℕ) :
    Real.log (2*(majorant q H : ℝ)) ≤ (Nat.clog 2 (2*majorant q H) : ℝ)*Real.log 2 := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (2*majorant q H)
  have hr : (2 : ℝ)*(majorant q H : ℝ) ≤ (2 : ℝ)^Nat.clog 2 (2*majorant q H) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 hn
  have hm := majorant_pos q H
  have hm' : (0 : ℝ) < (majorant q H : ℝ) := Nat.cast_pos.2 hm
  have h := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hm') hr
  rwa [Real.log_pow] at h

/-- The exact dyadic precision obtained from the report's wider-box assumption. -/
theorem margin_le_two (q L H : ℕ) (hL : 0 < L) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hupper : ∀ w, InWiderBox L H w → ‖f w‖ ≤ (majorant q H : ℝ))
    (hcenter : ∀ w : ℂ, w.re = 2 → |w.im| ≤ H → 1/2 ≤ ‖f w‖)
    (hnz : ∀ w, InWiderBox L H w → f w ≠ 0)
    {z : ℂ} (hz : InBox L H z) (hz₂ : z.re ≤ 2) :
    ((2 : ℝ)^precisionExponent q L H)⁻¹ ≤ ‖f z‖ := by
  let δ := offset L
  let R : ℝ := 3/2-δ/2
  let c : ℂ := z+((2-z.re : ℝ) : ℂ)
  let u : ℂ := z-c
  let F := fun w : ℂ => f (c+w)
  let M : ℝ := majorant q H
  have hM : 1 ≤ M := by
    have hN := majorant_pos q H
    change 1 ≤ (majorant q H : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hN)
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hδ : 0 < δ := by unfold δ offset; positivity
  have hδ₁ : δ ≤ 1/16 := by
    dsimp [δ,offset]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    have h : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hR : 0 < R := by dsimp [R]; linarith
  have hc : c.re = 2 := by simp [c,Complex.add_re,Complex.ofReal_re]
  have hci : c.im = z.im := by simp [c]
  have hcz : c+u = z := by dsimp [u]; ring
  have hu : ‖u‖ = 2-z.re := by
    rw [show u = -((2-z.re : ℝ) : ℂ) by dsimp [u,c]; ring,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hz₂)]
  have hz₁ : 1/2+δ ≤ z.re := hz.1
  have hug : δ/2 ≤ R-‖u‖ := by rw [hu]; dsimp [R]; linarith
  have hgap : 0 < R-‖u‖ := (half_pos hδ).trans_le hug
  have huR : u ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (sub_pos.1 hgap)
  have hbox (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : InWiderBox L H (c+w) := by
    have hwn := mem_ball_zero_iff.1 hw
    have hre := (Complex.abs_re_le_norm w).trans hwn.le
    have him := (Complex.abs_im_le_norm w).trans hwn.le
    have hci' : |c.im| ≤ (H : ℝ) := hci ▸ hz.2.2
    have hbi := abs_add_le c.im w.im
    rw [InWiderBox,Complex.add_re,hc,Complex.add_im]
    change 1/2+δ/2 ≤ 2+w.re ∧ 2+w.re ≤ 7/2 ∧ |c.im+w.im| ≤ (H : ℝ)+2
    dsimp [R] at hre him
    exact ⟨by linarith [(abs_le.1 hre).1],by linarith [(abs_le.1 hre).2],
      by linarith⟩
  have hFD : DifferentiableOn ℂ F (ball 0 R) := (hf.comp (by fun_prop)).differentiableOn
  have hFN (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : F w ≠ 0 := hnz _ (hbox w hw)
  have hFM (w : ℂ) (hw : w ∈ ball (0 : ℂ) R) : ‖F w‖ ≤ M := hupper _ (hbox w hw)
  have hlog := ZeroFreeDiskMargin.log_ratio_le F hR (zero_lt_one.trans_le hM) hFD hFN hFM huR
  have hscale : (R+‖u‖)/(R-‖u‖) ≤ 96*(L : ℝ) := by
    apply (div_le_iff₀ hgap).2
    have hd : R+‖u‖ ≤ 3 := by rw [hu]; dsimp [R]; linarith
    refine hd.trans ?_
    have h := mul_le_mul_of_nonneg_left hug (by positivity : 0 ≤ 96*(L : ℝ))
    have he : 96*(L : ℝ)*(δ/2) = 3 := by dsimp [δ,offset]; field_simp; norm_num
    rwa [he] at h
  have hscale' : 0 ≤ (R+‖u‖)/(R-‖u‖) := by positivity
  have hfc : 1/2 ≤ ‖F 0‖ := by
    change 1/2 ≤ ‖f (c+0)‖
    rw [_root_.add_zero]
    exact hcenter c hc (by rw [hci]; exact hz.2.2)
  have hb : Real.log (M/‖F 0‖) ≤ Real.log (2*M) := by
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ (by positivity : 0 < ‖F 0‖)).2
    nlinarith only [mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ ‖F 0‖-1/2 by linarith)]
  have hlogM : 0 ≤ Real.log (2*M) := Real.log_nonneg (by linarith)
  have hk : Real.log (M/‖F u‖) ≤ (precisionExponent q L H : ℝ)*Real.log 2 := calc
    _ ≤ (R+‖u‖)/(R-‖u‖)*Real.log (M/‖F 0‖) := hlog
    _ ≤ (R+‖u‖)/(R-‖u‖)*Real.log (2*M) := mul_le_mul_of_nonneg_left hb hscale'
    _ ≤ (96*(L : ℝ))*Real.log (2*M) := mul_le_mul_of_nonneg_right hscale hlogM
    _ ≤ (96*(L : ℝ))*((Nat.clog 2 (2*majorant q H) : ℝ)*Real.log 2) :=
      mul_le_mul_of_nonneg_left (logarithm_majorant q H) (by positivity)
    _ = _ := by unfold precisionExponent; push_cast; ring
  have hp := norm_lower_of_log_ratio (norm_pos_iff.mpr (hFN u huR)) hM hk
  simpa only [F,hcz] using hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxMargin
