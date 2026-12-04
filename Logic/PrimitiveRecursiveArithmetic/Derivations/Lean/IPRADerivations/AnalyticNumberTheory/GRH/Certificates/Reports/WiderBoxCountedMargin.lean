import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxJensenCount
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.BlaschkeDiskFactorization
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Turning a nearby-zero count into a dyadic modulus bound

The remainder loses 13 times the majorant precision by Harnack. Each
nearby factor costs the bit precision of the clearance to the wider box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxCountedMargin

open Metric Set MeromorphicOn
open WiderBoxMargin (InWiderBox offset majorant majorant_pos)
open ComplexQuarticBoxCover (InBox)
open BlaschkeDiskFactorization (roots factor mem_roots_iff mem_closedBall_of_mem_roots
  norm_factor_at_zero_le_one distance_div_le_norm_factor exists_bounded_zero_free_remainder)
open scoped BigOperators

/-- The report's smaller exponent after counting zeros with multiplicity. -/
def precisionExponent (q L H : ℕ) : ℕ :=
  Nat.clog 2 (2*WiderBoxMargin.majorant q H)*(13+11*Nat.clog 2 (128*L))

theorem remainder_margin (g : ℂ → ℂ) {M : ℝ} (β : ℕ)
    (hM : 1 ≤ M) (hβ : 2*M ≤ (2 : ℝ)^β)
    (hg : DifferentiableOn ℂ g (ball 0 (7/4)))
    (hnz : ∀ z ∈ ball (0 : ℂ) (7/4), g z ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) (7/4), ‖g z‖ ≤ M)
    (hcenter : 1/2 ≤ ‖g 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ 3/2) : ((2 : ℝ)^(13*β))⁻¹ ≤ ‖g z‖ := by
  have hz' : z ∈ ball (0 : ℂ) (7/4) := mem_ball_zero_iff.2 (hz.trans_lt (by norm_num))
  have ht := ZeroFreeDiskMargin.log_ratio_le g (by norm_num) (zero_lt_one.trans_le hM) hg hnz hbound hz'
  have hscale : (7/4+‖z‖)/(7/4-‖z‖) ≤ 13 :=
    (div_le_iff₀ (by linarith)).2 (by linarith)
  have hn : 0 < ‖g 0‖ := (by norm_num : (0 : ℝ) < 1/2).trans_le hcenter
  have hlog₀ : Real.log (M/‖g 0‖) ≤ Real.log (2*M) := by
    apply Real.log_le_log (div_pos (zero_lt_one.trans_le hM) hn)
    apply (div_le_iff₀ hn).2
    nlinarith only [mul_nonneg (zero_le_one.trans hM) (sub_nonneg.2 hcenter)]
  have hlogM₀ : 0 ≤ Real.log (M/‖g 0‖) := Real.log_nonneg
    ((le_div_iff₀ hn).2 (by simpa using hbound 0 (mem_ball_self (by norm_num))))
  have hlogM : Real.log (2*M) ≤ (β : ℝ)*Real.log 2 := by
    have h := Real.log_le_log (by positivity : 0 < 2*M) hβ
    rwa [Real.log_pow] at h
  have hlog : Real.log (M/‖g z‖) ≤ (13*β : ℝ)*Real.log 2 := calc
    _ ≤ (7/4+‖z‖)/(7/4-‖z‖)*Real.log (M/‖g 0‖) := ht
    _ ≤ 13*Real.log (M/‖g 0‖) := mul_le_mul_of_nonneg_right hscale hlogM₀
    _ ≤ 13*Real.log (2*M) := mul_le_mul_of_nonneg_left hlog₀ (by norm_num)
    _ ≤ 13*((β : ℝ)*Real.log 2) := mul_le_mul_of_nonneg_left hlogM (by norm_num)
    _ = _ := by ring
  have hz0 := norm_pos_iff.mpr (hnz z hz')
  apply (Real.log_le_log_iff (by positivity) hz0).1
  rw [Real.log_inv, Real.log_pow]
  rw [Real.log_div (zero_lt_one.trans_le hM).ne' hz0.ne'] at hlog
  push_cast
  linarith only [hlog,Real.log_nonneg hM]

theorem lower_bound_of_multiplicities {ι : Type*} (S : Finset ι) (m : ι → ℕ)
    (b : ι → ℂ) (g f : ℂ) (β γ : ℕ)
    (hc : (∑ i ∈ S, m i) ≤ 11*β)
    (hb : ∀ i ∈ S, ((2 : ℝ)^γ)⁻¹ ≤ ‖b i‖)
    (hg : ((2 : ℝ)^(13*β))⁻¹ ≤ ‖g‖)
    (he : f = (∏ i ∈ S, b i ^ m i)*g) :
    ((2 : ℝ)^(β*(13+11*γ)))⁻¹ ≤ ‖f‖ := by
  let a := ((2 : ℝ)^γ)⁻¹
  have ha₀ : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hp : (a^(11*β)) ≤ ∏ i ∈ S, ‖b i‖^m i := calc
    _ ≤ a^(∑ i ∈ S, m i) := pow_le_pow_of_le_one ha₀ ha₁ hc
    _ = ∏ i ∈ S, a^m i := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => pow_nonneg ha₀ _)
      (fun i hi => pow_le_pow_left₀ ha₀ (hb i hi) _)
  have hf := mul_le_mul hp hg (by positivity) (Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _))
  rw [he,norm_mul,norm_prod]
  simp_rw [norm_pow]
  refine hf.trans_eq' ?_
  dsimp [a]
  rw [inv_pow,← pow_mul,← mul_inv,← pow_add]
  congr 2
  ring

private theorem sum_multiplicity_eq_finsum (f : ℂ → ℂ) (r : ℝ)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    ((∑ a ∈ roots f r, BlaschkeDiskFactorization.multiplicity f r a : ℕ) : ℤ) = ∑ᶠ a, divisor f (closedBall 0 r) a := by
  rw [Nat.cast_sum, finsum_eq_sum _ ((divisor f (closedBall 0 r)).finiteSupport (isCompact_closedBall 0 r))]
  exact Finset.sum_congr rfl (fun a _ => Int.toNat_of_nonneg (hf.divisor_nonneg a))

/-- Exact Jensen and Harnack losses on the report's concentric disks. -/
theorem disk_margin (f : ℂ → ℂ) {M : ℝ} (β γ : ℕ)
    (hM : 1 ≤ M) (hβ : 2*M ≤ (2 : ℝ)^β)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (15/8)))
    (hcenter : 1/2 ≤ ‖f 0‖)
    (hbound : ∀ w ∈ sphere 0 (15/8), ‖f w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 3/2)
    (hclear : ∀ a ∈ roots f (7/4), 4*((2 : ℝ)^γ)⁻¹ ≤ ‖z-a‖) :
    ((2 : ℝ)^(β*(13+11*γ)))⁻¹ ≤ ‖f z‖ := by
  have hf₀ : f 0 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le hcenter)
  obtain ⟨g,hg,hgM,hgnz,he⟩ := exists_bounded_zero_free_remainder (r := (7/4 : ℝ))
    (R := (15/8 : ℝ)) (by norm_num) (by norm_num) hf hf₀ hbound
  have hsub : closedBall (0 : ℂ) (7/4) ⊆ closedBall 0 (15/8) :=
    closedBall_subset_closedBall (by norm_num)
  have ha {a : ℂ} (hm : a ∈ roots f (7/4)) : a ∈ ball 0 (15/8) :=
    (closedBall_subset_ball (by norm_num)) (mem_closedBall_of_mem_roots hm)
  have hzR : z ∈ closedBall 0 (15/8) := mem_closedBall_zero_iff.2 (hz.trans (by norm_num))
  have hc : (∑ a ∈ roots f (7/4), BlaschkeDiskFactorization.multiplicity f (7/4) a) ≤ 11*β := by
    have hN := WiderBoxJensenCount.count_le f β hM hβ hf hcenter hbound
    rw [← sum_multiplicity_eq_finsum f _ (hf.mono hsub)] at hN
    exact_mod_cast hN
  have hgcenter : 1/2 ≤ ‖g 0‖ := by
    have h := hcenter
    rw [he 0 (mem_closedBall_self (by norm_num)),norm_mul,norm_prod] at h
    simp_rw [norm_pow] at h
    refine h.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    apply Finset.prod_le_one (fun a _ => pow_nonneg (norm_nonneg _) _)
    intro a hm
    exact pow_le_one₀ (norm_nonneg _) (norm_factor_at_zero_le_one (by norm_num)
      (mem_ball_zero_iff.1 (ha hm)).le)
  have hSub : ball (0 : ℂ) (7/4) ⊆ closedBall 0 (15/8) := ball_subset_closedBall.trans hsub
  have hgm := remainder_margin g β hM hβ (hg.differentiableOn.mono hSub)
    (fun w hw => hgnz w (ball_subset_closedBall hw)) (fun w hw => hgM w (hSub hw)) hgcenter hz
  refine lower_bound_of_multiplicities (roots f (7/4)) (BlaschkeDiskFactorization.multiplicity f (7/4))
    (fun a => factor (15/8) a z) (g z) (f z) β γ hc ?_ hgm (he z hzR)
  intro a hm
  refine _root_.le_trans ?_ (distance_div_le_norm_factor (ha hm) hzR)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2*(15/8))).2
  nlinarith only [hclear a hm,inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) γ)]

/-- Twice the reciprocal of the sharper Jensen margin, for the literal mesh guard. -/
def resolution (q L H : ℕ) : ℕ := 2^(precisionExponent q L H+1)

theorem resolution_pos (q L H : ℕ) : 0 < resolution q L H := by
  unfold resolution
  positivity

/-- The Jensen resolution is strictly smaller at every positive report offset. -/
theorem resolution_lt_harnack (q L H : ℕ) (hL : 0 < L) :
    resolution q L H < WiderBoxMargin.resolution q L H := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let γ := Nat.clog 2 (128*(k+1))
  let β := Nat.clog 2 (2*majorant q H)
  have hpow : k+1 ≤ 2^k := by simpa using Nat.choose_succ_le_two_pow k 1
  have hγ : γ ≤ k+7 := (Nat.clog_le_iff_le_pow (by decide)).2 <| calc
    128*(k+1) ≤ 128*2^k := Nat.mul_le_mul_left _ hpow
    _ = 2^(k+7) := by rw [pow_add]; norm_num; ring
  have hβ : 0 < β := by
    have hm := majorant_pos q H
    exact Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hn : 13+11*γ < 96*(k+1) := by omega
  apply Nat.pow_lt_pow_right (by decide)
  unfold precisionExponent WiderBoxMargin.precisionExponent
  apply Nat.add_lt_add_right
  change β*(13+11*γ) < 96*(k+1)*β
  rw [Nat.mul_comm (96*(k+1)) β]
  exact Nat.mul_lt_mul_of_pos_left hn hβ

private theorem twice_factor_clearance (L : ℕ) (hL : 0 < L) :
    4*((2 : ℝ)^Nat.clog 2 (128*L))⁻¹ ≤ offset L/2 := by
  have hpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have h := (Nat.cast_le (α := ℝ)).2 (Nat.le_pow_clog (by decide : 1 < 2) (128*L))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have hh := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 128*L) h
  calc
    _ ≤ 4*(1/(128*(L : ℝ))) :=
      mul_le_mul_of_nonneg_left (by simpa only [one_div] using hh) (by norm_num)
    _ = _ := by unfold offset; field_simp; norm_num

/-- The report's sharper margin from qualitative exclusion on the wider box.
The larger local disk requires only a magnitude bound. Its left side may
contain zeros, which enter the multiplicity count. -/
theorem margin_le_two (q L H : ℕ) (hL : 0 < L) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hupper : ∀ w : ℂ, 1/8 ≤ w.re → ‖w‖ ≤ (H : ℝ)+8 → ‖f w‖ ≤ (majorant q H : ℝ))
    (hcenter : ∀ w : ℂ, w.re = 2 → |w.im| ≤ H → 1/2 ≤ ‖f w‖)
    (hnz : ∀ w, InWiderBox L H w → f w ≠ 0)
    {z : ℂ} (hz : InBox L H z) (hz₂ : z.re ≤ 2) :
    ((2 : ℝ)^precisionExponent q L H)⁻¹ ≤ ‖f z‖ := by
  let c : ℂ := z+((2-z.re : ℝ) : ℂ)
  let u : ℂ := z-c
  let F := fun w : ℂ => f (c+w)
  let M : ℝ := majorant q H
  let β := Nat.clog 2 (2*majorant q H)
  let γ := Nat.clog 2 (128*L)
  have hM : 1 ≤ M := by
    change 1 ≤ (majorant q H : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (majorant_pos q H))
  have hβ : 2*M ≤ (2 : ℝ)^β := by
    simpa only [M,β,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).2 (Nat.le_pow_clog (by decide : 1 < 2) (2*majorant q H))
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hδ₀ : 0 ≤ offset L := by unfold offset; positivity
  have hδ₁ : offset L ≤ 1/16 := by
    unfold offset
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith only [hL']
  have hc : c.re = 2 := by simp [c,Complex.add_re,Complex.ofReal_re]
  have hci : c.im = z.im := by simp [c]
  have hcz : c+u = z := by dsimp [u]; ring
  have hcH : |c.im| ≤ (H : ℝ) := by rw [hci]; exact hz.2.2
  have hz₁ : 1/2+offset L ≤ z.re := hz.1
  have hu : ‖u‖ ≤ 3/2 := by
    rw [show u = -((2-z.re : ℝ) : ℂ) by dsimp [u,c]; ring,
      norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hz₂)]
    linarith only [hz₁,hδ₀]
  have hFA : AnalyticOnNhd ℂ F (closedBall 0 (15/8)) :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (hf.comp (by fun_prop))).mono (subset_univ _)
  have hFC : 1/2 ≤ ‖F 0‖ := by
    change 1/2 ≤ ‖f (c+0)‖
    rw [_root_.add_zero]
    exact hcenter c hc hcH
  have hFB (w : ℂ) (hw : w ∈ sphere 0 (15/8)) : ‖F w‖ ≤ M := by
    have hwn := mem_sphere_zero_iff_norm.1 hw
    have hre := (Complex.abs_re_le_norm w).trans hwn.le
    have hcn : ‖c‖ ≤ 2+(H : ℝ) := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      linarith
    apply hupper
    · rw [Complex.add_re,hc]
      linarith only [(abs_le.1 hre).1]
    · have h := norm_add_le c w
      linarith only [h,hcn,hwn]
  have hclear (a : ℂ) (ha : a ∈ roots F (7/4)) : 4*((2 : ℝ)^γ)⁻¹ ≤ ‖u-a‖ := by
    refine (twice_factor_clearance L hL).trans ?_
    by_contra! hclose
    have he : z-(c+a) = u-a := by dsimp [u]; ring
    rw [← he] at hclose
    have hre := (Complex.abs_re_le_norm (z-(c+a))).trans_lt hclose
    have him := (Complex.abs_im_le_norm (z-(c+a))).trans_lt hclose
    rw [Complex.sub_re] at hre
    rw [Complex.sub_im] at him
    have hca : InWiderBox L H (c+a) := by
      refine ⟨?_,?_,?_⟩
      · linarith only [(abs_lt.1 hre).2,hz₁]
      · linarith only [(abs_lt.1 hre).1,hz₂,hδ₁]
      · have hA := abs_sub_comm (c+a).im z.im
        have h := abs_add_le ((c+a).im-z.im) z.im
        have h' : (c+a).im-z.im+z.im = (c+a).im := sub_add_cancel _ _
        rw [h',hA] at h
        linarith only [h,him,hz.2.2,hδ₁]
    have hab := mem_closedBall_of_mem_roots ha
    have hfSmall := hFA.mono (closedBall_subset_closedBall (by norm_num : (7/4 : ℝ) ≤ 15/8))
    have hdiv := mem_roots_iff.1 ha
    have hne : F a ≠ 0 := hnz _ hca
    rw [hfSmall.divisor_apply hab,(hfSmall a hab).analyticOrderAt_eq_zero.mpr hne] at hdiv
    exact hdiv rfl
  have h := disk_margin F β γ hM hβ hFA hFC hFB hu hclear
  simpa only [precisionExponent,β,γ,F,hcz] using h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WiderBoxCountedMargin
