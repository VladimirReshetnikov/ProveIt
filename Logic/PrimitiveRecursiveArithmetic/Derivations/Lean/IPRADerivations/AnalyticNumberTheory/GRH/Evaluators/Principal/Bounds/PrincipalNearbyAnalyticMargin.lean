import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.WiderBoxCountedGridPrecision

/-! The uniform wider-box zero exclusion gives an explicit analytic
margin throughout the neighborhood tested by the literal split roots. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNearbyAnalyticMargin

open DirichletCharacter Metric MeromorphicOn
open ComplexQuarticBoxCover (InBox left)
open WiderBoxMargin (InWiderBox offset majorant majorant_pos)
open WiderBoxCountedMargin (disk_margin)
open BlaschkeDiskFactorization (roots mem_roots_iff mem_closedBall_of_mem_roots)

def nearbyExponent (q L H : ℕ) : ℕ :=
  Nat.clog 2 (2*majorant q H)*(13+11*(Nat.clog 2 (128*L)+4))

def meshExponent (q L H : ℕ) : ℕ :=
  Nat.clog 2 (2*majorant q H)*(13+11*(Nat.clog 2 (128*L)+5))

private theorem factor_budget (L v : ℕ) (hL : 0 < L) :
    4*((2 : ℝ)^(Nat.clog 2 (128*L)+v))⁻¹ ≤ 1/((32*(2 : ℝ)^v)*(L : ℝ)) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hp := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (128*L)
  have pay : (128 : ℝ)*L ≤ (2 : ℝ)^Nat.clog 2 (128*L) := by exact_mod_cast hp
  rw [pow_add, ← div_eq_mul_inv]
  have hpos : (0 : ℝ) < (2 : ℝ)^Nat.clog 2 (128*L)*2^v := by positivity
  have hden : (0 : ℝ) < (32*(2 : ℝ)^v)*(L : ℝ) := by positivity
  apply (div_le_div_iff₀ hpos hden).2
  rw [_root_.one_mul]
  calc
    _ = (128*(L : ℝ))*2^v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pay (by positivity)

private theorem half_offset (L : ℕ) (hL : 0 < L) : offset L/2 = 1/(32*(L : ℝ)) := by
  have hLp : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold offset
  field_simp; ring

private theorem principal_margin_of_clearance (q L H γ : ℕ) [NeZero q] (hL : 0 < L)
    (hnz : ∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0)
    {z₀ z : ℂ} (hz₀ : InBox L H z₀) {δ : ℝ}
    (hfactor : 4*((2 : ℝ)^γ)⁻¹ ≤ δ)
    (hnear : ‖z-z₀‖ ≤ offset L/2-δ) :
    ((2 : ℝ)^(Nat.clog 2 (2*majorant q H)*(13+11*γ)))⁻¹ ≤ ‖LFunctionTrivChar₁ q z‖ := by
  let F := LFunctionTrivChar₁ q
  let M : ℝ := majorant q H
  let β := Nat.clog 2 (2*majorant q H)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hδ0 : 0 ≤ δ := _root_.le_trans (by positivity) hfactor
  have hoff : offset L/2 ≤ 1/32 := by
    rw [half_offset L hL]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hδ : δ ≤ 1/32 := by linarith only [norm_nonneg (z-z₀),hnear,hoff]
  have hre : |z.re-z₀.re| ≤ offset L/2-δ := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (z-z₀)).trans hnear
  have him : |z.im-z₀.im| ≤ offset L/2-δ := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (z-z₀)).trans hnear
  have lhs : 1/2+offset L/2+δ ≤ z.re := by
    have he := hz₀.1
    change 1/2+offset L ≤ z₀.re at he
    linarith only [he,(abs_le.1 hre).1]
  have hi : |z.im| ≤ (H : ℝ)+1/32 := by
    calc
      _ = |(z.im-z₀.im)+z₀.im| := by rw [sub_add_cancel]
      _ ≤ |z.im-z₀.im|+|z₀.im| := abs_add_le ..
      _ ≤ _ := by linarith only [him,hz₀.2.2,hoff,hδ0]
  rcases _root_.le_total z.re 2 with hz₂ | hz₂
  · let c : ℂ := z+((2-z.re : ℝ) : ℂ)
    let u := z-c
    let G := fun w : ℂ => F (c+w)
    have hc : c.re = 2 := by simp [c,Complex.add_re,Complex.ofReal_re]
    have hci : c.im = z.im := by simp [c,Complex.add_im,Complex.ofReal_im]
    have hcz : c+u = z := by dsimp [u]; ring
    have hu : ‖u‖ ≤ 3/2 := by
      rw [show u = -((2-z.re : ℝ) : ℂ) by dsimp [u,c]; ring,
        norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 hz₂)]
      have ho : 0 ≤ offset L/2 := by rw [half_offset L hL]; positivity
      linarith only [lhs,hδ0,ho]
    have hG : AnalyticOnNhd ℂ G (closedBall 0 (15/8)) :=
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr
        ((differentiable_LFunctionTrivChar₁ q).comp (by fun_prop))).mono (Set.subset_univ _)
    have hCenter : 1/2 ≤ ‖G 0‖ := by
      change 1/2 ≤ ‖F (c+0)‖
      rw [_root_.add_zero]
      exact DirichletRightStripMargin.half_le_norm_regularized_principal_of_two_le q hc.ge
    have hUpper (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (15/8)) : ‖G w‖ ≤ M := by
      have hwn := mem_sphere_zero_iff_norm.1 hw
      have hwr := (Complex.abs_re_le_norm w).trans hwn.le
      have hcn : ‖c‖ ≤ 2+(H : ℝ)+1/32 := by
        have h := Complex.norm_le_abs_re_add_abs_im c
        rw [hc, hci, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
        linarith only [h,hi]
      have hr : 1/8 ≤ (c+w).re := by rw [Complex.add_re,hc]; linarith only [(abs_le.1 hwr).1]
      have hn : ‖c+w‖ ≤ (H : ℝ)+8 := by linarith only [norm_add_le c w,hwn,hcn,hδ]
      simpa only [G, F, M, majorant, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        using DirichletWiderBoxBounds.norm_principal_le q (Nat.cast_nonneg (α := ℝ) H) hr hn
    have hClear (a : ℂ) (ha : a ∈ roots G (7/4)) : 4*((2 : ℝ)^γ)⁻¹ ≤ ‖u-a‖ := by
      refine hfactor.trans ?_
      by_contra! hclose
      have ee : z-(c+a) = u-a := by dsimp [u]; ring
      rw [← ee] at hclose
      have hreal := (Complex.abs_re_le_norm (z-(c+a))).trans_lt hclose
      have himag := (Complex.abs_im_le_norm (z-(c+a))).trans_lt hclose
      rw [Complex.sub_re] at hreal
      rw [Complex.sub_im] at himag
      have hw : InWiderBox L H (c+a) := by
        refine ⟨?_, ?_, ?_⟩
        · linarith only [lhs,(abs_lt.1 hreal).2]
        · linarith only [hz₂,(abs_lt.1 hreal).1,hδ]
        · have sum := abs_add_le (z.im-(c+a).im) (-z.im)
          have he : |(c+a).im| ≤ |z.im-(c+a).im|+|z.im| := by
            have eq : z.im-(c+a).im + -z.im = -(c+a).im := by ring
            simpa only [eq,abs_neg] using sum
          linarith only [he,hi,himag,hδ]
      have had := mem_closedBall_of_mem_roots ha
      have hfSmall := hG.mono (closedBall_subset_closedBall (by norm_num : (7/4 : ℝ) ≤ 15/8))
      have hdiv := mem_roots_iff.1 ha
      have hne : G a ≠ 0 := hnz _ hw
      rw [hfSmall.divisor_apply had,(hfSmall a had).analyticOrderAt_eq_zero.mpr hne] at hdiv
      exact hdiv rfl
    have hM : 1 ≤ M := by
      dsimp [M]
      exact_mod_cast (Nat.succ_le_of_lt (majorant_pos q H))
    have hβ : 2*M ≤ (2 : ℝ)^β := by
      dsimp only [M, β]
      exact_mod_cast (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*majorant q H))
    have out := disk_margin G β γ hM hβ hG hCenter hUpper hu hClear
    simpa [β,G,hcz] using out
  · have h := DirichletRightStripMargin.half_le_norm_regularized_principal_of_two_le q hz₂
    refine _root_.le_trans ?_ h
    have hβ : 0 < β := by
      apply Nat.clog_pos (by decide)
      have hp := majorant_pos q H
      omega
    have he : 1 ≤ β*(13+11*γ) := Nat.mul_pos hβ (by omega)
    rw [one_div]
    exact (inv_le_inv₀ (show 0 < (2 : ℝ)^(β*(13+11*γ)) by positivity) (by norm_num)).2
      (by simpa only [_root_.pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)

/-- The analytic margin at any physical image of a nearby selected root. -/
theorem principal_margin (q L H : ℕ) [NeZero q] (hL : 0 < L)
    (hnz : ∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0)
    {z₀ z : ℂ} (hz₀ : InBox L H z₀)
    (hnear : ‖z-z₀‖ ≤ 15/(512*(L : ℝ))) :
    ((2 : ℝ)^nearbyExponent q L H)⁻¹ ≤ ‖LFunctionTrivChar₁ q z‖ := by
  apply principal_margin_of_clearance q L H (Nat.clog 2 (128*L)+4) hL hnz hz₀
    (δ := 1/(512*(L : ℝ)))
  · convert factor_budget L 4 hL using 2; norm_num
  · rw [half_offset L hL]
    have e : 1/(32*(L : ℝ))-1/(512*(L : ℝ)) = 15/(512*(L : ℝ)) := by
      have hLp : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp; ring
    rwa [e]

/-- The enlarged finite signed-mesh neighborhood still obtains a
quantitative value margin from the same original wider box. -/
theorem principal_mesh_margin (q L H : ℕ) [NeZero q] (hL : 0 < L)
    (hnz : ∀ z, InWiderBox L H z → LFunctionTrivChar₁ q z ≠ 0)
    {z₀ z : ℂ} (hz₀ : InBox L H z₀)
    (hnear : ‖z-z₀‖ ≤ 31/(1024*(L : ℝ))) :
    ((2 : ℝ)^meshExponent q L H)⁻¹ ≤ ‖LFunctionTrivChar₁ q z‖ := by
  apply principal_margin_of_clearance q L H (Nat.clog 2 (128*L)+5) hL hnz hz₀
    (δ := 1/(1024*(L : ℝ)))
  · convert factor_budget L 5 hL using 2; norm_num
  · rw [half_offset L hL]
    have e : 1/(32*(L : ℝ))-1/(1024*(L : ℝ)) = 31/(1024*(L : ℝ)) := by
      have hLp : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp; ring
    rwa [e]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNearbyAnalyticMargin
