import Lib.Analytic.LaplaceMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A favorable cutoff from Laplace moments

If the Laplace transform continues holomorphically through zero, its fixed-order derivatives
remain bounded as the rate tends to zero. Rescale the corresponding moment to a Gamma kernel.
One integrable polynomial times the exponential bounds both tails outside the cutoff window, uniformly for
polynomially growing linear combinations of the original remainders.
-/

noncomputable section
open Complex Filter MeasureTheory Nat Real Topology Set
namespace New

/-- The Laplace transform agrees with a holomorphic germ from the right. -/
def HasAnalyticLaplaceGerm (f : ℝ → ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z : ℂ in 𝓝 0, 0 < z.re →
    H z = ∫ v : ℝ in Ioi 0, (f v : ℂ) * cexp (-z * v)

private def gammaKernel (n : ℕ) (u : ℝ) : ℝ := u ^ n * rexp (-u)

private lemma gammaKernel_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gammaKernel n u :=
  mul_nonneg (pow_nonneg hu _) (exp_nonneg _)

private lemma eventually_small_gammaMean {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f)
    (hg : ∀ u ≥ 0, |f u| ≤ C * (1 + u)) (hs : HasAnalyticLaplaceGerm f) (n : ℕ) :
    ∃ B > (0 : ℝ), ∀ᶠ t : ℝ in 𝓝 0, 0 < t →
      |∫ u : ℝ in Ioi 0, f (t⁻¹ * u) * gammaKernel n u| ≤ B * t ^ (n + 1) := by
  obtain ⟨H, hH, hEq⟩ := hs
  have hcont : ContinuousAt (iteratedDeriv n H) 0 := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((ContinuousMultilinearMap.piFieldEquiv ℂ (Fin n) ℂ).symm.continuous.continuousAt).comp
      (hH.contDiffAt.continuousAt_iteratedFDeriv (n := n) (k := n) le_rfl)
  have hNear := hEq.eventually_nhds
  have hBound := hcont.tendsto.norm.eventually_le_const (lt_add_one ‖iteratedDeriv n H 0‖)
  refine ⟨‖iteratedDeriv n H 0‖ + 1, by positivity, ?_⟩
  have hCast : Tendsto ((↑) : ℝ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_ofReal.continuousAt (x := 0)).tendsto
  filter_upwards [hCast.eventually hNear, hCast.eventually hBound] with t hNear hBound ht
  let G (z : ℂ) := ∫ v : ℝ in Ioi 0, (f v : ℂ) * cexp (-z * v)
  have hGN : H =ᶠ[𝓝 (t : ℂ)] G := by
    filter_upwards [hNear, (isOpen_laplace_right 0).mem_nhds
      (show (t : ℂ) ∈ {z : ℂ | 0 < z.re} by simpa using ht)] with z hz hpos
    exact hz hpos
  have hs := (iteratedDeriv_laplace hf hg (Φ := G) (fun _ _ ↦ rfl) n (t : ℂ) (by simpa)).2
  rw [← hGN.iteratedDeriv_eq n] at hs
  have hscale := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ f v * gammaKernel n (t * v)) 0 (inv_pos.2 ht)
  simp only [mul_zero, inv_inv, smul_eq_mul, mul_inv_cancel_left₀ ht.ne'] at hscale
  have hmul : ((∫ v : ℝ in Ioi 0, f v * gammaKernel n (t * v) : ℝ) : ℂ) =
      ((-t : ℝ) ^ n : ℂ) * iteratedDeriv n H (t : ℂ) := by
    rw [hs, ← integral_const_mul, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    simp [gammaKernel, Complex.ofReal_exp, mul_pow]
    ring_nf
    simp [Nat.mul_comm n 2, pow_mul]
  have ha := congrArg norm hmul
  simp only [norm_mul, norm_real, norm_pow, Real.norm_eq_abs, abs_neg, abs_of_pos ht] at ha
  rw [hscale, abs_mul, abs_of_pos ht, ha]
  calc _ ≤ t * (t ^ n * (‖iteratedDeriv n H 0‖ + 1)) := by gcongr
       _ = _ := by ring

private lemma integrable_gamma_nat (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * rexp (-u)) (Set.Ioi 0) := by
  simpa using (integrableOn_rpow_mul_exp_neg_rpow (s := (n : ℝ)) (by linarith [n.cast_nonneg (α := ℝ)]) one_pos)

private def gammaTail (n : ℕ) (u : ℝ) : ℝ := (1 + u) * (1 + u ^ (n+n)) * rexp (-u)

private lemma integrableOn_gammaTail (n : ℕ) : IntegrableOn (gammaTail n) (Set.Ioi 0) := by
  convert ((integrable_gamma_nat 0).add (integrable_gamma_nat 1)).add
    ((integrable_gamma_nat (n+n)).add (integrable_gamma_nat (n+n+1))) using 1
  ext u
  simp only [gammaTail, Pi.add_apply, pow_zero, one_mul, pow_succ (n := n+n), pow_one]
  ring

private lemma gammaKernel_central_mass_pos (n : ℕ) : 0 < ∫ u in Set.Icc (1 : ℝ) 2, gammaKernel n u := by
  have hct : Continuous (gammaKernel n) := by fun_prop [gammaKernel]
  have hpos (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) : 0 < gammaKernel n u :=
    mul_pos (pow_pos (by linarith [hu.1] : 0 < u) _) (exp_pos _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Icc (fun u hu ↦ (hpos u hu).le))
    (hct.continuousOn.integrableOn_Icc)]
  have heq : Function.support (gammaKernel n) ∩ Set.Icc (1 : ℝ) 2 = Set.Icc 1 2 :=
    inter_eq_right.2 (fun u hu ↦ (hpos u hu).ne')
  simp [heq]

/-- A single weighted moment controls both tails left outside the interval. -/
private lemma exists_favorable_gamma_window {f : ℝ → ℝ} {a C e : ℝ} (n : ℕ) (ha : 2 ≤ a)
    (hC : 0 ≤ C) (he : 0 ≤ e) (hg : ∀ v ≥ 0, |f v| ≤ C * (1 + v))
    (hint : IntegrableOn (fun u : ℝ ↦ f (a ^ 3 * u) * gammaKernel n u) (Set.Ioi 0))
    (hmean : |∫ u : ℝ in Set.Ioi 0, f (a ^ 3 * u) * gammaKernel n u| + C * a ^ 3 / a ^ n * (∫ u in Set.Ioi 0, gammaTail n u) <
      e * (∫ u in Set.Icc (1 : ℝ) 2, gammaKernel n u)) :
    ∃ v ∈ Set.Icc (a ^ 2) (a ^ 4), f v ≤ e := by
  have ha₁ : 1 ≤ a := by linarith
  have hap : 0 < a := by linarith
  have ha₃ : 1 ≤ a ^ 3 := one_le_pow₀ ha₁
  have hp : 0 ≤ C * a ^ 3 / a ^ n := by positivity
  by_contra! h
  let I := Set.Icc (1 : ℝ) 2
  have hbase : I ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ zero_lt_one.trans_le hx.1
  have haI : Set.MapsTo (fun u : ℝ ↦ a ^ 3 * u) (Set.Icc a⁻¹ a) (Set.Icc (a ^ 2) (a ^ 4)) := by
    rintro u ⟨h₁, h₂⟩
    constructor
    · calc a ^ 2 = a ^ 3 * a⁻¹ := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
    · simpa [pow_succ] using mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a ^ 3 by positivity)
  have hpoint (u : ℝ) (hu : 0 < u) : e * I.indicator (gammaKernel n) u ≤
      f (a ^ 3 * u) * gammaKernel n u + C * a ^ 3 / a ^ n * gammaTail n u := by
    have hK := gammaKernel_nonneg n hu.le
    have hM : 0 ≤ gammaTail n u := by unfold gammaTail; positivity
    by_cases hw : u ∈ Set.Icc a⁻¹ a
    · have hy := (h (a ^ 3 * u) (haI hw)).le
      have hfj := mul_le_mul_of_nonneg_right hy hK
      by_cases hi : u ∈ I
      · rw [Set.indicator_of_mem hi]; linarith [mul_nonneg hp hM]
      · rw [Set.indicator_of_notMem hi, mul_zero]; linarith [mul_nonneg hp hM, mul_nonneg he hK]
    · have hI : u ∉ I := by
        intro hi
        exact hw ⟨(inv_le_one_of_one_le₀ ha₁).trans hi.1, hi.2.trans ha⟩
      have hs : a ^ n * u ^ n ≤ 1 + u ^ (n+n) := by
        rcases (not_and_or.mp hw) with hlo | hhi
        · have hmul : a * u ≤ 1 := by
            exact (mul_le_mul_of_nonneg_left (le_of_not_ge hlo) hap.le).trans_eq (mul_inv_cancel₀ hap.ne')
          rw [← mul_pow]
          exact (pow_le_one₀ (by positivity) hmul).trans (le_add_of_nonneg_right (by positivity))
        · rw [pow_add]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hap.le (le_of_not_ge hhi) n)
            (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
      have htail : C * (1 + a ^ 3 * u) * gammaKernel n u ≤ C * a ^ 3 / a ^ n * gammaTail n u := by
        unfold gammaKernel gammaTail
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hap _)]
        have hu₃ : 1 + a ^ 3 * u ≤ a ^ 3 * (1 + u) := by linarith
        calc _ ≤ C * (a ^ 3 * (1 + u)) * (u ^ n * rexp (-u)) * a ^ n := by gcongr
             _ = C * a ^ 3 * ((1 + u) * (a ^ n * u ^ n) * rexp (-u)) := by ring
             _ ≤ _ := by gcongr
      have hf := (abs_le.1 (hg (a ^ 3 * u) (by positivity))).1
      rw [Set.indicator_of_notMem hI, mul_zero]
      linarith only [mul_le_mul_of_nonneg_right hf hK, htail]
  have hct : Continuous (gammaKernel n) := by fun_prop [gammaKernel]
  have hiK : IntegrableOn (I.indicator (gammaKernel n)) (Set.Ioi 0) := by
    apply Integrable.integrableOn
    exact (integrable_indicator_iff measurableSet_Icc).2 hct.continuousOn.integrableOn_Icc
  have hmono := integral_mono_ae (hiK.const_mul e) (hint.add ((integrableOn_gammaTail n).const_mul _))
    (ae_restrict_of_forall_mem measurableSet_Ioi hpoint)
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2 hbase, integral_add hint
    ((integrableOn_gammaTail n).const_mul _), integral_const_mul] at hmono
  linarith [le_abs_self (∫ u : ℝ in Set.Ioi 0, f (a ^ 3 * u) * gammaKernel n u)]

private lemma integrableOn_scaled_gammaKernel {f : ℝ → ℝ} {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hf : Measurable f) (hg : ∀ v ≥ 0, |f v| ≤ C * (1 + v)) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ f (a ^ 3 * u) * gammaKernel n u) (Set.Ioi 0) := by
  have ha₃ := one_le_pow₀ (n := 3) ha
  refine (((integrable_gamma_nat n).add (integrable_gamma_nat (n+1))).const_mul (C * a ^ 3)).mono'
    (by fun_prop [gammaKernel]) (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaKernel_nonneg n hu.le)]
  calc _ ≤ (C * (1 + a ^ 3 * u)) * gammaKernel n u :=
         mul_le_mul_of_nonneg_right (hg _ (by positivity)) (gammaKernel_nonneg n hu.le)
       _ ≤ (C * (a ^ 3 * (1 + u))) * gammaKernel n u := by
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hC)
           (gammaKernel_nonneg n hu.le)
       _ = _ := by simp only [Pi.add_apply, gammaKernel, pow_succ]; ring

/-- Two signed remainders with analytic Laplace samples have a favorable common cutoff at every
sufficiently large scale. The scale threshold is uniform for every coefficient up to `a ^ 12`. -/
lemma eventually_exists_signed_gammaWindow {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ v ≥ 0, |f v| ≤ C * (1 + v))
    (hgg : ∀ v ≥ 0, |g v| ≤ C * (1 + v)) (hsf : HasAnalyticLaplaceGerm f) (hsg : HasAnalyticLaplaceGerm g)
    (b : ℕ) : ∀ᶠ a : ℝ in atTop, ∀ c, 0 ≤ c → c ≤ a ^ 12 →
      ∃ v ∈ Set.Icc (a ^ 2) (a ^ 4), f v - c * g v ≤ 1 / a ^ b := by
  let n := b + 16
  let J := ∫ u in Set.Ioi 0, gammaTail n u
  let m := ∫ u in Set.Icc (1 : ℝ) 2, gammaKernel n u
  have hm : 0 < m := gammaKernel_central_mass_pos n
  obtain ⟨Bf, hBf, hF⟩ := eventually_small_gammaMean hf hfg hsf n
  obtain ⟨Bg, hBg, hG⟩ := eventually_small_gammaMean hg hgg hsg n
  let K := Bf + Bg + 2 * C * |J|
  have ht : Tendsto (fun a : ℝ ↦ (a ^ 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))
  filter_upwards [ht.eventually hF, ht.eventually hG, eventually_ge_atTop (2 : ℝ),
    eventually_gt_atTop (K / m)] with a hF hG ha hK c hc hca
  have ha₁ : 1 ≤ a := by linarith
  have hap : 0 < a := by linarith
  have ha₁₂ := one_le_pow₀ (n := 12) ha₁
  have hBt (B : ℝ) (hB : 0 ≤ B) : B * ((a ^ 3)⁻¹) ^ (n + 1) ≤ B / a ^ n := by
    rw [inv_pow, ← pow_mul, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ ha₁ (by omega))
  specialize hF (by positivity)
  specialize hG (by positivity)
  simp only [inv_inv] at hF hG
  have iF := integrableOn_scaled_gammaKernel ha₁ hC hf hfg n
  have iG := integrableOn_scaled_gammaKernel ha₁ hC hg hgg n
  have isub : IntegrableOn (fun u : ℝ ↦ (f (a ^ 3 * u) - c * g (a ^ 3 * u)) * gammaKernel n u) (Set.Ioi 0) := by
    have hI : IntegrableOn (fun u ↦ f (a ^ 3 * u) * gammaKernel n u - c * (g (a ^ 3 * u) * gammaKernel n u)) (Set.Ioi 0) :=
      iF.sub (iG.const_mul c)
    simpa only [sub_mul, mul_assoc] using hI
  have hmean : |∫ u in Set.Ioi 0, (f (a ^ 3 * u) - c * g (a ^ 3 * u)) * gammaKernel n u| ≤
      (Bf + Bg) * a ^ 15 / a ^ n := by
    simp only [sub_mul, mul_assoc, integral_sub iF (iG.const_mul c), integral_const_mul]
    calc _ ≤ |∫ u in Set.Ioi 0, f (a ^ 3 * u) * gammaKernel n u| + c * |∫ u in Set.Ioi 0, g (a ^ 3 * u) * gammaKernel n u| := by
           grw [abs_sub, abs_mul, abs_of_nonneg hc]
         _ ≤ Bf / a ^ n + a ^ 12 * (Bg / a ^ n) := by
           gcongr
           · exact hF.trans (hBt Bf hBf.le)
           · exact hG.trans (hBt Bg hBg.le)
         _ ≤ (Bf + Bg) * a ^ 12 / a ^ n := by
           rw [← mul_div_assoc, ← add_div]
           gcongr
           nlinarith [mul_nonneg hBf.le (sub_nonneg.2 ha₁₂)]
         _ ≤ _ := by gcongr; norm_num
  have hcoef : C * (1 + c) * a ^ 3 ≤ 2 * C * a ^ 15 := by
    calc C * (1 + c) * a ^ 3 ≤ C * (a ^ 12 + a ^ 12) * a ^ 3 := by gcongr
         _ = _ := by ring
  refine exists_favorable_gamma_window n ha (C := C * (1 + c)) (by positivity) (by positivity) ?_ isub ?_
  · intro v hv
    calc |f v - c * g v| ≤ |f v| + c * |g v| := by grw [abs_sub, abs_mul, abs_of_nonneg hc]
         _ ≤ C * (1 + v) + c * (C * (1 + v)) := by grw [hfg v hv, hgg v hv]
         _ = _ := by ring
  · calc
      _ ≤ (Bf + Bg) * a ^ 15 / a ^ n + (2 * C * a ^ 15) / a ^ n * |J| := by
        apply add_le_add hmean
        calc _ ≤ (C * (1 + c) * a ^ 3) / a ^ n * |J| :=
               mul_le_mul_of_nonneg_left (le_abs_self J) (by positivity)
             _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef (by positivity)) (abs_nonneg _)
      _ = K / a ^ (b + 1) := by
        rw [show n = b + 1 + 15 by dsimp [n], pow_add a (b + 1) 15]
        dsimp [K]; field_simp
      _ = (K / a) / a ^ b := by rw [pow_succ]; ring
      _ < m / a ^ b := by
        have hKm : K < m * a := ((div_lt_iff₀ hm).1 hK).trans_eq (mul_comm a m)
        exact div_lt_div_of_pos_right ((div_lt_iff₀ hap).2 hKm) (by positivity)
      _ = _ := by ring

end New
