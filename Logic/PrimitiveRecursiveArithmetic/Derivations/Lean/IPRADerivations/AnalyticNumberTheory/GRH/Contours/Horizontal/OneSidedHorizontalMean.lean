import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedLocalMajorant

/-!
# The horizontal mean in the one-sided contour argument

Interchange the two real coordinates on each original horizontal end strip.
The truncated-pole area estimate now applies on the rectangle of area
(7/4), yielding the one-side bound of (1800d).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalMean

open MeasureTheory Metric Set OneSidedPoleAverage OneSidedLocalMajorant OneSidedRemainder
open OneSidedSplitPolynomial
open scoped ENNReal Interval BigOperators

/-- The original horizontal end strip of width (7/4) and height one. -/
def strip (u : ℝ) : Set ℂ := Complex.reProdIm (Icc (1/4) 2) (Icc u (u+1))

private theorem strip_volume (u : ℝ) :
    (volume : Measure ℂ) (strip u) = ENNReal.ofReal (7/4) := by
  let A := Icc (1/4 : ℝ) 2
  let B := Icc u (u+1)
  change (volume : Measure ℂ) (Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B)) = _
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Real.volume_Icc,add_sub_cancel_left]
  norm_num

private theorem pole_strip_le (u : ℝ) (a : ℂ) {η : ℝ} (hη : 0 < η) :
    ∫ z in strip u, truncatedPole a η z ≤ 6 := by
  have hfin : (volume : Measure ℂ) (strip u) ≠ ∞ := by rw [strip_volume]; simp
  refine (integral_truncatedPole_le (strip u) hfin a hη).trans ?_
  rw [measureReal_def,strip_volume,ENNReal.toReal_ofReal (by norm_num)]
  have hb : Real.sqrt (7/4 : ℝ) ≤ 3/2 :=
    Real.sqrt_le_iff.2 (by norm_num)
  linarith

theorem majorant_area_mean {ι : Type*} (s : Finset ι) (α : ι → ℂ) (u : ℝ)
    {d η : ℝ} (hd : 1 ≤ d) (hη : 0 < η) (hroots : (s.card : ℝ) ≤ 45*d) :
    (∫ z in strip u, leftMajorant s α d η z) < 1800*d := by
  let E := strip u
  have hvol : (volume : Measure ℂ).real E = 7/4 := by
    rw [measureReal_def,strip_volume,ENNReal.toReal_ofReal (by norm_num)]
  have hfin : (volume : Measure ℂ) E ≠ ∞ := by rw [strip_volume]; simp
  have hs (i : ι) : IntegrableOn (truncatedPole (α i) η) E :=
    truncatedPole_integrableOn E hfin (α i) hη
  have hconst : IntegrableOn (fun _ : ℂ => 850*d+2) E := integrableOn_const hfin
  have hsum : IntegrableOn (fun z => ∑ i ∈ s, truncatedPole (α i) η z) E :=
    integrable_finsetSum s (fun i _ => hs i)
  change (∫ z in E, (850*d+2)+∑ i ∈ s, truncatedPole (α i) η z) < _
  rw [integral_add hconst hsum, integral_finsetSum s (fun i _ => hs i), setIntegral_const, hvol, smul_eq_mul]
  have htotal : (∑ i ∈ s, ∫ z in E, truncatedPole (α i) η z) ≤ (s.card : ℝ)*6 := by
    calc
      _ ≤ ∑ _i ∈ s, (6 : ℝ) := Finset.sum_le_sum fun i _ => pole_strip_le u (α i) hη
      _ = _ := by simp [nsmul_eq_mul]
  linarith

theorem continuous_majorant {ι : Type*} (s : Finset ι) (α : ι → ℂ) (d : ℝ)
    {η : ℝ} (hη : 0 < η) : Continuous (leftMajorant s α d η) := by
  refine continuous_const.add (continuous_finsetSum s fun i _ => ?_)
  unfold truncatedPole
  exact ((continuous_id.sub continuous_const).norm.max continuous_const).inv₀
    (fun z => (hη.trans_le (le_max_right ‖z-α i‖ η)).ne')

/-- Integrated bounded cost along the horizontal segment. -/
noncomputable def horizontalCost {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (d η t : ℝ) : ℝ := ∫ x : ℝ in (1/4)..2, leftMajorant s α d η ⟨x,t⟩

theorem horizontalCost_nonneg {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    {d η : ℝ} (hd : 0 ≤ d) (t : ℝ) : 0 ≤ horizontalCost s α d η t := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x _
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => truncatedPole_nonneg _ _ _)

/-- Integrate first in the real coordinate, as required by the horizontal
selection. The unit height needs no normalization factor. -/
theorem horizontal_mean {ι : Type*} (s : Finset ι) (α : ι → ℂ) (u : ℝ)
    {d η : ℝ} (hd : 1 ≤ d) (hη : 0 < η) (hroots : (s.card : ℝ) ≤ 45*d) :
    (∫ t : ℝ in u..(u+1), horizontalCost s α d η t) < 1800*d := by
  let F := leftMajorant s α d η
  let A := Icc (1/4 : ℝ) 2
  let B := Icc u (u+1)
  let e := Complex.measurableEquivRealProd
  let f : ℝ × ℝ → ℝ := fun p => F (e.symm p)
  have he : Continuous e.symm := Complex.equivRealProdCLM.symm.continuous
  have hf : Continuous f := (continuous_majorant s α d hη).comp he
  have hfi : IntegrableOn (fun p : ℝ × ℝ => f p.swap) (B ×ˢ A) (volume : Measure (ℝ × ℝ)) :=
    (hf.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have ht : (∫ z in strip u, F z) = ∫ p in A ×ˢ B, f p := by
    have eqSet : Complex.measurableEquivRealProd ⁻¹' (A ×ˢ B) = strip u := rfl
    rw [← eqSet]
    simpa only [Function.comp_apply, f, e, MeasurableEquiv.symm_apply_apply] using
      Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding f (A ×ˢ B)
  have horder : (∫ z in strip u, F z) = ∫ t in B, ∫ x in A, F ⟨x,t⟩ := by
    rw [ht, Measure.volume_eq_prod, ← setIntegral_prod_swap A B f]
    rw [Measure.volume_eq_prod] at hfi
    exact setIntegral_prod _ hfi
  unfold horizontalCost
  rw [intervalIntegral.integral_of_le (show u ≤ u+1 by linarith)]
  simp_rw [intervalIntegral.integral_of_le (show (1/4 : ℝ) ≤ 2 by norm_num), ← integral_Icc_eq_integral_Ioc]
  change (∫ t in B, ∫ x in A, F ⟨x,t⟩) < _
  rw [← horder]
  exact majorant_area_mean s α u hd hη hroots

theorem phi_bounded_by_horizontal_majorant {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading δ c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R η : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32), ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    {z : ℂ} (hz : ‖z-c‖ ≤ 233/128) (hzTop : 1 ≤ |z.im|)
    (hδ : ‖δ‖ ≤ 1) (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |z.im-(α i).im|) :
    ‖phi s α leading δ z‖ ≤ leftMajorant picked α (Real.log (1600*(q : ℝ)*(j+8)^2)) η z := by
  have hd (i : ι) (hi : i ∈ s) : η ≤ ‖z-α i‖ := by
    refine (hsep i hi).trans ?_
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-α i)
  have hno (i : ι) (hi : i ∈ s) : z ≠ α i :=
    sub_ne_zero.1 (norm_pos_iff.1 (hη.trans_le (hd i hi)))
  have hP := split_logDeriv_850 s picked α leading c q j hq hRlo hRhi hsub hinside houtside hbound hcenter hz hno
  have hone : (1 : ℝ) ≤ ‖z-1‖ := by
    refine hzTop.trans ?_
    simpa only [Complex.sub_im,Complex.one_im,sub_zero] using Complex.abs_im_le_norm (z-1)
  have hreg : ‖δ/(z-1)‖ ≤ 2 := by
    rw [norm_div]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  have hsum :
      (∑ i ∈ picked, truncatedPole (α i) η z) = ∑ i ∈ picked, ‖z-α i‖⁻¹ := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [truncatedPole,max_eq_left (hd i (hsub hi))]
  have hPhi := norm_add_le (-logDeriv (fun w => (splitPolynomial s α leading).eval w) z) (δ/(z-1))
  rw [norm_neg] at hPhi
  unfold phi leftMajorant
  rw [hsum]
  linarith

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalMean
