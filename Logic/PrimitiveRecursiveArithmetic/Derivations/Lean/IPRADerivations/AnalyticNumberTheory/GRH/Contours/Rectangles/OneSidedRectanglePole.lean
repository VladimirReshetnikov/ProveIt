import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRectangleIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# A single simple pole on an ordered rectangle

The reciprocal integral reduces to the centered unit square by real
translation, scaling, and four rectangular cuts. The removable numerator
quotient reduces the weighted pole to a scalar multiple of that integral.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRectanglePole

open Complex MeasureTheory Set
open OneSidedRectangleIntegral
open scoped Interval

private theorem inv_sub_differentiableAt {p z : ℂ} (h : z ≠ p) :
    DifferentiableAt ℂ (fun w : ℂ => (w-p)⁻¹) z :=
  (differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr h)

theorem exterior_pole {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {p : ℂ}
    (hp : p ∉ region a b c d) : rectIntegral (fun z => (z-p)⁻¹) a b c d = 0 := by
  apply rectIntegral_eq_zero hab hcd
  intro z hz
  have hne : z ≠ p := fun he => hp (he ▸ hz)
  exact (inv_sub_differentiableAt hne).differentiableWithinAt

private theorem translate_sub (p : ℂ) (x y : ℝ) :
    (x : ℂ)+y*I-p = ((x-p.re : ℝ) : ℂ)+(y-p.im : ℝ)*I := by
  calc
    _ = (x : ℂ)+y*I-((p.re : ℂ)+p.im*I) := by rw [Complex.re_add_im]
    _ = _ := by push_cast; ring

/-- Real translations send the original pole to the origin and translate each integration interval. -/
theorem rectIntegral_translate_pole (p : ℂ) (a b c d : ℝ) :
    rectIntegral (fun z => (z-p)⁻¹) a b c d =
      rectIntegral (fun z => z⁻¹) (a-p.re) (b-p.re) (c-p.im) (d-p.im) := by
  have horizontal (y : ℝ) :
      (∫ x : ℝ in a..b, ((x : ℂ)+y*I-p)⁻¹) =
        ∫ x : ℝ in (a-p.re)..(b-p.re), ((x : ℂ)+(y-p.im : ℝ)*I)⁻¹ := by
    simp_rw [translate_sub]
    simpa only [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_right
        (a := a) (b := b) (f := fun x : ℝ => ((x : ℂ)+((y-p.im : ℝ) : ℂ)*I)⁻¹) (-p.re))
  have vertical (x : ℝ) :
      (∫ y : ℝ in c..d, ((x : ℂ)+y*I-p)⁻¹) =
        ∫ y : ℝ in (c-p.im)..(d-p.im), (((x-p.re : ℝ) : ℂ)+y*I)⁻¹ := by
    simp_rw [translate_sub]
    simpa only [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_right
        (a := c) (b := d) (f := fun y : ℝ => (((x-p.re : ℝ) : ℂ)+y*I)⁻¹) (-p.im))
  simp only [rectIntegral, horizontal, vertical]

private theorem inv_scale_pt (x y r : ℝ) (hr : r ≠ 0) :
    ((x : ℂ)+y*I)⁻¹ = (r : ℂ)⁻¹*(((x/r : ℝ) : ℂ)+(y/r : ℝ)*I)⁻¹ := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  have hpart : (x : ℂ)+y*I = (r : ℂ)*(((x/r : ℝ) : ℂ)+(y/r : ℝ)*I) := by
    push_cast
    field_simp
  rw [← mul_inv, ← hpart]

/-- A positive dilation of a centered reciprocal contour preserves its integral. -/
theorem rectIntegral_scale_inv (a b c d r : ℝ) (hr : r ≠ 0) :
    rectIntegral (fun z => z⁻¹) a b c d =
      rectIntegral (fun z => z⁻¹) (a/r) (b/r) (c/r) (d/r) := by
  have horizontal (y : ℝ) : (∫ x : ℝ in a..b, ((x : ℂ)+y*I)⁻¹) =
      ∫ x : ℝ in (a/r)..(b/r), ((x : ℂ)+(y/r : ℝ)*I)⁻¹ := by
    calc
      _ = ∫ x : ℝ in a..b, (r : ℂ)⁻¹*(((x/r : ℝ) : ℂ)+(y/r : ℝ)*I)⁻¹ := by
        apply intervalIntegral.integral_congr
        exact fun x _ => inv_scale_pt x y r hr
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div
          (f := fun x : ℝ => ((x : ℂ)+(y/r : ℝ)*I)⁻¹) hr, Complex.real_smul]
        rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hr), one_mul]
  have vertical (x : ℝ) : (∫ y : ℝ in c..d, ((x : ℂ)+y*I)⁻¹) =
      ∫ y : ℝ in (c/r)..(d/r), (((x/r : ℝ) : ℂ)+y*I)⁻¹ := by
    calc
      _ = ∫ y : ℝ in c..d, (r : ℂ)⁻¹*(((x/r : ℝ) : ℂ)+(y/r : ℝ)*I)⁻¹ := by
        apply intervalIntegral.integral_congr
        exact fun y _ => inv_scale_pt x y r hr
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div
          (f := fun y : ℝ => (((x/r : ℝ) : ℂ)+y*I)⁻¹) hr, Complex.real_smul]
        rw [← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr hr), one_mul]
  simp only [rectIntegral, horizontal, vertical]

private theorem horizontal_inv_continuous {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ => ((x : ℂ)+y*I)⁻¹ := by
  apply (continuous_ofReal.add continuous_const).inv₀
  intro x hh
  apply hy
  simpa [add_im, mul_im] using congrArg Complex.im hh

private theorem vertical_inv_continuous {x : ℝ} (hx : x ≠ 0) :
    Continuous fun y : ℝ => ((x : ℂ)+y*I)⁻¹ := by
  apply (continuous_const.add (continuous_ofReal.mul continuous_const)).inv₀
  intro y hh
  apply hx
  simpa [add_re, mul_re] using congrArg Complex.re hh

private theorem inv_rect_zero {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : (0 : ℂ) ∉ region a b c d) : rectIntegral (fun z => z⁻¹) a b c d = 0 := by
  simpa only [sub_zero] using exterior_pole hab hcd h

/-- The four rectangles removed in reaching a centered square have no pole. -/
theorem rectIntegral_inv_eq_unit_square {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectIntegral (fun z => z⁻¹) a b c d = rectIntegral (fun z => z⁻¹) (-1) 1 (-1) 1 := by
  let r := min (min (-a) b) (min (-c) d)/2
  have hr : 0 < r := by
    unfold r
    exact half_pos (lt_min (lt_min (neg_pos.mpr ha) hb) (lt_min (neg_pos.mpr hc) hd))
  have hrle : r ≤ min (min (-a) b) (min (-c) d) := by
    dsimp only [r] at hr ⊢
    linarith
  have h1 : a ≤ -r := by linarith [hrle.trans (min_le_left _ _) |>.trans (min_le_left _ _)]
  have h2 : r ≤ b := hrle.trans (min_le_left _ _) |>.trans (min_le_right _ _)
  have h3 : c ≤ -r := by linarith [hrle.trans (min_le_right _ _) |>.trans (min_le_left _ _)]
  have h4 : r ≤ d := hrle.trans (min_le_right _ _) |>.trans (min_le_right _ _)
  have hm : -r ≤ r := by linarith
  have hleft : rectIntegral (fun z => z⁻¹) a (-r) c d = 0 := by
    apply inv_rect_zero h1 (hc.le.trans hd.le)
    intro h
    simp only [region,mem_reProdIm,mem_Icc,zero_re,zero_im] at h
    linarith [h.1.2]
  have hright : rectIntegral (fun z => z⁻¹) r b c d = 0 := by
    apply inv_rect_zero h2 (hc.le.trans hd.le)
    intro h
    simp only [region,mem_reProdIm,mem_Icc,zero_re,zero_im] at h
    linarith [h.1.1]
  have hbot : rectIntegral (fun z => z⁻¹) (-r) r c (-r) = 0 := by
    apply inv_rect_zero hm h3
    intro h
    simp only [region,mem_reProdIm,mem_Icc,zero_re,zero_im] at h
    linarith [h.2.2]
  have htop : rectIntegral (fun z => z⁻¹) (-r) r r d = 0 := by
    apply inv_rect_zero hm h4
    intro h
    simp only [region,mem_reProdIm,mem_Icc,zero_re,zero_im] at h
    linarith [h.2.1]
  rw [split_re _ _ _ _ _ (-r) (horizontal_inv_continuous hc.ne) (horizontal_inv_continuous hd.ne'),
    split_re _ (-r) b c d r (horizontal_inv_continuous hc.ne) (horizontal_inv_continuous hd.ne'),
    hleft, hright, zero_add, add_zero,
    split_im _ _ _ _ _ (-r) (vertical_inv_continuous (neg_ne_zero.mpr hr.ne')) (vertical_inv_continuous hr.ne'),
    split_im _ (-r) r (-r) d r (vertical_inv_continuous (neg_ne_zero.mpr hr.ne')) (vertical_inv_continuous hr.ne'),
    hbot, htop, zero_add, add_zero, rectIntegral_scale_inv _ _ _ _ r hr.ne']
  simp [hr.ne']

/-- The reciprocal about any strictly interior pole has the same oriented integral as the unit square. -/
theorem interior_pole_eq_unit_square {a b c d : ℝ} {p : ℂ}
    (h : (a < p.re ∧ p.re < b) ∧ (c < p.im ∧ p.im < d)) :
    rectIntegral (fun z => (z-p)⁻¹) a b c d = rectIntegral (fun z => z⁻¹) (-1) 1 (-1) 1 := by
  rw [rectIntegral_translate_pole]
  exact rectIntegral_inv_eq_unit_square (sub_neg.mpr h.1.1) (sub_pos.mpr h.1.2)
    (sub_neg.mpr h.2.1) (sub_pos.mpr h.2.2)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRectanglePole
