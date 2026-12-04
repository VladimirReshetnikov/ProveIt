import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Counterclockwise rectangle integrals

The four signed integrals use the standard complex Cauchy–Goursat
orientation. The corner coordinates are kept explicit because the
one-sided endpoint selects both of its variable edges separately.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRectangleIntegral

open Complex MeasureTheory Set
open scoped Interval BigOperators

/-- Bottom, right, top, and left edges in counterclockwise orientation. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x+c*I)) - (∫ x : ℝ in a..b, f (x+d*I)) +
    I*(∫ y : ℝ in c..d, f (b+y*I)) - I*(∫ y : ℝ in c..d, f (a+y*I))

/-- The closed rectangle described by its four ordered edges. -/
def region (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d

/-- The four closed edges, with their endpoints included. -/
def boundary (a b c d : ℝ) : Set ℂ :=
  (Icc a b ×ℂ ({c,d} : Set ℝ)) ∪ (({a,b} : Set ℝ) ×ℂ Icc c d)

theorem boundary_subset {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    boundary a b c d ⊆ region a b c d := by
  intro z hz
  simp only [boundary, mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with ⟨hx, rfl | rfl⟩ | ⟨rfl | rfl, hy⟩ <;>
    simp_all [region, mem_reProdIm, mem_Icc]

theorem interior_of_mem_of_not_boundary {a b c d : ℝ} {z : ℂ}
    (h : z ∈ region a b c d) (h' : z ∉ boundary a b c d) :
    (a < z.re ∧ z.re < b) ∧ (c < z.im ∧ z.im < d) := by
  simp only [region, mem_reProdIm, mem_Icc] at h
  simp only [boundary, mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff] at h'
  refine ⟨⟨h.1.1.lt_of_ne ?_, h.1.2.lt_of_ne ?_⟩, ⟨h.2.1.lt_of_ne ?_, h.2.2.lt_of_ne ?_⟩⟩
  · exact fun he => h' (Or.inr ⟨Or.inl he.symm, h.2⟩)
  · exact fun he => h' (Or.inr ⟨Or.inr he, h.2⟩)
  · exact fun he => h' (Or.inl ⟨h.1, Or.inl he.symm⟩)
  · exact fun he => h' (Or.inl ⟨h.1, Or.inr he⟩)

/-- Cauchy–Goursat with the same sign convention as `rectIntegral`. -/
theorem rectIntegral_eq_zero {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (region a b c d)) : rectIntegral f a b c d = 0 := by
  simpa only [rectIntegral, smul_eq_mul] using
    integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,c⟩ ⟨b,d⟩
      (by simpa only [region, uIcc_of_le hab, uIcc_of_le hcd] using hf)

/-- The integrability data required for linearity of the rectangle integral. -/
structure EdgesIntegrable (f : ℂ → ℂ) (a b c d : ℝ) : Prop where
  bottom : IntervalIntegrable (fun x : ℝ => f (x+c*I)) volume a b
  top : IntervalIntegrable (fun x : ℝ => f (x+d*I)) volume a b
  right : IntervalIntegrable (fun y : ℝ => f (b+y*I)) volume c d
  left : IntervalIntegrable (fun y : ℝ => f (a+y*I)) volume c d

private theorem horizontal_continuous (t : ℝ) : Continuous fun x : ℝ => (x : ℂ)+t*I :=
  continuous_ofReal.add continuous_const

private theorem vertical_continuous (t : ℝ) : Continuous fun y : ℝ => (t : ℂ)+y*I :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

theorem edgesIntegrable_of_continuousOn_boundary {f : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hf : ContinuousOn f (boundary a b c d)) :
    EdgesIntegrable f a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hf.comp (horizontal_continuous c).continuousOn (fun x hx => by
      simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hx])
  · apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hf.comp (horizontal_continuous d).continuousOn (fun x hx => by
      simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hx])
  · apply ContinuousOn.intervalIntegrable_of_Icc hcd
    exact hf.comp (vertical_continuous b).continuousOn (fun y hy => by
      simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hy])
  · apply ContinuousOn.intervalIntegrable_of_Icc hcd
    exact hf.comp (vertical_continuous a).continuousOn (fun y hy => by
      simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hy])

theorem rectIntegral_congr {f g : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : EqOn f g (boundary a b c d)) : rectIntegral f a b c d = rectIntegral g a b c d := by
  have hbottom : (∫ x : ℝ in a..b, f (x+c*I)) = ∫ x : ℝ in a..b, g (x+c*I) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun x hx => h (by simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hx])
  have htop : (∫ x : ℝ in a..b, f (x+d*I)) = ∫ x : ℝ in a..b, g (x+d*I) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun x hx => h (by simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hx])
  have hright : (∫ y : ℝ in c..d, f (b+y*I)) = ∫ y : ℝ in c..d, g (b+y*I) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcd]
    exact fun y hy => h (by simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hy])
  have hleft : (∫ y : ℝ in c..d, f (a+y*I)) = ∫ y : ℝ in c..d, g (a+y*I) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcd]
    exact fun y hy => h (by simp [boundary, mem_reProdIm, add_re, mul_re, add_im, mul_im, hy])
  simp only [rectIntegral, hbottom, htop, hright, hleft]

theorem rectIntegral_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : EdgesIntegrable f a b c d) (hg : EdgesIntegrable g a b c d) :
    rectIntegral (fun z => f z + g z) a b c d =
      rectIntegral f a b c d + rectIntegral g a b c d := by
  simp only [rectIntegral, intervalIntegral.integral_add hf.bottom hg.bottom,
    intervalIntegral.integral_add hf.top hg.top, intervalIntegral.integral_add hf.right hg.right,
    intervalIntegral.integral_add hf.left hg.left]
  ring

theorem rectIntegral_const_mul (r : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun z => r*f z) a b c d = r*rectIntegral f a b c d := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

theorem rectIntegral_neg (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun z => -f z) a b c d = -rectIntegral f a b c d := by
  simp only [rectIntegral, intervalIntegral.integral_neg]
  ring

theorem rectIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {a b c d : ℝ}
    (hf : ∀ i ∈ s, EdgesIntegrable (f i) a b c d) :
    rectIntegral (fun z => ∑ i ∈ s, f i z) a b c d = ∑ i ∈ s, rectIntegral (f i) a b c d := by
  simp only [rectIntegral, intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).bottom),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).top),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).right),
    intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).left),
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- Cut vertically at `t`. The opposite traversals of the common edge cancel. -/
theorem split_re (f : ℂ → ℂ) (a b c d t : ℝ)
    (hc : Continuous fun x : ℝ => f (x+c*I)) (hd : Continuous fun x : ℝ => f (x+d*I)) :
    rectIntegral f a b c d = rectIntegral f a t c d + rectIntegral f t b c d := by
  have hbottom := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable a t) (hc.intervalIntegrable t b)
  have htop := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hd.intervalIntegrable a t) (hd.intervalIntegrable t b)
  simp only [rectIntegral]
  rw [← hbottom, ← htop]
  ring

/-- Cut horizontally at `t`. The opposite traversals of the common edge cancel. -/
theorem split_im (f : ℂ → ℂ) (a b c d t : ℝ)
    (ha : Continuous fun y : ℝ => f (a+y*I)) (hb : Continuous fun y : ℝ => f (b+y*I)) :
    rectIntegral f a b c d = rectIntegral f a b c t + rectIntegral f a b t d := by
  have hleft := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ha.intervalIntegrable c t) (ha.intervalIntegrable t d)
  have hright := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hb.intervalIntegrable c t) (hb.intervalIntegrable t d)
  simp only [rectIntegral]
  rw [← hleft, ← hright]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedRectangleIntegral
