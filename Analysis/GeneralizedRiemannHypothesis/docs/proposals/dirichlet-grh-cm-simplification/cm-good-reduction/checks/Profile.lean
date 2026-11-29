import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.Linarith

namespace LandenProfile

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private lemma sub_one_small {w : K} (h : ‖w‖ < 1) : ‖w - 1‖ = 1 := by
  simpa [sub_eq_add_neg, max_eq_right h.le] using
    (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (show ‖w‖ ≠ ‖-(1 : K)‖ by simpa using h.ne))

private lemma sub_one_large {w : K} (h : 1 < ‖w‖) : ‖w - 1‖ = ‖w‖ := by
  simpa [sub_eq_add_neg, max_eq_left h.le] using
    (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (show ‖w‖ ≠ ‖-(1 : K)‖ by simpa using h.ne'))

/-- Over a place dividing the parameter, a unit discriminant leaves two radii. -/
theorem radii {c w : K} (hc : ‖c‖ < 1) (h : ‖c * (w - 1)^2 / w‖ = 1) :
    ‖w‖ = ‖c‖ ∨ ‖w‖ = ‖c‖⁻¹ := by
  have hw : w ≠ 0 := by rintro rfl; simp at h
  rw [norm_div, norm_mul, norm_pow, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hw)] at h
  rcases lt_trichotomy ‖w‖ 1 with hs | he | hl
  · left; simpa [sub_one_small hs] using h.symm
  · have hb : ‖w - 1‖ ≤ 1 := by
      simpa [sub_eq_add_neg, he] using IsUltrametricDist.norm_add_le_max w (-(1 : K))
    have bound := mul_le_of_le_one_right (norm_nonneg c) (pow_le_one₀ (norm_nonneg _) hb (n := 2))
    rw [h, he] at bound
    exact (hc.not_ge bound).elim
  · right
    rw [sub_one_large hl] at h
    apply (eq_inv_of_mul_eq_one_right ?_)
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hw)
    simpa [pow_two, mul_assoc] using h

/-- The two allowed radii cannot be interchanged by a Landen edge whose
two endpoint discriminants are units. -/
theorem radius_preserved {c w v : K} (hc : ‖c‖ < 1) (hc0 : c ≠ 0)
    (hw : ‖c * (w - 1)^2 / w‖ = 1) (hv : ‖c * (v - 1)^2 / v‖ = 1)
    (edge : v^2 = c * w * (w - 1) * (1-v)) : ‖w‖ = ‖v‖ := by
  have hcpos := norm_pos_iff.mpr hc0
  have hc_inv : 1 < ‖c‖⁻¹ := (one_lt_inv₀ hcpos).2 hc
  have e := congrArg norm edge
  simp only [norm_pow, norm_mul, norm_sub_rev (1:K) v] at e
  obtain sw | lw := radii hc hw <;> obtain sv | lv := radii hc hv
  · exact sw.trans sv.symm
  · rw [sub_one_small (sw.trans_lt hc), sub_one_large (hc_inv.trans_eq lv.symm), sw, mul_one] at e
    have vl := hc_inv.trans_eq lv.symm
    have vv : ‖c‖ * ‖c‖ < 1 := (mul_le_of_le_one_left hcpos.le hc.le).trans_lt hc
    nlinarith [mul_lt_mul_of_pos_right vv (zero_lt_one.trans vl),
      mul_nonneg (sub_nonneg.mpr vl.le) (norm_nonneg v)]
  · rw [sub_one_large (hc_inv.trans_eq lw.symm), sub_one_small (sv.trans_lt hc), lw,
      mul_inv_cancel₀ hcpos.ne', one_mul, mul_one] at e
    have small := sv.trans_lt hc
    exact False.elim <| (pow_le_one₀ (norm_nonneg v) small.le).not_gt (e.trans_gt hc_inv)
  · exact lw.trans lv.symm

#print axioms radii
#print axioms radius_preserved
end LandenProfile
