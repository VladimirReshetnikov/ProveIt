import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Landen

private lemma lower {K I : Type*} [NormedField K] [IsUltrametricDist K] [Finite I]
    (f : I → I) {x : I → K} {c : K} (hc : ‖c‖ ≤ 1)
    (hx : ∀ i, x i ≠ 0)
    (step : ∀ i, x (f i)^2 = c * x i * (x i - 1) * (1 - x (f i)))
    (i : I) : ‖c‖ ≤ ‖x i‖ := by
  by_contra! h
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image {j | ‖x j‖ < ‖c‖}
    (fun j ↦ ‖x j‖) (Set.toFinite _) ⟨i, h⟩
  change ‖x j‖ < ‖c‖ at hj
  have one_sub (u : K) (hu : ‖u‖ < 1) : ‖1 - u‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by simpa using hu.ne'), norm_one, norm_neg, max_eq_left hu.le]
  have eq := congrArg norm (step j)
  simp only [norm_pow, norm_mul, norm_sub_rev (x j) 1, one_sub _ (hj.trans_le hc), mul_one] at eq
  have hy : ‖x (f j)‖ < 1 := by
    by_contra! hlarge
    have bound : ‖1 - x (f j)‖ ≤ ‖x (f j)‖ := by
      simpa [sub_eq_add_neg, max_eq_right hlarge] using
        (IsUltrametricDist.norm_add_le_max (1 : K) (-(x (f j))))
    have hlt : ‖c‖ * ‖x j‖ < 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt (hj.trans_le hc)
    nlinarith [mul_le_mul_of_nonneg_left bound (mul_nonneg (norm_nonneg c) (norm_nonneg (x j))),
      mul_lt_mul_of_pos_right hlt ((by norm_num : (0:ℝ)<1).trans_le hlarge),
      mul_nonneg (sub_nonneg.mpr hlarge) (norm_nonneg (x (f j)))]
  rw [one_sub _ hy, mul_one] at eq
  have hpos := norm_pos_iff.mpr (hx j)
  have hcy : ‖x (f j)‖ < ‖c‖ := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hj) (hpos.trans hj), pow_le_pow_left₀ (norm_nonneg _) hn 2]
  have hm := hmax (f j) hcy
  change ‖x (f j)‖ ≤ ‖x j‖ at hm
  nlinarith [mul_pos (sub_pos.mpr hj) hpos,
    pow_le_pow_left₀ (norm_nonneg _) hm 2]

/-- The discriminant of a finite Landen orbit is a unit in every ultrametric norm. -/
theorem norm_disc {K I : Type*} [NormedField K] [IsUltrametricDist K] [Fintype I]
    (f : Equiv.Perm I) {x : I → K} {c : K} (hc : ‖c‖ ≤ 1) (hc0 : c ≠ 0)
    (h0 : ∀ i, x i ≠ 0) (h1 : ∀ i, x i ≠ 1)
    (step : ∀ i, x (f i)^2 = c * x i * (x i - 1) * (1 - x (f i)))
    (i : I) : ‖c * (x i - 1)^2 / x i‖ = 1 := by
  have lo := lower f hc h0 step
  have hi := lower (x := fun j ↦ (x j)⁻¹) f.symm hc
    (fun j ↦ inv_ne_zero (h0 j)) (fun j ↦ by
      have h := step (f.symm j)
      rw [f.apply_symm_apply] at h
      field_simp [h0] at ⊢
      linear_combination h)
  have le_one (j) : ‖c‖ * ‖x j - 1‖ ^ 2 ≤ ‖x j‖ := by
    have b : ‖x j - 1‖ ≤ max ‖x j‖ 1 := by
      simpa [sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max (x j) (-(1 : K)))
    rcases le_total ‖x j‖ 1 with h | h
    · rw [max_eq_right h] at b
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) b)).trans (lo j)
    · rw [max_eq_left h] at b
      have hhi := hi j
      rw [norm_inv, inv_eq_one_div, le_div_iff₀ (norm_pos_iff.mpr (h0 j))] at hhi
      calc ‖c‖ * ‖x j - 1‖ ^ 2 ≤ ‖c‖ * ‖x j‖ ^ 2 :=
             mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) (norm_nonneg _)
        _ ≤ ‖x j‖ := by nlinarith [mul_le_mul_of_nonneg_right hhi (norm_nonneg (x j))]
  let H (j : I) := ‖x j‖ ^ 2 / ‖x j - 1‖
  have Hpos (j) : 0 < H j := div_pos (pow_pos (norm_pos_iff.mpr (h0 j)) _)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (h1 j)))
  have rel (j) : H (f j) = H j * (‖c‖ * ‖x j - 1‖ ^ 2 / ‖x j‖) := by
    have e := congrArg norm (step j)
    simp only [norm_pow, norm_mul, norm_sub_rev (1:K) (x (f j))] at e
    dsimp [H]
    rw [e]
    field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h1 _)), norm_ne_zero_iff.mpr (h0 _)]
  have Hle (j) : H (f j) ≤ H j := by
    rw [rel]
    exact mul_le_of_le_one_right (Hpos j).le ((div_le_one (norm_pos_iff.mpr (h0 j))).mpr (le_one j))
  have Heq : H (f i) = H i := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ Hle j)).mp
    (Equiv.sum_comp f H) i (Finset.mem_univ i)
  rw [rel] at Heq
  simpa [norm_div, norm_mul, norm_pow] using (mul_eq_left₀ (Hpos i).ne').mp Heq
#print axioms norm_disc
end Landen
