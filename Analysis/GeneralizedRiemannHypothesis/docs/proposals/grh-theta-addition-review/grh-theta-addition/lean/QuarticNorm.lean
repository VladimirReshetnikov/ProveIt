import Quartic
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Quartic
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- On a unit affine chart, the coefficients of the Bézout identity lie in the unit ball. -/
theorem unit_chart (k t : K) (hk : ‖k‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ‖disc k‖ ≤ max ‖F 1 t‖ ‖G k 1 t‖ ∧ max ‖F 1 t‖ ‖G k 1 t‖ ≤ 1 := by
  let O := (NormedField.valuation (K := K)).integer
  let a : O := ⟨k, hk⟩
  let b : O := ⟨t, ht⟩
  let U : O := disc a - 8*a*b - 48*b^2
  let V : O := a*(2-b^2) + 4*b*(3*b^2-5)
  have integral (z : O) : ‖(z : K)‖ ≤ 1 := z.property
  have hBe : disc k = (U : K) * F 1 t + (V : K) * G k 1 t := by
    change disc k = (disc k - 8*k*t - 48*t^2) * F 1 t + (k*(2-t^2) + 4*t*(3*t^2-5)) * G k 1 t
    simpa using bezout k 1 t
  constructor
  · calc ‖disc k‖ ≤ max ‖(U : K) * F 1 t‖ ‖(V : K) * G k 1 t‖ := by
          rw [hBe]
          exact IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max ‖F 1 t‖ ‖G k 1 t‖ := by
          simp only [norm_mul]
          exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) (integral U))
            (mul_le_of_le_one_left (norm_nonneg _) (integral V))
  · exact max_le (integral (F 1 b)) (integral (G a 1 b))

/-- The complete homogeneous two-sided estimate, with no good-reduction assumption. -/
theorem norm_bounds (k u v : K) (hk : ‖k‖ ≤ 1) :
    ‖disc k‖ * (max ‖u‖ ‖v‖)^4 ≤ max ‖F u v‖ ‖G k u v‖ ∧
      max ‖F u v‖ ‖G k u v‖ ≤ (max ‖u‖ ‖v‖)^4 := by
  have chart (x y : K) (h : ‖y‖ ≤ ‖x‖) :
      ‖disc k‖ * ‖x‖^4 ≤ max ‖F x y‖ ‖G k x y‖ ∧
        max ‖F x y‖ ‖G k x y‖ ≤ ‖x‖^4 := by
    by_cases hx : x = 0
    · subst x
      have hy : y = 0 := norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _))
      simp [hy, F, G]
    let t := y/x
    have ht : ‖t‖ ≤ 1 := by
      rw [show ‖t‖ = ‖y‖ / ‖x‖ from norm_div _ _]
      exact (div_le_one (norm_pos_iff.mpr hx)).mpr h
    have hxy : x*t = y := by dsimp [t]; field_simp
    have hF : F x y = x^4 * F 1 t := by rw [← hxy]; unfold F; ring
    have hG : G k x y = x^4 * G k 1 t := by rw [← hxy]; unfold G; ring
    rw [hF, hG, norm_mul, norm_mul, norm_pow, ← mul_max_of_nonneg _ _ (by positivity)]
    obtain ⟨hl,hu⟩ := unit_chart k t hk ht
    exact ⟨by simpa [mul_comm] using mul_le_mul_of_nonneg_left hl (pow_nonneg (norm_nonneg x) 4),
      by simpa using mul_le_mul_of_nonneg_left hu (pow_nonneg (norm_nonneg x) 4)⟩
  by_cases h : ‖v‖ ≤ ‖u‖
  · simpa [max_eq_left h] using chart u v h
  · have h' := le_of_not_ge h
    have hsF : F v u = F u v := by unfold F; ring
    have hsG : G k v u = G k u v := by unfold G; ring
    simpa [max_eq_right h', hsF, hsG] using chart v u h'

#print axioms unit_chart
#print axioms norm_bounds
end Quartic
