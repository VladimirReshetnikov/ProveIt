import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CMPeriod

/-- Shifted positive-frequency rows of the Gaussian Poisson expansion admit a
single majorant, uniform in the Mellin parameter on [1, 2]. The parameters y
and b can be any positive reals; the CM application takes b = π. -/
theorem kernel_majorant {s t m k y b : ℝ}
    (hs : 1 ≤ s) (hs' : s ≤ 2) (ht : 0 < t)
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hy : 0 < y) (hb : 0 < b) :
    t ^ (s - 3/2) * Real.exp (-((m*y)^2*t + (b*k)^2/t)) ≤
      Real.exp (-(y*b*m*k)) * ((t ^ (-(1/2 : ℝ)) + t ^ (1/2 : ℝ)) *
        Real.exp (-(y^2*t + b^2/t)/2)) := by
  have hamgm : 2 * ((m*y)*(b*k)) ≤ (m*y)^2*t + (b*k)^2/t := by
    apply (sub_le_iff_le_add').mp
    apply (le_div_iff₀ ht).2
    nlinarith only [sq_nonneg ((m*y)*t-b*k)]
  have hy' : y ≤ m*y := le_mul_of_one_le_left hy.le hm
  have hb' : b ≤ b*k := le_mul_of_one_le_right hb.le hk
  have hlow : y^2*t + b^2/t ≤ (m*y)^2*t + (b*k)^2/t := by
    exact add_le_add (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hy.le (hy.le.trans hy')).2 hy') ht.le)
      (div_le_div_of_nonneg_right ((sq_le_sq₀ hb.le (hb.le.trans hb')).2 hb') ht.le)
  have hexp : Real.exp (-((m*y)^2*t + (b*k)^2/t)) ≤
      Real.exp (-(y*b*m*k)) * Real.exp (-(y^2*t + b^2/t)/2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [hamgm, hlow]
  have hp : t ^ (s - 3/2) ≤ t ^ (-(1/2:ℝ)) + t ^ (1/2:ℝ) := by
    rcases le_total t 1 with h | h
    · exact (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))
  calc
    _ ≤ (t ^ (-(1/2:ℝ)) + t ^ (1/2:ℝ)) *
        (Real.exp (-(y*b*m*k)) * Real.exp (-(y^2*t+b^2/t)/2)) :=
          mul_le_mul hp hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The discrete part of the majorant is summable over all positive modes. -/
theorem mode_summable {c : ℝ} (hc : 0 < c) :
    Summable fun p : ℕ × ℕ ↦
      Real.exp (-(c * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1))) := by
  have hgeom := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hc)
  have hprod := hgeom.mul_of_nonneg hgeom (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ (Real.exp_pos _).le)
  apply hprod.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
  intro p
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : 0 ≤ c * (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  nlinarith only [h, hc]

#print axioms CMPeriod.kernel_majorant
#print axioms CMPeriod.mode_summable

end CMPeriod
