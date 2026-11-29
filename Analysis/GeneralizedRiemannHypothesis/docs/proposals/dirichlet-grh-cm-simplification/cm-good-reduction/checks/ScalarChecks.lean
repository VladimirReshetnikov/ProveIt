import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ScalarChecks
theorem halfRoot {f h e : ℂ} (hprod : f*h=1)
    (hquad : 0^2 = f*(4*f^2+12*e*f+4)) : f+h = -3*e ∧ h^2 = (f^2)⁻¹ := by
  have hne : f ≠ 0 := left_ne_zero_of_mul (hprod.trans_ne one_ne_zero)
  have hquad' : 4*f^2 + 12*e*f + 4 = 0 :=
    (mul_eq_zero.mp (by simpa using hquad.symm)).resolve_left hne
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination hquad' / 4 + hprod
  · field_simp [hne]; linear_combination (f*h+1)*hprod

theorem scales {w v c g g' : ℂ} (hc : c ≠ 0)
    (hk : 2*(v⁻¹-1) = (2+2*(w⁻¹-1))/c^4)
    (hg₂ : g'=(g+10*(2*(w-1)))/c^4)
    (hg : 3*g = 4*(w+w⁻¹-1)) (hg' : 3*g' = 4*(v+v⁻¹-1)) :
    c^4*(v⁻¹-1) = w⁻¹ ∧ c^4*(v+v⁻¹-1) = w+w⁻¹-1+15*(w-1) := by
  constructor
  · have hk' := (eq_div_iff (pow_ne_zero 4 hc)).mp hk
    linear_combination hk' / 2
  · have hgg := (eq_div_iff (pow_ne_zero 4 hc)).mp hg₂
    linear_combination (3 * hgg + hg - c^4 * hg') / 4
end ScalarChecks

#print axioms ScalarChecks.halfRoot
#print axioms ScalarChecks.scales
