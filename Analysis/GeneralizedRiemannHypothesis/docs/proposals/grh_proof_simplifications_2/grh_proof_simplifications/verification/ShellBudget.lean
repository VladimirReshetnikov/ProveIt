import Std.Tactic

/-! Scalar part of the shell estimate. `a` is the exponent in the depth
criterion, `d` the one-frame height cost, and `s` the summability exponent.
`loss`, `height`, `decay` and `target` are log L, log H, -log g, -log E. -/
namespace ShellBudget

open Lean.Grind

theorem logarithmic_budget {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (a d s r v loss height decay target : R)
    (hdecay : 0 ≤ decay) (hr : 0 ≤ r) (hcost : 0 ≤ d + s)
    (hreserve : r + a * (d + s) ≤ v) (htarget : target ≤ decay)
    (hdepth : height ≤ a * decay + 3 * a * loss) :
    r * target + (d + s) * height ≤ v * decay + 3 * a * (d + s) * loss := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hreserve hdecay
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left htarget hr
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hdepth hcost
  grind

theorem constants (n : Nat) (hn : 0 < n) :
    400 * n^2 * (50000 * n^2 + 9 * n) ≤ 20003600 * n^4 ∧
    (1500000 * n^3 + 25000 * n^2 + 1) +
      3 * (400 * n^2) * (50000 * n^2 + 9 * n) + 1 ≤ 61535802 * n^4 := by
  have h₁ : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
  have h₂ : n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have h₃ : n^3 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  constructor <;> grind

#print axioms logarithmic_budget
#print axioms constants
end ShellBudget
