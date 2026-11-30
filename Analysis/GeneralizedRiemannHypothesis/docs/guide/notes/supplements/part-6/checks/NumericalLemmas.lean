import Std

/- Standalone arithmetic used in the human-readable repairs.
   These assertions do not import the GRH project or assert its conclusions. -/
namespace AuditArithmetic

/-- Strict residual precision when the near-inverse modulus is w^(5h). -/
theorem edgePrecision (h : Nat) (hh : 2 ≤ h) : 4 * h + 1 ≤ 5 * h - 1 := by
  omega

/-- The exact discriminant coefficient for rank 4i+1. -/
theorem spaceDimension (i : Int) :
    (4 * i + 1)^2 - 1 = 2 * (8 * i^2 + 4 * i) := by
  grind

/-- The leading coefficient 8/25 leaves a strict margin below 1/3. -/
theorem bandMargin : 3 * 8 < 5^2 := by decide

/-- With t=y^(1/5), absorb even the linear term when t² ≥ 60.
    Written over integers as an independently checkable scaled inequality. -/
theorem quadraticBand (i t : Int) (hi : 0 ≤ i) (ht : 0 ≤ t)
    (hband : 5 * i ≤ t^2) (hlarge : 60 ≤ t^2) :
    3 * (8*i^2 + 4*i) * t ≤ t^5 := by
  have h₁ := Int.mul_nonneg (show 0 ≤ t^2 - 5*i by omega)
                           (show 0 ≤ t^2 + 5*i by omega)
  have h₂ := Int.mul_nonneg (show 0 ≤ t^2 - 60 by omega) (show 0 ≤ t^2 by omega)
  have h₃ : 0 ≤ t^4 - 3*(8*i^2 + 4*i) := by grind
  have h₄ := Int.mul_nonneg h₃ ht
  grind

/-- Signed comparison on a common scale. G is allowed either sign.
    R is the realized charge, G is the budget and M counts twice the columns. -/
theorem signedComparison (lo hi R G M error : Int) (hm : 0 ≤ M) (hg : G ≤ R)
    (h : lo + M*R ≤ hi + M*G + error) : lo ≤ hi + error := by
  have h₁ := Int.mul_nonneg hm (show 0 ≤ R-G by omega)
  grind

#print axioms edgePrecision
#print axioms spaceDimension
#print axioms bandMargin
#print axioms quadraticBand
#print axioms signedComparison

end AuditArithmetic
