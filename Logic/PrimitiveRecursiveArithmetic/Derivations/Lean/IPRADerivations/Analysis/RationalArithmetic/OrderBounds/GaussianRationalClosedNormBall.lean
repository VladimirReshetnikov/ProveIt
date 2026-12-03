import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! # Exact norm bounds from sufficiently close bounded rationals -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalClosedNormBall

open_ipra
open GaussianRationalMetric (bounded distanceBounded bounded_of_cleared bounded_to_cleared)
open GaussianRationalL1 (rawDen rawGaussian raw_represents raw_den_positive)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open ComplexLogarithmRemainder (normSq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A precision that separates an exact rational squared norm from the
integer squared radius. -/
def closureDenominator (z M : PTm n) : PTm n :=
  (two*M+one)*(rawDen z*rawDen z)+one

/-- A sufficiently close point in a closed integer-radius ball certifies
the exact same bound on the target rational value. -/
theorem bounded_of_close (z y M : PTm n)
    (hy : Γ ⊢[PRAAx] bounded y M one)
    (hclose : Γ ⊢[PRAAx] distanceBounded z y one (closureDenominator z M)) :
    Γ ⊢[PRAAx] bounded z M one := by
  let E := rawDen z
  let K := E*E
  let X := normSq (rawGaussian z)
  let D := closureDenominator z M
  let A := (two*M+one)*K
  let L := M*M*K
  have hD : Γ ⊢[PRAAx] le one D := le_add_left one A
  have old := bounded_radius_mono y M one (M*D) D (le_refl one) hD
    (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl (M*D))) hy
  have radius := norm_from_distance_same hD hclose old
  have near : Γ ⊢[PRAAx] le ((D*D)*X) (((one+M*D)*(one+M*D))*K) :=
    bounded_to_cleared _ _ E _ D (raw_den_positive z) hD (raw_represents z) radius
  have main : Γ ⊢[PRAAx] le X L := by
    refine .orE (lt_or_le L X) ?_ Prf.hyp0
    let Δ := lt L X :: Γ
    have t : Δ ⊢[PRAAx] le ((D*D)*succ L) (((one+M*D)*(one+M*D))*K) :=
      le_trans (mul_le_mul_left (D*D) Prf.hyp0) near.wk
    have strip : Δ ⊢[PRAAx] le (D*D) ((two*M*D+one)*K) := by
      apply le_of_add_le_add_right (c := (D*D)*L)
      exact le_congr (by dsimp only [L]; ipra_ring) (by dsimp only [L]; ipra_ring) t
    have smaller : Δ ⊢[PRAAx] le ((two*M*D+one)*K) (D*A) :=
      le_congr (.eqRefl _) (by dsimp only [A]; ipra_ring)
        (mul_le_mul_right K (add_le_add_left (two*M*D) hD.wk))
    have jump : Δ ⊢[PRAAx] lt A D :=
      lt_congr (.eqRefl _) (succ_eq_add_one A) (le_refl (succ A))
    exact le_lt_absurd _ (le_trans strip smaller) (Order.mul_lt_mul_left hD.wk jump)
  exact bounded_of_cleared z _ E M one (raw_den_positive z) (le_refl one) (raw_represents z)
    (le_congr (by ipra_ring) (.eqRefl _) main)

end LeanProofs.IPRA.Analysis.GaussianRationalClosedNormBall
