import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-!
# A shared error budget for changed-level samples

Compare an inflated sample to the product of a divisor sample and an
Euler correction through three reference codes. The errors in the two
factors pay their own multiplier caps. A single cleared comparison
then gives the squared error used by the divisor margin proof.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianChangedLevelError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qnormSq qsub squaredTolerance comparison_of_cleared
  squared_tolerance_represents)
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalPowerDifference (bounded_sum_same product_difference)
open GaussianRationalReciprocal (bound_congr bounded_product)
open RationalArgmin (rationalLE transitive)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Transfer the two factor errors under actual integer norm caps.
Only the reference correction and the sampled divisor factor enter
the product estimate. -/
theorem product_error_same (z₀ e₀ z e X Y C R K : PTm n) (hK : Γ ⊢[PRAAx] le one K)
    (divisorError : Γ ⊢[PRAAx] distanceBounded z₀ z X K)
    (correctionError : Γ ⊢[PRAAx] distanceBounded e₀ e Y K)
    (capCorrection : Γ ⊢[PRAAx] bounded e₀ C one)
    (capDivisor : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] distanceBounded (qmul z₀ e₀) (qmul z e) (X * C + R * Y) K := by
  have left := bound_congr (.eqRefl _) (.eqRefl _) (show Γ ⊢[PRAAx] K * one ≐ K by ipra_ring)
    (bounded_product _ _ _ _ _ _ hK (le_refl one) divisorError capCorrection)
  have right := bound_congr (.eqRefl _) (.eqRefl _) (one_mul K)
    (bounded_product _ _ _ _ _ _ (le_refl one) hK capDivisor correctionError)
  exact bound_congr (product_difference z₀ z e₀ e).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hK left right)

/-- Combine approximation of the inflated sample, the reference
changed-level comparison, and the product sampling error. -/
theorem changed_level_error (r r₀ z₀ e₀ z e I M X Y C R K : PTm n) (hK : Γ ⊢[PRAAx] le one K)
    (inflatedError : Γ ⊢[PRAAx] distanceBounded r r₀ I K)
    (referenceError : Γ ⊢[PRAAx] distanceBounded r₀ (qmul z₀ e₀) M K)
    (divisorError : Γ ⊢[PRAAx] distanceBounded z₀ z X K)
    (correctionError : Γ ⊢[PRAAx] distanceBounded e₀ e Y K)
    (capCorrection : Γ ⊢[PRAAx] bounded e₀ C one)
    (capDivisor : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] distanceBounded r (qmul z e) (I + M + (X * C + R * Y)) K :=
  distance_triangle_same _ _ _ _ _ _ hK
    (distance_triangle_same _ _ _ _ _ _ hK inflatedError referenceError)
    (product_error_same z₀ e₀ z e X Y C R K hK divisorError correctionError capCorrection capDivisor)

/-- Pay the exact squared error comparison required by the changed-level
margin theorem, at any positive rational budget denominator. -/
theorem squared_error_of_budget (r t W K U V : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hV : Γ ⊢[PRAAx] le one V)
    (distance : Γ ⊢[PRAAx] distanceBounded r t W K)
    (budget : Γ ⊢[PRAAx] le (V * (W * W)) ((K * K) * U)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qsub r t)) (normalize (ZT.ofNat U) V) :=
  transitive distance (comparison_of_cleared (squaredTolerance W K) (normalize (ZT.ofNat U) V)
    (W * W) U (K * K) V (positive_product _ _ hK hK) hV
    (squared_tolerance_represents W K hK) (normalize_preserves_value (ZT.ofNat U) V hV)
    (le_congr (.eqRefl _) (mul_comm _ _) budget))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianChangedLevelError
