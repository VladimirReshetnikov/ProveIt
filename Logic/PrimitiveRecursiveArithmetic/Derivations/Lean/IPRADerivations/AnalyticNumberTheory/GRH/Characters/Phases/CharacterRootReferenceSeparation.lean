import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseCutoffs
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianEulerFactorMargin

/-! Transfer a positive reference root margin to the literal sampler. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootReferenceSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (rootSample phaseInput)
open CharacterRootPhaseCutoffs (phasePrecisionFloor rootSample_reference_distance)
open GaussianRationalMetric (distanceBounded qsub qnegative qnormSq squaredTolerance)
open GaussianRationalLowerBounds (lower)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open GaussianRadiusExponentialName (input query sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Half of a lower margin against a fixed point survives a sufficiently
small error in the sampled value. -/
theorem lower_after_reference_error (z w c A D B : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (m : Γ ⊢[PRAAx] lower (qsub w c) one B)
    (e : Γ ⊢[PRAAx] distanceBounded z w A D)
    (budget : Γ ⊢[PRAAx] le ((two*B)*A) D) :
    Γ ⊢[PRAAx] lower (qsub z c) one (two*B) := by
  let X := qsub z c
  let Y := qsub w c
  let H := two*B
  let V := H*H
  have hH : Γ ⊢[PRAAx] le one H := positive_product _ _ (le_succ_self one) hB
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ hH hH
  have scaled : Γ ⊢[PRAAx] distanceBounded w z one H :=
    distance_symmetric _ _ _ _ hH
      (distance_radius_mono z w A D one H hD hH
        (le_congr (mul_comm H A) (one_mul D).eqSymm budget) e)
  have changePoint : Γ ⊢[PRAAx] distanceBounded Y X one H :=
    bound_congr (GaussianNameArithmetic.sum_difference_cancel_right w z (qnegative c)).eqSymm
      (.eqRefl _) (.eqRefl _) scaled
  have threshold : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (normalize (ZT.ofNat (two*two*(one*one))) V) (squaredTolerance one B) :=
    GaussianRationalMetric.comparison_of_cleared _ _ _ _ V (B*B)
      hV (positive_product _ _ hB hB)
      (normalize_preserves_value _ _ hV)
      (GaussianRationalMetric.squared_tolerance_represents one B hB)
      (le_of_eq_add (d := zero) (by dsimp only [V,H]; ipra_ring))
  exact GaussianEulerFactorMargin.margin_after_error Y X (one*one) V hV
    (RationalArgmin.transitive threshold m) changePoint

/-- If the checked reference observation has margin 1/B, the original
root sample retains margin 1/(2B) when its explicit error pays half
of the reference margin. -/
theorem rootSample_apartness_of_named_reference (f : PR 2) (x p h r t A B : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hB : Γ ⊢[PRAAx] le one B)
    (hf : Γ ⊢[PRAAx] input f (num 8) x)
    (hd : Γ ⊢[PRAAx] distanceBounded (phaseInput p h r) (query f (num 8) t x) A (pw two t))
    (margin : Γ ⊢[PRAAx] lower (qsub (sample f (num 8) t x) qone) one B)
    (budget : Γ ⊢[PRAAx] le ((two*B)*(one+pw (num 3) (num 8)*A)) (pw two t)) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p h r) qone) one (two*B) :=
  lower_after_reference_error _ _ qone _ _ _ (GaussianCoefficientNameBounds.unit_positive t) hB
    margin (rootSample_reference_distance f x p h r t A hh hr hp hf hd) budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootReferenceSeparation
