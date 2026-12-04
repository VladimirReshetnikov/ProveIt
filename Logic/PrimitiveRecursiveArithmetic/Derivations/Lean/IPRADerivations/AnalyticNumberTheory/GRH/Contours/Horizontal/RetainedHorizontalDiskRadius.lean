import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRadiusMark
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling

/-! # Normalize the original horizontal disk members at outer radius 63/32 -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskRadius

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (qsub bounded bounded_iff distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalTravelScaling (inverse)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open RetainedHorizontalCostDiskMask (center radiusNumerator radiusDenominator diskBit disk_bit_lt_iff)
open RetainedRadiusMark (radiusMark radius_mark_in_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every permitted report radius is at most \(77/40\). -/
theorem radius_upper (R a : PTm n) (ha : Γ ⊢[PRAAx] le a (length R)) :
    Γ ⊢[PRAAx] le (radiusNumerator R a*num 40) (num 77*radiusDenominator R) := by
  let L := length R
  let D := L+two
  have h : Γ ⊢[PRAAx] le (a+one) D :=
    le_trans (add_le_add_right one ha) (add_le_add_left L Common.one_le_two)
  have cap := mul_le_mul_right (num 40) (add_le_add_left (num 615*D) h)
  exact le_congr (by dsimp only [radiusNumerator,D,L]; ipra_ring)
    (by dsimp only [radiusDenominator,D,L]; ipra_ring) cap

/-- The actual disk bit certifies the matching rational norm radius. -/
theorem selected_root_distance (J R a r : PTm n) (top : Bool)
    (ha : Γ ⊢[PRAAx] le a (length R)) (h : Γ ⊢[PRAAx] diskBit J R a r top ≐ one) :
    Γ ⊢[PRAAx] distanceBounded r (center J top) (num 77) (num 40) := by
  let c := center J top
  let z := qsub c r
  let A := radiusNumerator R a
  let B := radiusDenominator R
  have pos : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (Common.one_le_succ (num 319))
      (le_trans Common.one_le_two (le_add_left two (length R)))
  have raw := le_of_lt ((disk_bit_lt_iff J R a r top).iffMp h)
  have inner := (bounded_iff z (rawGaussian z) (rawDen z) A B (raw_den_positive z) pos (raw_represents z)).iffMpr raw
  exact distance_symmetric c r (num 77) (num 40) (Common.one_le_succ (num 39))
    (distance_radius_mono c r A B (num 77) (num 40) pos (Common.one_le_succ (num 39))
      (radius_upper R a ha) inner)

/-- Original horizontal disk members have normalized norm at most
\(44/45\) on the prescribed outer circle. -/
theorem selected_root_in_outer_chart (J R a r : PTm n) (top : Bool)
    (ha : Γ ⊢[PRAAx] le a (length R)) (h : Γ ⊢[PRAAx] diskBit J R a r top ≐ one) :
    Γ ⊢[PRAAx] bounded (qmul (inverse (num 63) (num 32)) (qsub r (center J top))) (num 44) (num 45) := by
  let u : PTm n := inverse (num 63) (num 32)
  let z := qsub r (center J top)
  have d63 : Γ ⊢[PRAAx] le one (num 63) := Common.one_le_succ (num 62)
  have d40 : Γ ⊢[PRAAx] le one (num 40) := Common.one_le_succ (num 39)
  have d45 : Γ ⊢[PRAAx] le one (num 45) := Common.one_le_succ (num 44)
  have inv : Γ ⊢[PRAAx] bounded u (num 32) (num 63) :=
    GaussianDominantPairAlgebra.radius_bounded _ _ d63
  have scaled := bounded_product u z (num 32) (num 63) (num 77) (num 40) d63 d40 inv
    (selected_root_distance J R a r top ha h)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ d63 d40) d45
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) scaled

/-- The normalization applies to the literal computed radius for either sign. -/
theorem computed_disk_root_in_outer_chart (J R r : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] diskBit J R (radiusMark J R top) r top ≐ one) :
    Γ ⊢[PRAAx] bounded (qmul (inverse (num 63) (num 32)) (qsub r (center J top))) (num 44) (num 45) :=
  selected_root_in_outer_chart J R (radiusMark J R top) r top (radius_mark_in_range J R top) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDiskRadius
