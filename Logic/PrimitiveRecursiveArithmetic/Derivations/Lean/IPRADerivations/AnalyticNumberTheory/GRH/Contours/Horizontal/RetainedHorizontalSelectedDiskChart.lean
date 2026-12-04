import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskSlopes
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalWideChart

/-! Read the actual selected disk as an interior circle of the original
wide Taylor chart, and relate its normalized factors to physical poles. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (bounded qsub qsub_canonical qnegative qnormSq)
open GaussianRationalReciprocal (qone bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative unit_bounded)
open GaussianReciprocalHorner (qmul_associative qmul_one_right qadd_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianEuclideanDistanceName (fraction)
open RetainedHorizontalCostDiskMask (center radiusNumerator radiusDenominator)
open RetainedHorizontalSelectedDiskSlopes (displacement)
open RetainedHorizontalDiskRadius (radius_upper)
open RetainedHorizontalWideChart (atPoint diskRadius)
open RetainedRadiusMark (radiusMark radius_mark_in_range)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedRadius (R a : PTm n) : PTm n := radiusPoint (radiusNumerator R a) (radiusDenominator R)

def selectedVertex (J R a ξ : PTm n) (top : Bool) : PTm n := qadd (center J top) (qmul (selectedRadius R a) ξ)

def wideQuery (R a ξ : PTm n) : PTm n := qmul (radiusPoint (num 32) (num 63)) (qmul (selectedRadius R a) ξ)

private theorem numerator_positive (R a : PTm n) : Γ ⊢[PRAAx] le one (radiusNumerator R a) :=
  le_add_left _ _

private theorem denominator_positive (R : PTm n) : Γ ⊢[PRAAx] le one (radiusDenominator R) :=
  positive_product _ _ (Common.one_le_succ (num 319))
    (le_trans Common.one_le_two (le_add_left two (length R)))

/-- Scaling the computed normalized displacement returns the exact
center-minus-root term from the report. -/
theorem displacement_unscale (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] qmul (selectedRadius R a) (displacement J R a r top) ≐ qsub (center J top) r := by
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let s := selectedRadius R a
  let u := radiusPoint B A
  let w := qsub (center J top) r
  have pair : Γ ⊢[PRAAx] qmul s u ≐ qone :=
    (qmul_commutative s u).eqTrans (inverse_radius A B (numerator_positive R a) (denominator_positive R))
  exact (qmul_associative s u w).eqSymm.eqTrans
    ((qmul_congr pair (.eqRefl _)).eqTrans
      ((qmul_commutative qone w).eqTrans (qmul_one_right w (qsub_canonical _ _))))

/-- The factor at a physical selected-circle vertex is precisely the
selected radius times its normalized Gaussian factor. -/
theorem selected_physical_factor (J R a r ξ : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] qsub (selectedVertex J R a ξ top) r ≐
      qmul (selectedRadius R a) (qadd ξ (displacement J R a r top)) := by
  let c := center J top
  let y := selectedRadius R a
  let w := qmul y ξ
  let v := displacement J R a r top
  have read : Γ ⊢[PRAAx] qsub (qadd c w) r ≐ qadd w (qsub c r) :=
    (qadd_congr (qadd_commutative c w) (.eqRefl (qnegative r))).eqTrans
      (qadd_associative w c (qnegative r))
  exact read.eqTrans ((qadd_congr (.eqRefl _) (displacement_unscale J R a r top).eqSymm).eqTrans
    (GaussianRationalCoefficientScaling.qmul_add y ξ v).eqSymm)

/-- The unchanged wide chart evaluates the selected radius query at the
same physical point, with no change of Taylor anchor. -/
theorem wide_query_point (J R a ξ : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] atPoint J (wideQuery R a ξ) top ≐ selectedVertex J R a ξ top := by
  let u := radiusPoint (num 32 : PTm n) (num 63)
  let w := qmul (selectedRadius R a) ξ
  have h63 : Γ ⊢[PRAAx] le one (num 63 : PTm n) := Common.one_le_succ (num 62)
  have h32 : Γ ⊢[PRAAx] le one (num 32 : PTm n) := Common.one_le_succ (num 31)
  have pair : Γ ⊢[PRAAx] qmul diskRadius u ≐ qone :=
    (qmul_commutative diskRadius u).eqTrans (inverse_radius (num 63) (num 32) h63 h32)
  exact qadd_congr (.eqRefl _)
    ((qmul_associative diskRadius u w).eqSymm.eqTrans
      ((qmul_congr pair (.eqRefl _)).eqTrans
        ((qmul_commutative qone w).eqTrans (qmul_one_right w (qmul_canonical _ _)))))

/-- The original selected circle lies in the fixed radius-(44/45)
subdisk of the wide chart. -/
theorem wide_query_bound (R a ξ : PTm n)
    (ha : Γ ⊢[PRAAx] le a (length R)) (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (wideQuery R a ξ) (num 44) (num 45) := by
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let s := selectedRadius R a
  let u := radiusPoint (num 32 : PTm n) (num 63)
  let w := qmul s ξ
  have hB := denominator_positive (Γ := Γ) R
  have h40 : Γ ⊢[PRAAx] le one (num 40 : PTm n) := Common.one_le_succ (num 39)
  have h63 : Γ ⊢[PRAAx] le one (num 63 : PTm n) := Common.one_le_succ (num 62)
  have h45 : Γ ⊢[PRAAx] le one (num 45 : PTm n) := Common.one_le_succ (num 44)
  have cap : Γ ⊢[PRAAx] bounded s (num 77) (num 40) :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hB h40
      (radius_upper R a ha) (radius_bounded A B hB)
  have first : Γ ⊢[PRAAx] bounded w (num 77) (num 40) :=
    bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _)
      (bounded_product s ξ _ _ one one h40 (le_refl one) cap (unit_bounded ξ hξ))
  have both := bounded_product u w _ _ _ _ h63 h40 (radius_bounded (num 32) (num 63) h63) first
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ (positive_product _ _ h63 h40) h45
    (le_of_eq_add (d := num 0) (by ipra_ring)) both

theorem computed_wide_query_bound (J R ξ : PTm n) (top : Bool)
    (hξ : Γ ⊢[PRAAx] qnormSq ξ ≐ fraction one one) :
    Γ ⊢[PRAAx] bounded (wideQuery R (radiusMark J R top) ξ) (num 44) (num 45) :=
  wide_query_bound R _ ξ (radius_mark_in_range J R top) hξ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskChart
