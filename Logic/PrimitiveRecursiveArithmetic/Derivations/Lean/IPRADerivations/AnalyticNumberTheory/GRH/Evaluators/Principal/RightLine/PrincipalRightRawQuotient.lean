import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightScheduledQuotient
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! The original principal raw observations give a pole-corrected right-strip quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRawQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_symmetric)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (comparison_of_cleared distanceBounded qsub squaredTolerance squared_tolerance_represents)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalQuotientPerturbation (quotient_distance)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (quotient)
open GaussianRationalVariableHornerBudget (denominator variation)
open GaussianReconstructionRoots (distance_triangle)
open PrincipalPoleContourGuards (pole)
open PrincipalRawRightStripReport (original_precision)
open PrincipalRightContourRootSum (principalRow)
open PrincipalRightRawDerivative (raw_adjacent_derivative_error)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightScheduledQuotient (right_strip_quotient_error scheduledPrincipalRow)
open PrincipalRightStripSplitMargin (activeRightSample strip_evaluator_data)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedTaylorSplitQuotientError (comparisonCost derivativeCap derivative_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sourceAtReport (q J L : PTm n) : PTm n := source q J (succ (reportSplitStage q J L))

private def syntheticAtVertex (q J L S H i j : PTm n) : PTm n :=
  quotient (sourceAtReport q J L) (centeredVertex J S H i j) (horizon q J (succ (reportSplitStage q J L)))

private def valueErrorDenominator (q J L : PTm n) : PTm n := num 16*resolutionT q L (J+num 8)

def rawQuotientErrorDenominator (q J L S H i j : PTm n) : PTm n :=
  valueErrorDenominator q J L*(denominator (syntheticAtVertex q J L S H i j)*S)

def rawQuotientErrorNumerator (q J L S H i j : PTm n) : PTm n :=
  let Q := syntheticAtVertex q J L S H i j
  let E := denominator Q*S
  let A := S*(num 7+num 7)*E+variation Q (anchor J) (length Q)*valueErrorDenominator q J L
  let M := derivativeCap (sourceAtReport q J L) (anchor J)
  A*num 16+M*(num 16*num 8*(num 7*E))

/-- The quotient uses the original raw value at the base vertex and
the divided difference of its two literal active samples. -/
def rawPrincipalRow (q J L S H i j : PTm n) : PTm n :=
  let r := activeRightSample q J L S H i j
  let s := activeRightSample q J L S H (succ i) j
  let z := centeredVertex J S H i j
  qsub (GaussianRationalQuotientPerturbation.quotient (adjacentQuotient r s S) r)
    (reciprocal (qsub z (pole J)))

private theorem raw_lower (q J L r u : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hsource : Γ ⊢[PRAAx] lower u one (num 8))
    (hvalue : Γ ⊢[PRAAx] distanceBounded r u (num 7) (valueErrorDenominator q J L)) :
    Γ ⊢[PRAAx] lower r one (num 16) := by
  let D := resolutionT q L (J+num 8)
  let B := valueErrorDenominator q J L
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ h16 (unit_positive _)
  have equivalent : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (squaredTolerance (one+one) (num 16)) (squaredTolerance one (num 8)) :=
    comparison_of_cleared _ _ _ _ _ _ (positive_product _ _ h16 h16) (positive_product _ _ h8 h8)
      (squared_tolerance_represents (one+one) (num 16) h16)
      (squared_tolerance_represents one (num 8) h8)
      (le_of_eq_add (d := zero) (by ipra_ring))
  have enough : Γ ⊢[PRAAx] le (num 7) D :=
    le_trans (le_of_eq_add (d := num 5) (by ipra_ring)) (original_precision q J L hq).andE₂
  have paid : Γ ⊢[PRAAx] distanceBounded r u one (num 16) :=
    distance_radius_mono _ _ _ _ _ _ hB h16
      (le_congr (by ipra_ring) (by unfold B valueErrorDenominator; ipra_ring)
        (mul_le_mul_left (num 16) enough)) hvalue
  exact lower_after_error u r one one (num 16) (le_refl one) h16
    (RationalArgmin.transitive equivalent hsource) (distance_symmetric _ _ _ _ h16 paid)

/-- The original raw quotient and scheduled Horner quotient differ by
the paid derivative and value errors. The same pole term is removed
from both quotients. -/
theorem raw_right_quotient_error (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le (succ i) (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] distanceBounded (rawPrincipalRow q J L S H i j)
      (scheduledPrincipalRow q J L (centeredVertex J S H i j))
      (rawQuotientErrorNumerator q J L S H i j) (rawQuotientErrorDenominator q J L S H i j) := by
  let C := sourceAtReport q J L
  let Q := syntheticAtVertex q J L S H i j
  let z := centeredVertex J S H i j
  let r := activeRightSample q J L S H i j
  let s := activeRightSample q J L S H (succ i) j
  let B := valueErrorDenominator q J L
  let E := denominator Q*S
  let K := B*E
  let A := S*(num 7+num 7)*E+variation Q (anchor J) (length Q)*B
  let M := derivativeCap C (anchor J)
  let p := reciprocal (qsub z (pole J))
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ h16 (unit_positive _)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (GaussianRationalVariableHornerBudget.denominator_positive Q) hS
  have hK : Γ ⊢[PRAAx] le one K := positive_product _ _ hB hE
  have inputs := strip_evaluator_data q J L S H i j hq hL hS hleft
    (le_trans (le_succ_self i) hright) hj hH
  have hlo := raw_lower q J L r (evaluate C z) hq inputs.andE₂.andE₂.andE₁ inputs.andE₁
  have hval := distance_radius_scale hB hE inputs.andE₁
  have hder : Γ ⊢[PRAAx] distanceBounded (adjacentQuotient r s S)
      (GaussianRationalHornerDerivative.evaluate C z) A K :=
    raw_adjacent_derivative_error q J L S H i j hq hL hS hleft hright hj hH
  have ht := quotient_distance _ _ _ _ A (num 7*E) (num 16) (num 8) M K h16 h8 hK
    hlo inputs.andE₂.andE₂.andE₁ (derivative_bounded C (anchor J) z inputs.andE₂.andE₁) hder hval
  exact distance_congr (.eqRefl _) (.eqRefl _) (add_zero _) (.eqRefl _)
    (distance_difference_same _ p _ p _ zero K hK ht (distance_refl_zero p K hK))

/-- The raw quotient transfers directly to the returned principal
right row at the same original rational vertex. -/
theorem raw_right_returned_row_error (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le (succ i) (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let z := centeredVertex J S H i j
    let A := rawQuotientErrorNumerator q J L S H i j
    let B := rawQuotientErrorDenominator q J L S H i j
    let M := comparisonCost (num 8) (num 8) (derivativeCap (sourceAtReport q J L) (anchor J))
    let D := unit (succ (reportSplitStage q J L))
    Γ ⊢[PRAAx] distanceBounded (rawPrincipalRow q J L S H i j) (principalRow q J L z)
      (A*D+M*B) (B*D) := by
  intro z A B M D
  have hD : Γ ⊢[PRAAx] le one D := unit_positive _
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _))
    (positive_product _ _ (GaussianRationalVariableHornerBudget.denominator_positive _) hS)
  have split := right_strip_quotient_error q J L S H i j hq hL hS hleft
    (le_trans (le_succ_self i) hright) hj hH
  exact distance_triangle _ _ _ A B M D hB hD
    (raw_right_quotient_error q J L S H i j hq hL hS hleft hright hj hH)
    (distance_symmetric _ _ _ _ hD split)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRawQuotient
