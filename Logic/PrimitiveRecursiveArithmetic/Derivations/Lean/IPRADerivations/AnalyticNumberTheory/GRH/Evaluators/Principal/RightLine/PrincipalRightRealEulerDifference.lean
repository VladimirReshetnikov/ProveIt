import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealPrefixDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightEulerRectangular
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-! A common-clock principal real quotient compared with the exact finite Euler product. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealEulerDifference

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightEulerCutoff (rowBudget)
open PrincipalRightEulerRectangular (originalProduct original_product_at_cutoff_clock)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightRealPrefixDifference (real_prefix_forward)
open PrincipalRightRealWeightDifference (weightFloor)
open PrincipalTaylorCommonRowError (rawHead)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cutoff can be fixed before choosing the step denominator and
the precision of the two real queries. -/
theorem real_prefix_euler (q p S D tpos tneg den r Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hS : Γ ⊢[PRAAx] le one S) (hD : Γ ⊢[PRAAx] le one D) (hden : Γ ⊢[PRAAx] le one den)
    (hBD : Γ ⊢[PRAAx] le (binaryLength (succ r)) D)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let T := S*D
    let B := binaryLength X
    let K := cutoffClock X (weightFloor p S D) p tpos tneg den
    let A := num 6*(B*B)*unit p+num 174*(D*D)*(X*X)
    let E := (num 867*B)*(unit p*unit p)+(X*rowBudget X B p p)*(num 256*Y)
    let F := (num 256*Y)*(unit p*unit p)
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (rawHead X q K p two one tpos tneg den)
        (rawHead X q K p (two*T+S) T tpos tneg den) D)
      (qnegative (originalProduct q p K p tpos tneg den X))
      (A*F+E*(D*unit p)) ((D*unit p)*F) := by
  intro X T B K A E F
  have hB := binary_length_correct (Γ := Γ) X
  have hu := unit_positive (Γ := Γ) p
  have hG := positive_product _ _ hD hu
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 255)) hY) (positive_product _ _ hu hu)
  have step := real_prefix_forward q K p S D B tpos tneg den r hq hS hD hden hB.andE₁ hBD
    (clock_accepts_floor X (weightFloor p S D) p tpos tneg den)
  have product := original_product_at_cutoff_clock q p (weightFloor p S D) p tpos tneg den X Y hq hp hden hY hYY
  exact distance_triangle _ _ _ _ _ _ _ hG hF step
    (negative_distance _ _ _ _ hF (distance_symmetric _ _ _ _ hF product))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRealEulerDifference
