import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightBareEulerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRefinedQueries

/-! Compare the original right vertex with the bare Euler row on an independently refined real query. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedBareEulerRow

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open PrincipalRightBareEuler (bareValue model_row_against_bare)
open PrincipalRightBareEulerWindow
  (cancellationDenominator cancellationNumerator cancellation_denominator_positive
    subst_cancellationDenominator subst_cancellationNumerator)
open PrincipalRightLiteralEuler (scheduled_corrected_row_against_euler)
open PrincipalRightLiteralEulerRows (modelValue)
open PrincipalRightLiteralEulerWindow
  (rowNumerator rowDenominator row_denominator_positive subst_rowNumerator subst_rowDenominator)
open PrincipalRightLiteralPrefix (sourceWeightClock)
open PrincipalRightRefinedQueries (refined_queries)
open PrincipalRightScheduledQuotient (scheduledPrincipalRow)
open PrincipalRightUnitPrefix (cutoff)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def refinedRowNumerator (q J L T X p Y : PTm n) : PTm n :=
  rowNumerator q J L T X p Y*cancellationDenominator q J L T X+
    cancellationNumerator q J L T X*rowDenominator q J L T X p Y

def refinedRowDenominator (q J L T X p Y : PTm n) : PTm n :=
  rowDenominator q J L T X p Y*cancellationDenominator q J L T X

ipra_subst refinedRowNumerator [subst_rowNumerator,subst_rowDenominator,subst_cancellationNumerator,subst_cancellationDenominator]
ipra_subst refinedRowDenominator [subst_rowDenominator,subst_cancellationDenominator]

theorem refined_row_denominator_positive (q J L T X p Y : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) (hX : Γ ⊢[PRAAx] le one X) (hY : Γ ⊢[PRAAx] le one Y) :
    Γ ⊢[PRAAx] le one (refinedRowDenominator q J L T X p Y) :=
  positive_product _ _
    (row_denominator_positive q J L T X p Y hT hX hY)
    (cancellation_denominator_positive q J L T X hT hX)

/-- The real step may be refined while the scheduled row is still the
original geometric vertex and the two refined queries use its exact ordinate. -/
theorem scheduled_refined_row_against_bare (q J L S H j m r p Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hX : Γ ⊢[PRAAx] le (succ r) (cutoff q J L))
    (hB : Γ ⊢[PRAAx] le (binaryLength (succ r)) (S*m))
    (hClock : Γ ⊢[PRAAx] le (sourceWeightClock q J L (S*m)) p)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let T := S*m
    let X := succ r
    let z := centeredVertex J S H (two*S) j
    Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z)
      (bareValue q T H X p (j*m)) (refinedRowNumerator q J L T X p Y) (refinedRowDenominator q J L T X p Y) := by
  intro T X z
  let j' := j*m
  let z' := centeredVertex J T H (two*T) j'
  let C := source q J (succ (reportSplitStage q J L))
  have geom := refined_queries q J L S H j m hS hm hj
  have hT := geom.andE₁
  have hj' := geom.andE₂.andE₁
  have same := geom.andE₂.andE₂.andE₂.andE₂
  have hX₁ := Common.one_le_succ (Γ := Γ) r
  have hD := row_denominator_positive q J L T X p Y hT hX₁ hY
  have hDc := cancellation_denominator_positive q J L T X hT hX₁
  have first : Γ ⊢[PRAAx] distanceBounded (scheduledPrincipalRow q J L z') (modelValue q J C T H X p j')
      (rowNumerator q J L T X p Y) (rowDenominator q J L T X p Y) :=
    scheduled_corrected_row_against_euler q J L T H j' r p Y hq hL hT hj' hH hX hB hClock hY hYY
  have second := model_row_against_bare q J L T H j' X p hq hL hT hj' hH hX₁ hX hClock
  exact distance_congr same.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_triangle _ _ _ _ _ (cancellationNumerator q J L T X) (cancellationDenominator q J L T X)
      hD hDc first second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRefinedBareEulerRow
