import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRefinedBareEulerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightFiniteEulerReport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightFiniteEulerScale

/-! Choose the finite real refinement, report, and observation clock in that order. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPaidBareEulerWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open PrincipalPoleContourGuards (pole)
open PrincipalRightFiniteEulerReport (later_clocks_pay later_report_pays later_report_pays_split paidReport)
open PrincipalRightFiniteEulerScale (refined_cutoff_fits refinementMultiplier)
open PrincipalRightLiteralPrefix (sourcePhaseClock sourceWeightClock)
open PrincipalRightRefinedBareEulerRow (refinedRowDenominator refinedRowNumerator)
open PrincipalRightRefinedBareEulerWindow (refinedWindow returned_refined_window_against_bare)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightUnitPrefix (cutoff)
open PrincipalTaylorSplit (roots)
open RetainedContourAppendPoint (appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedRightContourValueTransfer (weightDenominator weightNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Any original report paying the refined cutoff and the source floor
can use the literal bare window on the same fixed contour mesh. -/
theorem returned_refined_window_at_later_report (K y h q J L S H U b M f : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let m := refinementMultiplier S b
    let T := S*m
    let r := pred (T*T)
    let X := succ r
    let p := sourceWeightClock q J L T+f
    let t := reportSplitStage q J L
    let R := roots q J t
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let Z := two*U
    let A := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
    let B := num 6*h*unit (succ t)
    let E := Z*(weightNumerator y h*refinedRowNumerator q J L T X p T)
    let D := weightDenominator h S*refinedRowDenominator q J L T X p T
    let bX := succ (binaryLength X)
    (Γ ⊢[PRAAx] le (paidReport (T*T+M)) L) →
    (Γ ⊢[PRAAx] (T*T ≐ X) ⋏ le ((bX*bX)*unit b) T ⋏
      le M (num 16*resolutionT q L (J+num 8)) ⋏ le M (unit (sourcePhaseClock q J L)) ⋏
      le M (unit (succ t)) ⋏ le f p ⋏
      distanceBounded
        (qsub (perRootFold Q V W Z) (qmul (radiusPoint two one) (rootContribution Q V W Z (length R))))
        (refinedWindow K y h q S H U m X p) (A*D+E*B) (B*D)) := by
  intro m T r X p t R Q V W Z A B E D bX hPay
  have geom := refined_cutoff_fits S b hS
  have hm := geom.andE₁
  have hT := geom.andE₂.andE₁
  have hX : Γ ⊢[PRAAx] le one (T*T) := positive_product _ _ hT hT
  have exactX : Γ ⊢[PRAAx] T*T ≐ X := Common.pos_of_one_le hX
  have bits : Γ ⊢[PRAAx] binaryLength (T*T) ≐ binaryLength X := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [exactX] using [subst_binaryLength]
  have reserve := le_congr
    (congrMul (congrMul (congrSucc bits) (congrSucc bits)) (.eqRefl (unit b))) (.eqRefl T)
    geom.andE₂.andE₂.andE₂
  have bitGuard := le_congr bits (.eqRefl T) geom.andE₂.andE₂.andE₁
  have paid := later_report_pays q J (T*T+M) L hq hPay
  have hCut : Γ ⊢[PRAAx] le X (cutoff q J L) :=
    le_congr exactX (.eqRefl _) (le_trans (le_add_right (T*T) M) paid.andE₂.andE₂.andE₂)
  have hYY : Γ ⊢[PRAAx] le (T*T) X := le_congr (.eqRefl _) exactX (le_refl (T*T))
  have clock := later_clocks_pay q J L T f hT
  have window := returned_refined_window_against_bare K y h q J L S H U m r p T hy hh hq paid.andE₁
    hS hm hU hH hCut bitGuard clock.andE₁ hT hYY
  have hM := le_add_left (Γ := Γ) M (T*T)
  have split := le_trans hM (later_report_pays_split q J (T*T+M) L hq hPay)
  exact .andI exactX (.andI reserve (.andI (le_trans hM paid.andE₂.andE₁)
    (.andI (le_trans hM paid.andE₂.andE₂.andE₁) (.andI split (.andI clock.andE₂.andE₂ window)))))

/-- Choose the refinement and cutoff before the later source report.
The extra floor M pays both original source denominators. The extra
clock floor f is paid after the report, on the chosen physical step. -/
theorem returned_refined_window_at_paid_report (K y h q J S H U b M f : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let m := refinementMultiplier S b
    let T := S*m
    let r := pred (T*T)
    let X := succ r
    let L := paidReport (T*T+M)
    let p := sourceWeightClock q J L T+f
    let t := reportSplitStage q J L
    let R := roots q J t
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let Z := two*U
    let A := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
    let B := num 6*h*unit (succ t)
    let E := Z*(weightNumerator y h*refinedRowNumerator q J L T X p T)
    let D := weightDenominator h S*refinedRowDenominator q J L T X p T
    let bX := succ (binaryLength X)
    Γ ⊢[PRAAx] (T*T ≐ X) ⋏ le ((bX*bX)*unit b) T ⋏
      le M (num 16*resolutionT q L (J+num 8)) ⋏ le M (unit (sourcePhaseClock q J L)) ⋏
      le M (unit (succ t)) ⋏ le f p ⋏
      distanceBounded
        (qsub (perRootFold Q V W Z) (qmul (radiusPoint two one) (rootContribution Q V W Z (length R))))
        (refinedWindow K y h q S H U m X p) (A*D+E*B) (B*D) := by
  let T := S*refinementMultiplier S b
  let L := paidReport (T*T+M)
  exact returned_refined_window_at_later_report K y h q J L S H U b M f hy hh hq hS hU hH (le_refl L)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPaidBareEulerWindow
