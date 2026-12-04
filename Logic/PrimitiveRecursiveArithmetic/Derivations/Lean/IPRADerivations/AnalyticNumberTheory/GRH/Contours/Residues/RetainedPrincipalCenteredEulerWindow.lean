import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCenteredContour
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightPaidBareEulerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightCofinalBareEulerWindow

/-! The principal contour and the literal Euler window evaluated at one original report. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCenteredEulerWindow

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (qsub qnegative distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueFold)
open RetainedRootSignedResidual (correctedTableValue)
open RetainedContourAppendPoint (appendPoint)
open PrincipalPoleContourGuards (pole)
open RetainedPrincipalCenteredContour (normalized_right_against_center)
open RetainedPrincipalPoleCenter (center)
open RetainedRightContourKernelError (phaseBudget)
open RetainedPerronTurnNormalization (normalizeContour full_turn_lower)
open CharacterMachinFullTurnName (fullTurnName)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open PrincipalTaylorSplit (roots)
open PrincipalRightFiniteEulerReport (paidReport)
open PrincipalRightFiniteEulerScale (refinementMultiplier refined_cutoff_fits)
open PrincipalRightLiteralPrefix (sourceWeightClock)
open PrincipalRightRefinedBareEulerRow (refinedRowNumerator refinedRowDenominator refined_row_denominator_positive)
open PrincipalRightRefinedBareEulerWindow (refinedWindow)
open PrincipalRightUniformSplitTransfer (splitTransferCost)
open PrincipalRightPaidBareEulerWindow (returned_refined_window_at_later_report)
open PrincipalRightCofinalBareEulerWindow (earlyReport corrected_window_against_cofinal_bare)
open PrincipalRightCofinalReport (reportLength)
open PrincipalRightUniformReportQuotient (quotientStage)
open RetainedRightContourValueTransfer (weightDenominator weightNumerator weight_denominator_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem normalized_distance (v z A B E D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded A B E D) :
    Γ ⊢[PRAAx] distanceBounded (normalizeContour v z A) (normalizeContour v z B) E D := by
  let turn := ap2 fullTurnName v z
  let inv := reciprocal turn
  have cap := GaussianRationalLowerBounds.inverse_bound turn one one (le_refl one) (le_refl one)
    (full_turn_lower (Γ := Γ) v z)
  exact GaussianRationalRoundedPower.multiply_distance_bound inv (qnegative A) (qnegative B) E D hD cap
    (GaussianNamedDifference.negative_distance A B E D hD h)

/-- The actual principal bare Euler window on this refined contour is within
its literal right-window error and the centered contour error of the original
other edges and selected root sum. All terms use the same original report L. -/
theorem centered_euler_window_at_later_report (v z K y h q J L S X U F H E D b M f : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let R := roots q J (reportSplitStage q J L)
    let Q := appendPoint R (pole J)
    let S' := F*S
    let X' := F*X
    let U' := F*U
    let mesh := S'*refinementMultiplier S' b
    let cutoff := succ (pred (mesh*mesh))
    let p := sourceWeightClock q J L mesh+f
    let m := refinementMultiplier S' b
    let A := (two*H)*((num 3*phaseBudget y h)*splitTransferCost q J)
    let B := num 6*h*unit (succ (reportSplitStage q J L))
    let er := (two*U')*(weightNumerator y h*refinedRowNumerator q J L mesh cutoff p mesh)
    let dr := weightDenominator h S'*refinedRowDenominator q J L mesh cutoff p mesh
    let ec := A*dr+er*B
    let dc := B*dr
    let d := (two*h)*unit K
    let V := rowCount S' X'
    let BV := RetainedHorizontalContourFold.queryRows J S' X' zero U'
    let BW := RetainedHorizontalContourFold.weightRows K y h S' X' zero U'
    let TV := RetainedHorizontalContourFold.queryRows J S' X' U' zero
    let TW := RetainedHorizontalContourFold.weightRows K y h S' X' U' zero
    let LV := RetainedLeftContourFold.queryRows J S' X' U'
    let LW := RetainedLeftContourFold.weightRows K y h S' X' U'
    let correction (V weights N : PTm n) := qsub (perRootFold Q V weights N)
      (qmul (radiusPoint two one) (rootContribution Q V weights N (length R)))
    let bottom := correction BV BW V
    let top := correction TV TW V
    let left := correction LV LW (two*U')
    let side := qmul (reciprocal (ap2 fullTurnName v z)) (qsub (qsub bottom top) left)
    (Γ ⊢[PRAAx] le (paidReport (mesh*mesh+M)) L) →
    (Γ ⊢[PRAAx] crossingBit J S X U (entry Q (length R)) ≐ one) →
    (Γ ⊢[PRAAx] distanceBounded (correctedTableValue (v+num 3) K y h J S X U F H Q (length R)) qzero E D) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour v z (refinedWindow K y h q S' H U' m cutoff p))
      (qsub side (qsub (residueFold K y h J S X U R) (center y h)))
      (ec*(D*d)+(E*d+phaseBudget y h*D)*dc) (dc*(D*d))) := by
  intro R Q S' X' U' mesh cutoff p m A B er dr ec dc d V BV BW TV TW LV LW correction bottom top left side
    hPay hit near
  let right := correction (windowQueries J S' H U') (windowWeights K y h S' H U') (two*U')
  let euler := refinedWindow K y h q S' H U' m cutoff p
  let centered := qsub side (qsub (residueFold K y h J S X U R) (center y h))
  have hS' : Γ ⊢[PRAAx] le one S' := positive_product _ _ hF hS
  have hU' : Γ ⊢[PRAAx] le U' (S'*H) :=
    le_congr (.eqRefl _) (mul_assoc F S H).eqSymm (mul_le_mul_left F hU)
  have hmesh : Γ ⊢[PRAAx] le one mesh := (refined_cutoff_fits S' b hS').andE₂.andE₁
  have hB : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive _)
  have hDr : Γ ⊢[PRAAx] le one dr :=
    positive_product _ _ (weight_denominator_positive h S' hh hS')
      (refined_row_denominator_positive q J L mesh cutoff p mesh hmesh (Common.one_le_succ _) hmesh)
  have hDc : Γ ⊢[PRAAx] le one dc := positive_product _ _ hB hDr
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ (positive_product _ _ (Common.one_le_succ one) hh) (unit_positive K)
  have paid := returned_refined_window_at_later_report K y h q J L S' H U' b M f hy hh hq hS' hU' hH hPay
  have raw : Γ ⊢[PRAAx] distanceBounded right euler ec dc := paid.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have first : Γ ⊢[PRAAx] distanceBounded (normalizeContour v z euler) (normalizeContour v z right) ec dc :=
    normalized_distance v z euler right ec dc hDc (distance_symmetric right euler ec dc hDc raw)
  have second : Γ ⊢[PRAAx] distanceBounded (normalizeContour v z right) centered (E*d+phaseBudget y h*D) (D*d) :=
    normalized_right_against_center v z K y h J S X U F H R E D hy hh hF hD hit near
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hDc (positive_product _ _ hD hd) first second

/-- With the original contour chosen at L, the later clock is computed on its
fixed right mesh. This preserves the original side folds and crossed-root sum. -/
theorem centered_euler_window_at_cofinal_report (v z K y h q J L S X U F H E D b M f r : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hL : Γ ⊢[PRAAx] le (earlyReport r q J y h H) L) :
    let R := roots q J (reportSplitStage q J L)
    let Q := appendPoint R (pole J)
    let S' := F*S
    let X' := F*X
    let U' := F*U
    let mesh := S'*refinementMultiplier S' b
    let cutoff := succ (pred (mesh*mesh))
    let N := mesh*mesh+M+(reportLength (quotientStage q J r H)+L)
    let L' := paidReport N
    let p := sourceWeightClock q J L' mesh+f
    let m := refinementMultiplier S' b
    let A := one+(two*H)*weightNumerator y h
    let B := (num 6*h)*unit r
    let er := (two*U')*(weightNumerator y h*refinedRowNumerator q J L' mesh cutoff p mesh)
    let dr := weightDenominator h S'*refinedRowDenominator q J L' mesh cutoff p mesh
    let ec := A*dr+er*B
    let dc := B*dr
    let d := (two*h)*unit K
    let V := rowCount S' X'
    let BV := RetainedHorizontalContourFold.queryRows J S' X' zero U'
    let BW := RetainedHorizontalContourFold.weightRows K y h S' X' zero U'
    let TV := RetainedHorizontalContourFold.queryRows J S' X' U' zero
    let TW := RetainedHorizontalContourFold.weightRows K y h S' X' U' zero
    let LV := RetainedLeftContourFold.queryRows J S' X' U'
    let LW := RetainedLeftContourFold.weightRows K y h S' X' U'
    let correction (V weights N : PTm n) := qsub (perRootFold Q V weights N)
      (qmul (radiusPoint two one) (rootContribution Q V weights N (length R)))
    let bottom := correction BV BW V
    let top := correction TV TW V
    let left := correction LV LW (two*U')
    let side := qmul (reciprocal (ap2 fullTurnName v z)) (qsub (qsub bottom top) left)
    (Γ ⊢[PRAAx] crossingBit J S X U (entry Q (length R)) ≐ one) →
    (Γ ⊢[PRAAx] distanceBounded (correctedTableValue (v+num 3) K y h J S X U F H Q (length R)) qzero E D) →
    (Γ ⊢[PRAAx] distanceBounded (normalizeContour v z (refinedWindow K y h q S' H U' m cutoff p))
      (qsub side (qsub (residueFold K y h J S X U R) (center y h)))
      (ec*(D*d)+(E*d+phaseBudget y h*D)*dc) (dc*(D*d))) := by
  intro R Q S' X' U' mesh cutoff N L' p m A B er dr ec dc d V BV BW TV TW LV LW correction bottom top left side
    hit near
  let right := correction (windowQueries J S' H U') (windowWeights K y h S' H U') (two*U')
  let euler := refinedWindow K y h q S' H U' m cutoff p
  let centered := qsub side (qsub (residueFold K y h J S X U R) (center y h))
  have hS' : Γ ⊢[PRAAx] le one S' := positive_product _ _ hF hS
  have hU' : Γ ⊢[PRAAx] le U' (S'*H) :=
    le_congr (.eqRefl _) (mul_assoc F S H).eqSymm (mul_le_mul_left F hU)
  have hmesh : Γ ⊢[PRAAx] le one mesh := (refined_cutoff_fits S' b hS').andE₂.andE₁
  have hB : Γ ⊢[PRAAx] le one B :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 5)) hh) (unit_positive r)
  have hDr : Γ ⊢[PRAAx] le one dr :=
    positive_product _ _ (weight_denominator_positive h S' hh hS')
      (refined_row_denominator_positive q J L' mesh cutoff p mesh hmesh (Common.one_le_succ _) hmesh)
  have hDc : Γ ⊢[PRAAx] le one dc := positive_product _ _ hB hDr
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ (positive_product _ _ (Common.one_le_succ one) hh) (unit_positive K)
  have paid := corrected_window_against_cofinal_bare K y h q J L S' H U' b M f r hy hh hq hS' hU' hH hL
  have raw : Γ ⊢[PRAAx] distanceBounded right euler ec dc := paid.andE₂
  have first : Γ ⊢[PRAAx] distanceBounded (normalizeContour v z euler) (normalizeContour v z right) ec dc :=
    normalized_distance v z euler right ec dc hDc (distance_symmetric right euler ec dc hDc raw)
  have second : Γ ⊢[PRAAx] distanceBounded (normalizeContour v z right) centered (E*d+phaseBudget y h*D) (D*d) :=
    normalized_right_against_center v z K y h J S X U F H R E D hy hh hF hD hit near
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hDc (positive_product _ _ hD hd) first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCenteredEulerWindow
