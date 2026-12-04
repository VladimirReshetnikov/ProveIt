import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedFoldBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalChargePayment

/-! The exact signed combination of the returned top and bottom
horizontal folds on the original common rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportFoldBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT)
open RetainedHorizontalChargePayment (selected_payment_at_report sharp_exterior_payment_at_report)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalCostFold (diskCount)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open RetainedHorizontalReturnedCost (selectedFold exteriorFold returned_fold_disk_partition)
open RetainedHorizontalSelectedDiskScorerCap (principalRoots nonprincipalRoots)
open RetainedHorizontalSelectedFoldBound (selected_fold_bound)
open RetainedHorizontalSharpExteriorFold (markedExteriorBound principal_marked_sharp_exterior_bound
  nonprincipal_marked_sharp_exterior_bound)
open RetainedHorizontalSharpExteriorRow (principal_disk_count nonprincipal_disk_count)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourRootSum (perRootFold)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The returned pole fold of an original report horizontal edge,
with the common denominator and the first computed signed mark. -/
def markedEdge (p q y R N a A : PTm n) (top : Bool) : PTm n :=
  let J := reportJT q y
  let h := reportHT y
  let m := reportHeightDivisions R
  let b := findMark q J R (radiusMark J R true) (radiusMark J R false)
  let S := A*meshDenominator N m
  let L := A*leftNumerator N m a
  let U := A*heightNumerator J N m b
  let up := if top then U else zero
  let down := if top then zero else U
  perRootFold R (queryRows J S L up down) (weightRows p y h S L up down) (rowCount S L)

private theorem report_j_positive (q y : PTm n) : Γ ⊢[PRAAx] le one (reportJT q y) :=
  le_trans (le_trans (Common.one_le_succ (num 9)) (le_add_left (num 10) (reportHT y))) (le_add_right _ _)

private theorem left_inside (R N a A : PTm n) (ha : Γ ⊢[PRAAx] le a N) :
    let M := reportHeightDivisions R
    Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)) := by
  intro M
  have near := add_le_add_left (two*N) ha
  have far : Γ ⊢[PRAAx] le (two*N+N) (num 16*N) :=
    le_of_eq_add (d := num 13*N) (by ipra_ring)
  exact le_congr (by unfold leftNumerator; ipra_ring) (by unfold meshDenominator; ipra_ring)
    (mul_le_mul_left (A*M) (le_trans near far))

/-- The original selected and exterior pieces sum to at most three
eighths on either edge, on the same literal mesh at the same clock. -/
theorem marked_edge_bound (p q y R N a A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one (reportHT y))
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (mark : let J := reportJT q y
      Γ ⊢[PRAAx] le (findMark q J R (radiusMark J R true) (radiusMark J R false)) (reportHeightDivisions R))
    (count : let J := reportJT q y
      Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R (radiusMark J R top) top)
        (num 45*upperNumerator q J (num 16)))
    (ext : Γ ⊢[PRAAx] markedExteriorBound p y (reportHT y) q (reportJT q y) R N a A top) :
    Γ ⊢[PRAAx] bounded (markedEdge p q y R N a A top) (num 3) (num 8) := by
  let J := reportJT q y
  let h := reportHT y
  let m := reportHeightDivisions R
  let atop := radiusMark J R true
  let abot := radiusMark J R false
  let r := radiusMark J R top
  let b := findMark q J R atop abot
  let S := A*meshDenominator N m
  let L := A*leftNumerator N m a
  let U := A*heightNumerator J N m b
  let up := if top then U else zero
  let down := if top then zero else U
  let V := queryRows J S L up down
  let W := weightRows p y h S L up down
  let T := rowCount S L
  let F := selectedFold J R r V W T top
  let G := exteriorFold J R r V W T top
  let X := chargeNumerator q J
  let Z := pw (y+h) (num 3)+pw y (num 3)
  let D := chargeDenominator*(h*(J*J))
  have hJ := report_j_positive (Γ := Γ) q y
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ hh (positive_product _ _ hJ hJ))
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have selected : Γ ⊢[PRAAx] bounded F (num 22080*X*Z) D := by
    cases top <;> exact selected_fold_bound p y h q J R N a atop abot A _ hy hh hJ hA hN mark
      (left_inside R N a A ha) count
  have sPay : Γ ⊢[PRAAx] le (num 4*(num 22080*X*Z)) D := selected_payment_at_report q y hh
  have ePay : Γ ⊢[PRAAx] le (num 8*(num 5100*X*Z)) D := sharp_exterior_payment_at_report q y hh
  have payS : Γ ⊢[PRAAx] le ((num 22080*X*Z)*num 8) (two*D) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left two sPay)
  have payE : Γ ⊢[PRAAx] le ((num 5100*X*Z)*num 8) (one*D) :=
    le_congr (by ipra_ring) (one_mul D).eqSymm ePay
  have sBound := bounded_radius_mono F _ _ two (num 8) hD h8 payS selected
  have eBound := bounded_radius_mono G _ _ one (num 8) hD h8 payE ext
  exact bound_congr (returned_fold_disk_partition J R r V W T top).eqSymm
    (by ipra_ring) (.eqRefl _) (bounded_sum_same F G two one (num 8) h8 sBound eBound)

/-- Each literal nonprincipal horizontal edge satisfies the original
unit allocation, with both disk radii and the common mark computed. -/
theorem nonprincipal_marked_edge_bound (p q ordinal y k N a A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one (reportHT y))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    let J := reportJT q y
    let R := nonprincipalRoots q ordinal J k
    Γ ⊢[PRAAx] bounded (markedEdge p q y R N a A top) (num 3) (num 8) := by
  intro J R
  exact marked_edge_bound p q y R N a A top hy hh hA hN ha
    (RetainedNonprincipalCircleCap.actual_nonprincipal_mark q ordinal J k hq ho hk).andE₁
    (nonprincipal_disk_count q ordinal J k top hq ho hk)
    (nonprincipal_marked_sharp_exterior_bound p y (reportHT y) q ordinal J k N a A top
      hy hh hq (report_j_positive q y) ho hk hA hN (left_inside R N a A ha))

/-- Both horizontal nonprincipal folds combine with the orientation of
the common rectangle, leaving one quarter of the unit error budget. -/
theorem nonprincipal_marked_horizontal_bound (p q ordinal y k N a A : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one (reportHT y))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    let R := nonprincipalRoots q ordinal (reportJT q y) k
    Γ ⊢[PRAAx] bounded (qsub (markedEdge p q y R N a A false) (markedEdge p q y R N a A true))
      (num 6) (num 8) := by
  intro R
  let l := markedEdge p q y R N a A false
  let u := markedEdge p q y R N a A true
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have lo := nonprincipal_marked_edge_bound p q ordinal y k N a A false hy hh hq ho hk hA hN ha
  have up := nonprincipal_marked_edge_bound p q ordinal y k N a A true hy hh hq ho hk hA hN ha
  exact bound_congr (.eqRefl (qsub l u)) (by ipra_ring) (.eqRefl _)
    (bounded_sum_same l _ (num 3) (num 3) (num 8) h8 lo (bounded_negative u _ _ h8 up))

/-- The principal returned occurrences satisfy the same estimate on
either report edge, prior to adding the fixed pole correction. -/
theorem principal_marked_edge_bound (p q y cut N a A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one (reportHT y))
    (hq : Γ ⊢[PRAAx] le one q) (hl : Γ ⊢[PRAAx] le (num 8) cut)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N) :
    let J := reportJT q y
    let R := principalRoots q J cut
    Γ ⊢[PRAAx] bounded (markedEdge p q y R N a A top) (num 3) (num 8) := by
  intro J R
  exact marked_edge_bound p q y R N a A top hy hh hA hN ha
    (RetainedPrincipalCircleCap.actual_principal_mark q J cut hq hl).andE₁
    (principal_disk_count q J cut top hq hl)
    (principal_marked_sharp_exterior_bound p y (reportHT y) q J cut N a A top
      hy hh hq (report_j_positive q y) hl hA hN (left_inside R N a A ha))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportFoldBound
