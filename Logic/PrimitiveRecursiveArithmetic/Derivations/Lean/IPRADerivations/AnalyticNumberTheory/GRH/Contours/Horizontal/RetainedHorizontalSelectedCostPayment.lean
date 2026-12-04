import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCostAggregation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge

/-! Transport the selected occurrence cost comparison to the original
common rectangle, preserving its stored root mask and refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedCostPayment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (positive_product)
open RetainedHorizontalCostBudget (costScore costLimit)
open RetainedHorizontalCostFold (diskCount sideTotal)
open RetainedHorizontalMarkSearch (findMark find_mark_accepted)
open RetainedHorizontalPassingMark (accepts quadratureCount valueRounding)
open RetainedHorizontalReportCharge (denominator lowerNumerator upperNumerator denominator_positive)
open RetainedHorizontalReportCostAggregation (marked_selected_cost_le_report)
open RetainedHorizontalReturnedCost (selectedPoleCost)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (queryRows)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator count_le_common_charge)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original accepted score pays either marked sum of rounded costs,
with the exact common outward-rounded logarithmic charge. -/
theorem report_side_cost_le (q J R a c b : PTm n) (top : Bool)
    (accepted : Γ ⊢[PRAAx] accepts q J R a c b) :
    let m := if top then a else c
    let Q := quadratureCount R
    let W := valueRounding R
    Γ ⊢[PRAAx] le (chargeDenominator*sideTotal J R m b Q W top)
      (num 4115*Q*W*chargeNumerator q J) := by
  let P : PTm n := chargeDenominator
  let B := denominator q J P
  let L := lowerNumerator q J P
  let U := upperNumerator q J P
  let V := chargeNumerator q J
  let Q := quadratureCount R
  let W := valueRounding R
  let G := safetyDenominator R
  let csum := diskCount J R a true+diskCount J R c false
  let t := sideTotal J R a b Q W true
  let d := sideTotal J R c b Q W false
  let T := t+d
  let m := if top then a else c
  let s := sideTotal J R m b Q W top
  have hB : Γ ⊢[PRAAx] le one B := denominator_positive q J P (Common.one_le_succ (num 15))
  have split : Γ ⊢[PRAAx] le s T := by
    cases top
    · exact le_add_left d t
    · exact le_add_right t d
  have score : Γ ⊢[PRAAx] le (costScore Q W G B U csum T) (costLimit Q W L) := accepted
  have subtotal : Γ ⊢[PRAAx] le (num 28*(B*s)) (costLimit Q W L) := by
    have low := mul_le_mul_left (num 28) (mul_le_mul_left B split)
    exact le_trans low (le_trans (mul_le_mul_left (num 28)
      (le_add_left (B*T) ((num 1700*U+num 4*B)*Q*W)))
      (le_trans (le_add_right _ (num 49*B*csum*G*G*W)) score))
  have admissible : Γ ⊢[PRAAx] le (costLimit Q W L) (num 28*(num 4115*Q*W*L)) := by
    unfold costLimit
    have coefficient : Γ ⊢[PRAAx] le (num 115200) (num 115220) :=
      le_of_eq_add (d := num 20) (by ipra_ring)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (L*Q*W) coefficient)
  have unscaled := Common.mul_cancel_le (Common.one_le_succ (num 27)) (le_trans subtotal admissible)
  have below : Γ ⊢[PRAAx] le L U := le_add_right L _
  have round : Γ ⊢[PRAAx] lt (P*U) (B*V) := Division.lt_mul_succ_quo (Common.pos_of_one_le hB)
  have scaledL : Γ ⊢[PRAAx] le (P*L) (B*V) :=
    le_trans (mul_le_mul_left P below) (le_of_lt round)
  have pay : Γ ⊢[PRAAx] le (B*(P*s)) (B*(num 4115*Q*W*V)) := by
    have left : Γ ⊢[PRAAx] le (B*(P*s)) ((num 4115*Q*W)*(P*L)) :=
      le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left P unscaled)
    exact le_trans left (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 4115*Q*W) scaledL))
  exact Common.mul_cancel_le hB pay

/-- The rounded cost of the selected occurrences on either actual
refined horizontal edge is paid by the original report score and count. -/
theorem marked_selected_cost_paid (q J R N a atop abot A : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R))
    (hc : let m := if top then atop else abot
      Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R m top) (num 45*upperNumerator q J (num 16))) :
    let b := findMark q J R atop abot
    let m := if top then atop else abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let W := valueRounding R
    Γ ⊢[PRAAx] le (chargeDenominator*selectedPoleCost J R m V (rowCount S L) W (safetyDenominator R) top)
      (num 7360*S*W*chargeNumerator q J) := by
  intro b m M S L U V W
  let P : PTm n := chargeDenominator
  let Q := quadratureCount R
  let X := chargeNumerator q J
  let D := diskCount J R m top
  let T := sideTotal J R m b Q W top
  let F := num 7*(A*two*N)
  have hw : Γ ⊢[PRAAx] le one W := Common.one_le_succ (length R)
  have mark := find_mark_accepted q J R atop abot hb
  have side : Γ ⊢[PRAAx] le (P*T) (num 4115*Q*W*X) := report_side_cost_le q J R atop abot b top mark.andE₂.andE₂
  have cnt : Γ ⊢[PRAAx] le (P*D) (num 45*X) := count_le_common_charge q J D hc
  have round : Γ ⊢[PRAAx] le (P*(Q*(two*D))) (num 90*Q*W*X) := by
    have first := mul_le_mul_left (two*Q) cnt
    have second := mul_le_mul_left (num 90*Q*X) hw
    exact le_trans (le_congr (by ipra_ring) (by ipra_ring) first)
      (le_congr (Common.mul_one_right _) (by ipra_ring) second)
  have both : Γ ⊢[PRAAx] le (P*(T+Q*(two*D))) (num 4205*Q*W*X) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add₂ side round)
  have transport := mul_le_mul_left P (marked_selected_cost_le_report q J R N a m atop abot A top hA hN hL hb)
  have grouping : Γ ⊢[PRAAx] P*(F*(T+Q*(two*D))) ≐ F*(P*(T+Q*(two*D))) := by ipra_ring
  have scaled := le_trans (le_congr (.eqRefl _) grouping transport) (mul_le_mul_left F both)
  have qRead := RetainedHorizontalCostGridBounds.quadrature_count_eq_height_divisions (Γ := Γ) R
  have convert : Γ ⊢[PRAAx] F*(num 4205*Q*W*X) ≐ num 58870*(A*N*M*W*X) :=
    (congrMul (.eqRefl F) (congrMul (congrMul (congrMul (.eqRefl _) qRead) (.eqRefl W)) (.eqRefl X))).eqTrans
      (by unfold F; ipra_ring)
  have pay : Γ ⊢[PRAAx] le (F*(num 4205*Q*W*X)) (num 7360*S*W*X) := by
    have bnd : Γ ⊢[PRAAx] le (num 58870) (num 58880) :=
      le_of_eq_add (d := num 10) (by ipra_ring)
    exact le_congr convert.eqSymm (by unfold S meshDenominator; ipra_ring)
      (mul_le_mul_right (A*N*M*W*X) bnd)
  exact le_trans scaled pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedCostPayment
