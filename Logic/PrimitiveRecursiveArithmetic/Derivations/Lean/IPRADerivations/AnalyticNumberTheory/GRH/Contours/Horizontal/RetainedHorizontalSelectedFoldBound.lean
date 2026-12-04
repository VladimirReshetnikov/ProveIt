import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedCostPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSharpExteriorFold

/-! Pay the exact selected-root fold on either edge of the shared
marked report rectangle. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedFoldBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open RetainedContourGuardScaling (height_guard_scale)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedHorizontalContourGeometry (rowCount top_span bottom_span)
open RetainedHorizontalCostFold (diskCount)
open RetainedHorizontalMarkedResidual (height_mesh_positive safety_positive marked_height_guards)
open RetainedHorizontalMarkSearch (findMark)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalReportCharge (denominator upperNumerator)
open RetainedHorizontalReturnedCost (selectedFold selectedPoleCost selected_horizontal_fold_cost_bound horizontal_weight_bounds)
open RetainedHorizontalSelectedCostPayment (marked_selected_cost_paid)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedHeightClearance (height_guard_congr)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Cancel the common mesh size and the same rounded-value denominator
after paying the selected part by the report mark. -/
theorem selected_fold_bound (p y h q J R N a atop abot A : PTm n) (top : Bool)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hJ : Γ ⊢[PRAAx] le one J)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R))
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hc : let m := if top then atop else abot
      Γ ⊢[PRAAx] le (denominator q J (num 16)*diskCount J R m top) (num 45*upperNumerator q J (num 16))) :
    let b := findMark q J R atop abot
    let m := if top then atop else abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let tpos := if top then U else zero
    let tneg := if top then zero else U
    let V := queryRows J S L tpos tneg
    let B := weightRows p y h S L tpos tneg
    Γ ⊢[PRAAx] bounded (selectedFold J R m V B (rowCount S L) top)
      (num 22080*chargeNumerator q J*(pw (y+h) (num 3)+pw y (num 3))) (chargeDenominator*(h*(J*J))) := by
  intro b m M S L U tpos tneg V B
  let S₀ := meshDenominator N M
  let U₀ := heightNumerator J N M b
  let W := valueRounding R
  let G := safetyDenominator R
  let Z := pw (y+h) (num 3)+pw y (num 3)
  let K := num 3*Z
  let E := h*(J*J)
  let D := S*E
  let P : PTm n := chargeDenominator
  let X := chargeNumerator q J
  let C := selectedPoleCost J R m V (rowCount S L) W G top
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA (positive_product _ _
    (positive_product _ _ (Common.one_le_succ (num 7)) hN) (height_mesh_positive R))
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hh (positive_product _ _ hJ hJ)
  have hD := positive_product _ _ hS hE
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ (length R)
  have hG := safety_positive (Γ := Γ) R
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have original := marked_height_guards q J R atop abot N hb
  have bottom := height_guard_congr R S (A*zero) U zero U G (mul_zero A) (.eqRefl U)
    (height_guard_scale A R S₀ zero U₀ one G original.andE₁)
  have upper := height_guard_congr R S U (A*zero) U zero G (.eqRefl U) (mul_zero A)
    (height_guard_scale A R S₀ U₀ zero one G original.andE₂)
  have guard : Γ ⊢[PRAAx] heightGuard R S tpos tneg one G := by
    cases top
    · exact bottom
    · exact upper
  have floor : Γ ⊢[PRAAx] le (S*J) U :=
    le_congr (mul_assoc A S₀ J).eqSymm (.eqRefl U)
      (mul_le_mul_left A (selected_height_interval J N M b hb).andE₁)
  have height : Γ ⊢[PRAAx] le (S*J) (ad tpos tneg) := by
    cases top
    · exact le_congr (.eqRefl _) (bottom_span U).eqSymm floor
    · exact le_congr (.eqRefl _) (top_span U).eqSymm floor
  have weight := horizontal_weight_bounds p y h S J L tpos tneg hy hh hS hJ height
  have bound := selected_horizontal_fold_cost_bound p y h R J m S L tpos tneg W G K D top hS hW hG hD guard weight
  have paid : Γ ⊢[PRAAx] le (P*C) (num 7360*S*W*X) := marked_selected_cost_paid q J R N a atop abot A top hA hN hL hb hc
  have fit : Γ ⊢[PRAAx] le ((K*C)*(P*E)) ((num 22080*X*Z)*(D*W)) :=
    le_congr (by ipra_ring) (by unfold K D; ipra_ring) (mul_le_mul_left (K*E) paid)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD hW) (positive_product _ _ hP hE) fit bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedFoldBound
