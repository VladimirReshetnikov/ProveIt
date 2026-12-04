import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalScheduledRootResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.PrincipalPoleContourGuards
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourAppendPoint

/-! The principal contour uses the original ordered roots and gives the pole at one weight minus one. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalScheduledPoleResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalPoleContourGuards (pole pole_canonical pole_crosses pole_height_clearances pole_real_clearance pole_right_ne)
open PrincipalScheduledRootResidual (principal_roots_canonical crossed_clearance)
open RetainedContourAppendPoint (appendPoint append_point_length append_point_last append_point_canonical
  append_height_guard append_real_guard rightAvoids append_right_avoids clearance_of_right_avoids)
open RetainedContourStrictCrossing (right_ne_of_clearance)
open RetainedHorizontalContourClearance (heightGuard rootGapDenominator)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedInteriorRootSquare (realPositive realNegative)
open RetainedLeftBinMask (mask dataTable)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedPrincipalLeftBinMark (principalRoots computed_principal_left_mark)
open RetainedHorizontalMarkedResidual (marked_height_guards height_mesh_positive left_mesh_positive)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_window)
open RetainedSignedRectangleClock (selected_left_at_least_quarter)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit meshDenominator leftNumerator heightNumerator)
open RetainedRootPhaseSchedule (clock)
open RetainedRootSignedResidual (correctedTableValue corrected_table_residual_of_occurrences)
open RetainedScheduledContourResidual (crossedRightClearance height_guard_widen real_guard_widen
  scheduled_occurrences_of_crossed_clearance)
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock scale_factor_positive)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedVerticalContourClearance (realGuard realGapNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem right_avoids_of_clearance (R J S X U T E : PTm n)
    (hT : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] crossedRightClearance R J S X U T E) :
    Γ ⊢[PRAAx] rightAvoids R J S X U := by
  refine .allI (.impI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  let Δ := (crossingBit (s J) (s S) (s X) (s U) r ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  have gap : Δ ⊢[PRAAx] le (one*rootGapDenominator (s T) r)
      (s E*realGapNumerator (s J) (two*s T) (s T) r) :=
    (h.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  exact right_ne_of_clearance (s J) (s T) (s E) r (Order.shift_one_le hT).wk.wk gap

/-- The original three coarse side gaps suffice after adding the fixed pole.
The same exact clocks govern all occurrences, and the final occurrence has
sign minus one and a passing residue mask. -/
theorem scheduled_pole_residual (y h q J L H S X U E D z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le (two*X) S) (hlo : Γ ⊢[PRAAx] le S (num 4*X))
    (hUlo : Γ ⊢[PRAAx] le S U) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hE : Γ ⊢[PRAAx] le two E) (hD : Γ ⊢[PRAAx] le one D) :
    let R := principalRoots q J L
    let Q := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U Q
    let V := succ ((length Q+two)*two*D)
    let W := E+commonDenominator Q
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V Q
    let K := sampleClock C p B H J y h V Q S
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J X S one E) →
    (Γ ⊢[PRAAx] distanceBounded
      (correctedTableValue (clock C V+num 3) K y h J S X U A H Q (length R)) qzero one D ⋏
        (crossingBit J S X U (entry Q (length R)) ≐ one)) := by
  intro R Q B C V W p A K hb ht hl
  let P := pole J
  have hXS : Γ ⊢[PRAAx] le X S :=
    le_trans (le_congr (.eqRefl X) (by ipra_ring) (le_add_right X X)) hX
  have hX2 : Γ ⊢[PRAAx] le X (two*S) :=
    le_trans hXS (le_congr (.eqRefl S) (by ipra_ring) (le_add_right S S))
  have hE1 := le_trans le_one_two hE
  have can := append_point_canonical R P (principal_roots_canonical q J L hq hL) (pole_canonical J)
  have hB : Γ ⊢[PRAAx] le (y+h) (unit B) := (binary_length_correct _).andE₁
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_succ _
  have hA : Γ ⊢[PRAAx] le one A := scale_factor_positive C p B H J y h V Q
  have grow : Γ ⊢[PRAAx] le E W := le_add_right _ _
  have hW := le_trans hE1 grow
  have pHeight := pole_height_clearances J S U E hUlo hE1
  have bw := height_guard_widen Q S zero U E W (append_height_guard R P S zero U E hb pHeight.andE₂) grow
  have tw := height_guard_widen Q S U zero E W (append_height_guard R P S U zero E ht pHeight.andE₁) grow
  have lw := real_guard_widen Q J X S E W (append_real_guard R P J X S E hl (pole_real_clearance J X S E hX hE)) grow
  have avoid : Γ ⊢[PRAAx] rightAvoids R J S X U :=
    right_avoids_of_clearance R J S X U S (E+commonDenominator R) hS
      (crossed_clearance q J L S X U H S E hq hL hH hS hU)
  have right := clearance_of_right_avoids Q J S X U (A*S) E
    (append_right_avoids R P J S X U avoid (pole_right_ne J))
  have col := scheduled_occurrences_of_crossed_clearance y h B W H J S X U Q z V hy hh hB hS hX2 hlo hU
    hW hV can bw tw lw right
  have hi : Γ ⊢[PRAAx] lt (length R) (length Q) :=
    le_congr (.eqRefl _) (append_point_length R P).eqSymm (le_refl _)
  have out := corrected_table_residual_of_occurrences (clock C V) z K y h J S X U A H Q (length R)
    two V hA hV hi col
  have mask : Γ ⊢[PRAAx] crossingBit J S X U (entry Q (length R)) ≐ crossingBit J S X U P := by
    ipra_congr (crossingBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,.eqRefl S,.eqRefl X,.eqRefl U,append_point_last R P] using [subst_crossingBit]
  exact .andI (distance_radius_mono _ qzero _ V one D hV hD
    (le_congr (.eqRefl _) (one_mul V).eqSymm (le_succ_self _)) out)
    (mask.eqTrans (pole_crosses J S X U hXS))

/-- The computed principal pole residual keeps the original left score
weight breakpoint independent of the analytic chart height. -/
theorem computed_principal_pole_residual_weight_height (y h q J L H Hleft D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hD : Γ ⊢[PRAAx] le one D) :
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J Hleft R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J Hleft R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := RetainedRadiusMark.radiusMark J R true
    let aBot := RetainedRadiusMark.radiusMark J R false
    let b := RetainedHorizontalMarkSearch.findMark q J R aTop aBot
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let Q := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U Q
    let V := succ ((length Q+two)*two*D)
    let W := E+commonDenominator Q
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V Q
    let K := sampleClock C p B H J y h V Q S
    Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      RetainedHorizontalPassingMark.accepts q J R aTop aBot b ⋏
      distanceBounded (correctedTableValue (clock C V+num 3) K y h J S X U A H Q (length R)) qzero one D ⋏
      (crossingBit J S X U (entry Q (length R)) ≐ one) := by
  intro R N M leftScore pTop pBot leftData leftBudget a aTop aBot b S X U E Q B C V W p A K
  have left := computed_principal_left_mark q J Hleft L y h hq hL
  have horizontal := actual_principal_mark q J L hq hL
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have hX : Γ ⊢[PRAAx] le (two*X) S := by
    have first := mul_le_mul_left two (mul_le_mul_right M (add_le_add_left (two*N) left.andE₁))
    apply le_trans first
    apply le_of_eq_add (d := two*N*M)
    dsimp only [S,meshDenominator]
    ipra_ring
  have hUlo : Γ ⊢[PRAAx] le S U := by
    have jm : Γ ⊢[PRAAx] le M (J*M) :=
      le_congr (one_mul M) (.eqRefl _) (mul_le_mul_right M hJ)
    exact le_congr (by dsimp only [S,meshDenominator]; ipra_ring) (.eqRefl _)
      (mul_le_mul_right (num 8*N) (le_trans jm (le_add_right (J*M) b)))
  have large : Γ ⊢[PRAAx] le (num 1024) E :=
    le_congr (by ipra_ring) (.eqRefl E) (mul_le_mul_left (num 1024) (Common.one_le_succ (length R)))
  have hE : Γ ⊢[PRAAx] le two E :=
    le_trans (le_of_eq_add (d := num 1022) (by ipra_ring)) large
  have geometry := selected_height_window J H N M b hJ hN hM horizontal.andE₁ hWin
  have guards := marked_height_guards q J R aTop aBot N horizontal.andE₁
  have residual := scheduled_pole_residual y h q J L H S X U E D zero hy hh hq hL hH
    hS hX (selected_left_at_least_quarter N M a) hUlo geometry.andE₂ hE hD
    guards.andE₁ guards.andE₂ left.andE₂.andE₁
  exact .andI left.andE₁ (.andI horizontal.andE₁ (.andI left.andE₂.andE₂ (.andI horizontal.andE₂.andE₂.andE₂ residual)))

/-- Schedule the signed principal contour at both original computed cost marks. -/
theorem computed_principal_pole_residual (y h q J L H D : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hJ : Γ ⊢[PRAAx] le one J) (hWin : Γ ⊢[PRAAx] le (succ J) H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hD : Γ ⊢[PRAAx] le one D) :
    let R := principalRoots q J L
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let leftScore := reportScoreBody mask chargeBody
    let pTop := dataTable J R (radiusTable J R true) true
    let pBot := dataTable J R (radiusTable J R false) false
    let leftData := reportScoreData J H R N chargeDenominator q pTop pBot
    let leftBudget := reportBudget chargeBody J H R q
    let a := RetainedLeftMarkAggregate.findMark leftScore leftData J R N leftBudget
    let aTop := RetainedRadiusMark.radiusMark J R true
    let aBot := RetainedRadiusMark.radiusMark J R false
    let b := RetainedHorizontalMarkSearch.findMark q J R aTop aBot
    let S := meshDenominator N M
    let X := leftNumerator N M a
    let U := heightNumerator J N M b
    let E := safetyDenominator R
    let Q := appendPoint R (pole J)
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U Q
    let V := succ ((length Q+two)*two*D)
    let W := E+commonDenominator Q
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V Q
    let K := sampleClock C p B H J y h V Q S
    Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      RetainedHorizontalPassingMark.accepts q J R aTop aBot b ⋏
      distanceBounded (correctedTableValue (clock C V+num 3) K y h J S X U A H Q (length R)) qzero one D ⋏
      (crossingBit J S X U (entry Q (length R)) ≐ one) :=
  computed_principal_pole_residual_weight_height y h q J L H H D hy hh hq hL hJ hWin hH hD

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalScheduledPoleResidual
