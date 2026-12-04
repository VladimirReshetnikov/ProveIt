import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightCrossingSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.RetainedPrincipalLeftBinMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkedResidual

/-! The exact scheduled contour contribution of the principal split roots. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalScheduledRootResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitCenter (report_split_success)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (positive_product qzero)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (canonicalCoefficients canonical_coefficient_at)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianTaylorSplitCore (returned_status returned_roots_canonical)
open PrincipalRightCrossingSeparation (crossed_root_right_ne)
open PrincipalTaylorSplit (source)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedHorizontalMarkedResidual (marked_height_guards safety_positive height_mesh_positive left_mesh_positive)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedInteriorRootSquare (realPositive realNegative)
open RetainedLeftBinMask (mask dataTable)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftComputedBinMask (radiusTable)
open RetainedLeftWeightedScore (reportScoreBody reportScoreData reportBudget)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots computed_principal_left_mark)
open RetainedPrincipalCircleCap (actual_principal_mark)
open RetainedRectangleRootSelection (crossingBit meshDenominator leftNumerator heightNumerator)
open RetainedRightCrossingSeparation (right_clearance_of_ne root_denominator_le_common)
open RetainedRootPhaseSchedule (clock)
open RetainedRootSignedResidual (tableValue table_residual_of_occurrences)
open RetainedScheduledContourResidual (precisionDenominator crossedRightClearance height_guard_widen
  real_guard_widen scheduled_occurrences_of_crossed_clearance subst_commonDenominator)
open RetainedScheduledOccurrenceContour (kernelPrecision scaleFactor sampleClock scale_factor_positive)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedSelectedSignedRectangleClock (selected_height_window)
open RetainedSignedRectangleClock (selected_left_at_least_quarter)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedVerticalContourClearance (realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem principal_roots_canonical (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) : Γ ⊢[PRAAx] canonicalCoefficients (principalRoots q J L) := by
  let t := reportSplitStage q J L
  let P := source q J (succ t)
  let B := horizon q J (succ t)
  let k := splitStage q J t
  have tag := (returned_status (Γ := Γ) P B k).eqSymm.eqTrans (report_split_success q J L hq hL)
  exact returned_roots_canonical P B k tag

/-- Only crossed principal occurrences need a right-side gap. The
common root denominator pays each of those gaps on the scheduled mesh. -/
theorem crossed_clearance (q J L S X U H T E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let R := principalRoots q J L
    Γ ⊢[PRAAx] crossedRightClearance R J S X U T (E+commonDenominator R) := by
  intro R
  refine .allI (.impI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let R' := principalRoots (s q) (s J) (s L)
  let r := entry (s R) i
  let Δ := (crossingBit (s J) (s S) (s X) (s U) r ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  have eq : s R = R' := by simp only [s,R,R',Syn.shift,subst_principalRoots]
  have h8 : Δ ⊢[PRAAx] le (num 8) (s L) := by
    simpa only [s,Syn.shift,PTm.subst_num] using (Order.shift_le hL).wk.wk
  have hHs : Δ ⊢[PRAAx] le (s H) (s J+num 8) := by
    simpa only [s,Syn.shift,PTm.subst_add,PTm.subst_num] using (Order.shift_le hH).wk.wk
  have hUs : Δ ⊢[PRAAx] le (s U) (s S*s H) := by
    simpa only [s,Syn.shift,PTm.subst_mul] using (Order.shift_le hU).wk.wk
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := .hyp1
  have live' := live
  rw [eq] at live'
  have can := canonical_coefficient_at R' i (principal_roots_canonical (s q) (s J) (s L)
    (Order.shift_one_le hq).wk.wk h8) live'
  have hit : Δ ⊢[PRAAx] crossingBit (s J) (s S) (s X) (s U) r ≐ one := .hyp0
  have hit' : Δ ⊢[PRAAx] crossingBit (s J) (s S) (s X) (s U) (entry R' i) ≐ one := by
    rw [← eq]
    exact hit
  have ne : Δ ⊢[PRAAx] neg (realPositive (s J) (entry R' i) ≐
      two*GaussianRationalL1.rawDen (entry R' i)+realNegative (entry R' i)) :=
    crossed_root_right_ne (s q) (s J) (s L) (s S) (s X) (s U) (s H) i
      (Order.shift_one_le hq).wk.wk h8 hHs (Order.shift_one_le hS).wk.wk hUs live' can hit'
  rw [← eq] at ne
  have paid := le_trans (root_denominator_le_common (s R) i live) (le_add_left (commonDenominator (s R)) (s E))
  have gap := right_clearance_of_ne (s J) (s T) (s E+commonDenominator (s R)) r paid ne
  simpa only [crossedRightClearance,Δ,s,Syn.shift,i,r,PTm.subst_add,subst_commonDenominator] using gap

/-- Schedule the original signed root-column tolerance with three coarse
edge guards and the checked principal right-edge margin. -/
theorem scheduled_root_residual_of_three_guards (y h q J L H S X U E D z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le X (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D) :
    let R := principalRoots q J L
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J X S one E) →
    (Γ ⊢[PRAAx] distanceBounded (tableValue (clock C V+num 3) K y h J (A*S) (A*X) (A*U) H R) qzero one D) := by
  intro R B C V W p A K hb ht hl
  have can := principal_roots_canonical q J L hq hL
  have hB : Γ ⊢[PRAAx] le (y+h) (unit B) := (binary_length_correct _).andE₁
  have hV : Γ ⊢[PRAAx] le one V := Common.one_le_succ _
  have hA : Γ ⊢[PRAAx] le one A := scale_factor_positive C p B H J y h V R
  have grow : Γ ⊢[PRAAx] le E W := le_add_right _ _
  have hW := le_trans hE grow
  have bw := height_guard_widen R S zero U E W hb grow
  have tw := height_guard_widen R S U zero E W ht grow
  have lw := real_guard_widen R J X S E W hl grow
  have right := crossed_clearance q J L S X U H (A*S) E hq hL hH hS hU
  have col := scheduled_occurrences_of_crossed_clearance y h B W H J S X U R z V hy hh hB hS hX hlo hU
    hW hV can bw tw lw right
  have out := table_residual_of_occurrences (clock C V) z K y h J S X U A H R two V hA hV col
  exact distance_radius_mono _ qzero _ V one D hV hD
    (le_congr (.eqRefl _) (one_mul V).eqSymm (le_succ_self _)) out

/-- The computed principal root residual keeps the original left score
weight breakpoint independent of the analytic chart height. -/
theorem computed_principal_root_residual_weight_height (y h q J L H Hleft D : PTm n)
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
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      RetainedHorizontalPassingMark.accepts q J R aTop aBot b ⋏
      distanceBounded (tableValue (clock C V+num 3) K y h J (A*S) (A*X) (A*U) H R) qzero one D := by
  intro R N M leftScore pTop pBot leftData leftBudget a aTop aBot b S X U E B C V W p A K
  have left := computed_principal_left_mark q J Hleft L y h hq hL
  have horizontal := actual_principal_mark q J L hq hL
  have hN := left_mesh_positive (Γ := Γ) R J y h
  have hM := height_mesh_positive (Γ := Γ) R
  have hS : Γ ⊢[PRAAx] le one S :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hN) hM
  have hX : Γ ⊢[PRAAx] le X (two*S) := by
    have first := mul_le_mul_right M (add_le_add_left (two*N) left.andE₁)
    apply le_trans first
    apply le_of_eq_add (d := num 13*N*M)
    dsimp only [S,meshDenominator]
    ipra_ring
  have geometry := selected_height_window J H N M b hJ hN hM horizontal.andE₁ hWin
  have guards := marked_height_guards q J R aTop aBot N horizontal.andE₁
  have residual := scheduled_root_residual_of_three_guards y h q J L H S X U E D zero hy hh hq hL hH
    hS hX (RetainedSignedRectangleClock.selected_left_at_least_quarter N M a) geometry.andE₂ (safety_positive R) hD
    guards.andE₁ guards.andE₂ left.andE₂.andE₁
  exact .andI left.andE₁ (.andI horizontal.andE₁ (.andI left.andE₂.andE₂ (.andI horizontal.andE₂.andE₂.andE₂ residual)))

/-- At the two actual principal cost marks, the regularized split's root
part of the signed contour is paid by the original sampling machinery. -/
theorem computed_principal_root_residual (y h q J L H D : PTm n)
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
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R D
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    Γ ⊢[PRAAx] le a N ⋏ le b M ⋏ le (inst2 leftScore a leftData) leftBudget ⋏
      RetainedHorizontalPassingMark.accepts q J R aTop aBot b ⋏
      distanceBounded (tableValue (clock C V+num 3) K y h J (A*S) (A*X) (A*U) H R) qzero one D :=
  computed_principal_root_residual_weight_height y h q J L H H D hy hh hq hL hJ hWin hH hD

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalScheduledRootResidual
