import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftFullPoleBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftSignedKernelWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale

/-! The complete left pole fold at the original smoothing width and a cofinal kernel clock. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportPoleBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootReportScale (report_smoothing_guards report_dyadic_guards)
open RetainedHorizontalMarkedResidual (height_mesh_positive safety_positive)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftContourFold (queryRows weightRows)
open RetainedLeftExteriorFoldBudget (signedBinCaps)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftFullPoleBudget (complete_left_pole_fold_at_mark cancel_left_mesh_scale)
open RetainedLeftLowBinNumerator (clock_of_dyadic_endpoint)
open RetainedLeftMarkAggregate (findMark)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftSignedKernelWeight (actual_left_signed_weight_bounds)
open RetainedLeftWeightedScore (binCaps weightedChargeMass reportBudget
  reportScoreBody reportScoreData find_weighted_mark_of_bin_caps)
open RetainedRectangleMeshCap (sizeBase)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedRightContourRootSum (perRootFold)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The unsplit returned-root fold on the literal chosen left line is paid
at coefficient 2301 times the two-sided native charge mass. The proof
computes the smoothing width, bin weights and passing index. -/
theorem left_pole_bound_at_report_scales (p k n₀ y q J R b A : PTm n)
    (hy₀ : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hJ : Γ ⊢[PRAAx] le one J) (hA : Γ ⊢[PRAAx] le one A)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hp : Γ ⊢[PRAAx] le (num 6+num 6*reportLT n₀) p)
    (caps : Γ ⊢[PRAAx] signedBinCaps q J R)
    (loCap : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R false))
    (hiCap : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R true)) :
    let h := reportHT y
    let Q := reportHeightDivisions R
    let N := reportLeftDivisions R J y h
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let a := findMark (reportScoreBody mask chargeBody) (reportScoreData J h R N chargeDenominator q hi lo)
      J R N (reportBudget chargeBody J h R q)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    let C := ceilingNumerator k y
    let D := unit k*weightDenominator J
    let M := weightedChargeMass chargeBody J h q
    Γ ⊢[PRAAx] bounded (perRootFold R V T (two*U)) (C*(num 2301*(M+M))) (chargeDenominator*D) := by
  intro h Q N lo hi a S L U V T C D M
  let F := A*(num 8*N)
  let W := valueRounding R
  let P : PTm n := chargeDenominator
  have hy := le_trans (Common.one_le_succ (Γ := Γ) (num 99)) hy₀
  have hp₃ : Γ ⊢[PRAAx] le (num 3) p :=
    le_trans (le_of_eq_add (d := num 3+num 6*reportLT n₀) (by ipra_ring)) hp
  have guards := report_smoothing_guards y hy₀
  have clock : Γ ⊢[PRAAx] le (num 64*pw (y+h) (num 3)) (unit p) :=
    clock_of_dyadic_endpoint p (y+h) (reportLT n₀) (report_dyadic_guards n₀ y hy₀ hyn).andE₂.andE₂ hp
  have hQ : Γ ⊢[PRAAx] le one Q := height_mesh_positive R
  have hN : Γ ⊢[PRAAx] le one N := by
    dsimp only [N,reportLeftDivisions]
    exact positive_product _ _ (BlockChain.one_le_pw' (safety_positive R) _)
      (positive_product _ _ (positive_product _ _
        (positive_product _ _ (Common.one_le_succ (num 9999))
          (le_trans Common.one_le_two (le_add_left _ _)))
        (BlockChain.one_le_pw' (Common.one_le_succ (y+h)) (num 2))) (Common.one_le_succ _))
  have hF : Γ ⊢[PRAAx] le (num 8) F :=
    le_congr (Common.mul_one_right _) (by dsimp only [F]; ipra_ring)
      (mul_le_mul_left (num 8) (positive_product _ _ hA hN))
  have hU : Γ ⊢[PRAAx] le one U := by
    dsimp only [U,heightNumerator]
    exact positive_product _ _ hA (positive_product _ _
      (le_trans (positive_product _ _ hJ hQ) (le_add_right _ _))
      (positive_product _ _ (Common.one_le_succ (num 7)) hN))
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (unit_positive k) (weight_denominator_positive J)
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ hA
    (positive_product _ _
      (positive_product _ _ (Common.one_le_succ (num 7)) hN) hQ)
  have mark := find_weighted_mark_of_bin_caps mask chargeBody J h R y h P q hi lo hiCap loCap
  have weights := actual_left_signed_weight_bounds p k y h J h R N a b A hy guards.andE₁ hA hN
    mark.andE₁ hb guards.andE₂.andE₂.andE₁ (le_refl h) guards.andE₁ guards.andE₂.andE₁ hp₃ clock
  have fold : Γ ⊢[PRAAx] bounded (perRootFold R V T (two*U))
      (C*(succ F*(num 2045*(Q*W)*(M+M)))) (P*((S*D)*W)) :=
    complete_left_pole_fold_at_mark p y h q J h R b A C (S*D)
      hq hA (positive_product _ _ hS hD) hN hb hU caps loCap hiCap weights
  have mesh : Γ ⊢[PRAAx] S ≐ F*Q := by dsimp only [S,F,meshDenominator]; ipra_ring
  exact cancel_left_mesh_scale _ C F Q W M P D hF hQ (Common.one_le_succ _)
    (Common.one_le_succ (num 15)) hD (bound_congr (.eqRefl _) (.eqRefl _)
      (congrMul (.eqRefl P) (congrMul (congrMul mesh (.eqRefl D)) (.eqRefl W))) fold)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportPoleBound
