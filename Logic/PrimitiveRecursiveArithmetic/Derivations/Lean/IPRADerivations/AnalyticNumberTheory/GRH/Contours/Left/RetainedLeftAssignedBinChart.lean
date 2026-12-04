import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalExteriorClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportCellTransport

/-! Locate each literal refined left query in its own signed bin chart. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftAssignedBinChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexLogarithmRemainder (code normSq eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values)
open GaussianRationalHorner (canonical_unique positive_product ofGaussian_canonical ofGaussian_represents represents_congr)
open GaussianRationalL1 (rawDen rawGaussian)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalCostDiskMask (radiusNumerator radiusDenominator)
open RetainedHorizontalExteriorClearance (bin_center_distance outside_center_lower pole_lower_of_center)
open RetainedHorizontalMarkedResidual (height_mesh_positive)
open RetainedHorizontalWideChart (binCenter)
open RetainedLeftBinMask (dataTable data_at mask_at diskBit)
open RetainedLeftContourFold (queryRows query_lookup)
open RetainedLeftReportCellTransport (rowMagnitude reportIndex report_index_ordinate actual_left_report_cell)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem centered_signed_magnitude (J L S j U : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) (side : Γ ⊢[PRAAx] if top then le U j else le j U) :
    let m := rowMagnitude j U top
    Γ ⊢[PRAAx] centered J L S j U ≐ centered J L S (if top then m else zero) (if top then zero else m) := by
  intro m
  let A := code (⟨L,S*anchor J⟩ : ZT n) (⟨j,U⟩ : ZT n)
  let B := code (⟨L,S*anchor J⟩ : ZT n) (⟨if top then m else zero,if top then zero else m⟩ : ZT n)
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal A B := by
    apply equal_of_values
    · simp only [A,B,eval_re_code]
    · cases top
      · have parts := natEq (eq_add_of_le (a := j) (b := U) side)
        dsimp only [A,B,m,rowMagnitude,Bool.false_eq_true,if_false]
        rw [eval_im_code,eval_im_code]
        simp [ZT.toZ]
        ipra_simps
        rw [parts]
        ring
      · have parts := natEq (eq_add_of_le (a := U) (b := j) side)
        dsimp only [A,B,m,rowMagnitude,if_true]
        rw [eval_im_code,eval_im_code]
        simp [ZT.toZ]
        ipra_simps
        rw [parts]
        ring
  exact canonical_unique _ _ B S (ofGaussian_canonical A S hS) (ofGaussian_canonical B S hS) hS
    (represents_congr (.eqRefl _) same (.eqRefl _) (ofGaussian_represents A S hS)) (ofGaussian_represents B S hS)

/-- The literal refined left query is within the original radius-233/128
chart of its computed signed report bin, at the unchanged Taylor anchor. -/
theorem actual_left_query_in_bin_chart (J R N a b A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let t := quo (reportIndex F j U top) Q
    Γ ⊢[PRAAx] bounded (qsub (entry (queryRows J S L U) j) (binCenter J t top)) (num 233) (num 128) := by
  intro Q F S L U t
  let m := rowMagnitude j U top
  let K := A*Q
  have hQ := height_mesh_positive (Γ := Γ) R
  have hF : Γ ⊢[PRAAx] le one F :=
    positive_product _ _ hA (positive_product _ _ (Common.one_le_succ (num 7)) hN)
  have mesh : Γ ⊢[PRAAx] F*Q ≐ S := by dsimp only [F,S,meshDenominator]; ipra_ring
  have hS := le_congr (.eqRefl _) mesh (positive_product _ _ hF hQ)
  have quarter : Γ ⊢[PRAAx] le S (num 4*L) :=
    le_congr (by dsimp only [K,S,meshDenominator]; ipra_ring) (by dsimp only [K,L,leftNumerator]; ipra_ring)
      (mul_le_mul_left (num 4*K) (le_add_right (two*N) a))
  have limit : Γ ⊢[PRAAx] le (num 3) (num 16) := le_of_eq_add (d := num 13) (by ipra_ring)
  have boundL : Γ ⊢[PRAAx] le L (num 3*(K*N)) :=
    le_congr (by dsimp only [K,L,leftNumerator]; ipra_ring) (by ipra_ring)
      (mul_le_mul_left K (add_le_add_left (two*N) ha))
  have boundS : Γ ⊢[PRAAx] le (num 3*(K*N)) (two*S) :=
    le_congr (.eqRefl _) (by dsimp only [K,S,meshDenominator]; ipra_ring) (mul_le_mul_right (K*N) limit)
  have upperL := le_trans boundL boundS
  have ord := report_index_ordinate F Q j U top hF hQ
  have inBin := bin_center_distance J t L S m top hS quarter upperL
    (le_congr (congrMul mesh (.eqRefl _)) (.eqRefl _) ord.andE₁)
    (le_congr (.eqRefl _) (congrMul mesh (.eqRefl _)) ord.andE₂)
  have read := (query_lookup J S L U j hj).eqTrans (centered_signed_magnitude J L S j U top hS side)
  exact bound_congr (qsub_congr read (.eqRefl (binCenter J t top))).eqSymm (.eqRefl _) (.eqRefl _) inBin

/-- A root rejected by the actual assigned bin mask stays at least 1/10
away from the literal refined left query. -/
theorem actual_left_omitted_root_lower (J R N a b A j k radii : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (hm : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      let t := quo (reportIndex (A*(num 8*N)) j U top) Q
      Γ ⊢[PRAAx] inst2 RetainedLeftBinMask.mask k (entry (dataTable J R radii top) t) ≐ zero) :
    let Q := reportHeightDivisions R
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    Γ ⊢[PRAAx] lower (qsub (entry (queryRows J S L U) j) (entry R k)) one (num 10) := by
  intro Q S L U
  let t := quo (reportIndex (A*(num 8*N)) j U top) Q
  let c := binCenter J t top
  let r := entry R k
  let ar := entry radii t
  let z := qsub c r
  let δ := rawDen z
  let P := radiusNumerator R ar
  let B := radiusDenominator R
  let X := B*B*normSq (rawGaussian z)
  let Y := P*P*(δ*δ)
  have live := (actual_left_report_cell J R N a b A j top hA hN hb hj side).andE₁
  have read := (congrInst2 RetainedLeftBinMask.mask (.eqRefl k) (data_at J R radii t top live)).eqTrans
    (mask_at R c ar k)
  have miss : Γ ⊢[PRAAx] diskBit R c ar r ≐ zero := read.eqSymm.eqTrans hm
  have edge : Γ ⊢[PRAAx] le Y X := by
    refine .orE (lt_or_le X Y) ?_ Prf.hyp0
    have inside : lt X Y :: Γ ⊢[PRAAx] diskBit R c ar r ≐ one :=
      (lt_bit_one_iff X Y).iffMpr Prf.hyp0
    exact succ_ne_zero' _ (inside.eqSymm.eqTrans miss.wk)
  exact pole_lower_of_center c (entry (queryRows J S L U) j) r
    (actual_left_query_in_bin_chart J R N a b A j top hA hN ha hj side)
    (outside_center_lower c R ar r edge)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftAssignedBinChart
