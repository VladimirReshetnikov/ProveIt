import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReturnedCost
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostGridBounds

/-! Compare a literal horizontal grid sample with its report quadrature node. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCellTransport

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code scale normSq normSq_code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_scale im_scale re_sub im_sub)
open GaussianRationalHorner (canonical_unique represents_congr represents_rescale ofGaussian
  ofGaussian_canonical ofGaussian_represents positive_product)
open GaussianRationalMetric (qsub qsub_represents bounded distanceBounded bounded_of_same_denominator)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalLowerBounds (lower lower_congr)
open RetainedHorizontalContourGeometry (centered subst_centered)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedHorizontalCostSample (roundedNumerator reportPoint)
open RetainedHorizontalCostGridBounds (quadrature_count_eq_height_divisions scale_signed_gap)
open RetainedHorizontalPassingMark (valueRounding quadratureCount)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalMarkedResidual (safety_positive height_mesh_positive)
open RetainedHorizontalForbiddenHeight (signedGap)
open RetainedHorizontalContourClearance (rootGapNumerator rootGapDenominator factor_lower)
open RetainedContourGuardScaling (scale_clearance)
open RetainedHorizontalReturnedCost (rounded_pole_report_cell_variation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def numerator (J x S u v : PTm n) : PTm n :=
  code (⟨x,S*anchor J⟩ : ZT n) (⟨u,v⟩ : ZT n)

private theorem centered_congr (J : PTm n) {x y S T u a v b : PTm n}
    (hx : Γ ⊢[PRAAx] x ≐ y) (hS : Γ ⊢[PRAAx] S ≐ T)
    (hu : Γ ⊢[PRAAx] u ≐ a) (hv : Γ ⊢[PRAAx] v ≐ b) :
    Γ ⊢[PRAAx] centered J x S u v ≐ centered J y T a b := by
  ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl J,hx,hS,hu,hv] using [subst_centered]

private theorem centered_scale (J x S u v F : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] centered J x S u v ≐ centered J (x*F) (S*F) (u*F) (v*F) := by
  let a := numerator J x S u v
  let b := numerator J (x*F) (S*F) (u*F) (v*F)
  have hd := positive_product S F hS hF
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale F a) b := by
    apply equal_of_values
    · rw [re_scale]
      dsimp only [a,b,numerator]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · rw [im_scale]
      dsimp only [a,b,numerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ipra_simps
      ring
  exact canonical_unique _ _ b (S*F) (ofGaussian_canonical a S hS)
    (ofGaussian_canonical b (S*F) hd) hd
    (represents_congr (.eqRefl _) e (.eqRefl _) (represents_rescale _ a S F (ofGaussian_represents a S hS)))
    (ofGaussian_represents b (S*F) hd)

private theorem horizontal_step (J x S u v δ : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (centered J (x+δ) S u v) (centered J x S u v) δ S := by
  let a := numerator J (x+δ) S u v
  let b := numerator J x S u v
  let t := code (ZT.ofNat δ) (ZT.ofNat zero)
  let z := ofGaussian t S
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (GaussianRootAlgebra.sub a b) t := by
    apply equal_of_values
    · rw [re_sub]
      dsimp only [a,b,t,numerator]
      rw [eval_re_code,eval_re_code,eval_re_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      ring
    · rw [im_sub]
      dsimp only [a,b,t,numerator]
      rw [eval_im_code,eval_im_code,eval_im_code,ZT.toZ_ofNat]
      simp only [ZT.toZ]
      ipra_simps
      ring
  have left := qsub_represents (centered J (x+δ) S u v) (centered J x S u v) a b S hS
    (ofGaussian_represents a S hS) (ofGaussian_represents b S hS)
  have right := ofGaussian_represents (Γ := Γ) t S hS
  have eq : Γ ⊢[PRAAx] qsub (centered J (x+δ) S u v) (centered J x S u v) ≐ z :=
    canonical_unique _ _ t S (GaussianRationalMetric.qsub_canonical _ _) (ofGaussian_canonical t S hS)
      hS (represents_congr (.eqRefl _) e (.eqRefl _) left) right
  have ht : Γ ⊢[PRAAx] normSq t ≐ δ*δ := by
    apply deriveNat
    simp only [t,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_of_same_denominator hS right (le_congr ht.eqSymm (.eqRefl _) (le_refl _)))

private def signedPoint (J x S U : PTm n) (top : Bool) : PTm n :=
  centered J x S (if top then U else zero) (if top then zero else U)

private theorem signed_congr (J : PTm n) {x y S T U V : PTm n} (top : Bool)
    (hxy : Γ ⊢[PRAAx] x ≐ y) (hST : Γ ⊢[PRAAx] S ≐ T) (hUV : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] signedPoint J x S U top ≐ signedPoint J y T V top := by
  cases top
  · exact centered_congr J hxy hST (.eqRefl zero) hUV
  · exact centered_congr J hxy hST hUV (.eqRefl zero)

private theorem signed_scale (J x S U F : PTm n) (top : Bool)
    (hS : Γ ⊢[PRAAx] le one S) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] signedPoint J x S U top ≐ signedPoint J (x*F) (S*F) (U*F) top := by
  cases top
  · exact (centered_scale J x S zero U F hS hF).eqTrans
      (centered_congr J (.eqRefl _) (.eqRefl _) (zero_mul _) (.eqRefl _))
  · exact (centered_scale J x S U zero F hS hF).eqTrans
      (centered_congr J (.eqRefl _) (.eqRefl _) (.eqRefl _) (zero_mul _))

/-- An exact horizontal cell in the report quadrature interval at index i.
The original contour mesh corresponds to F = 2·A·N. -/
def finePoint (J R b i F δ : PTm n) (top : Bool) : PTm n :=
  let M := reportHeightDivisions R
  let U := J*M+b
  signedPoint J ((M+num 7*i)*F+δ) ((num 4*F)*M) ((num 4*F)*U) top

/-- The fine point from the literal horizontal cell is within one report step
of its original quadrature node, at the same signed marked height. -/
theorem fine_point_distance (J R b i F δ : PTm n) (top : Bool)
    (hF : Γ ⊢[PRAAx] le one F) (hδ : Γ ⊢[PRAAx] le δ (num 7*F)) :
    Γ ⊢[PRAAx] distanceBounded (finePoint J R b i F δ top)
      (reportPoint J R b (quadratureCount R) i top) (num 7) (num 4*quadratureCount R) := by
  let Q := quadratureCount R
  let M := reportHeightDivisions R
  let U := J*M+b
  let x := M+num 7*i
  let S := num 4*M
  let V := num 4*U
  let D := (num 4*F)*M
  let U' := (num 4*F)*U
  let e := num 4*Q
  have hM := height_mesh_positive (Γ := Γ) R
  have hQ : Γ ⊢[PRAAx] le one Q :=
    le_congr (.eqRefl _) (quadrature_count_eq_height_divisions R).eqSymm hM
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ four hM
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (positive_product _ _ four hF) hM
  have he : Γ ⊢[PRAAx] le one e := positive_product _ _ four hQ
  have eQ := quadrature_count_eq_height_divisions (Γ := Γ) R
  have eqe : Γ ⊢[PRAAx] e ≐ S := congrMul (.eqRefl _) eQ
  have node_eq : Γ ⊢[PRAAx] reportPoint J R b Q i top ≐ signedPoint J x S V top := by
    change Γ ⊢[PRAAx] signedPoint J ((Q+num 7*i)*M) (e*M) (e*U) top ≐ signedPoint J x S V top
    refine (signed_congr J top (congrMul (congrAdd eQ (.eqRefl _)) (.eqRefl _))
      (congrMul eqe (.eqRefl _)) ?_).eqTrans (signed_scale J x S V M top hS hM).eqSymm
    exact (congrMul eqe (.eqRefl _)).eqTrans (by unfold S V; ipra_ring)
  have coarse : Γ ⊢[PRAAx] reportPoint J R b Q i top ≐ signedPoint J (x*F) D U' top :=
    (node_eq.eqTrans (signed_scale J x S V F top hS hF)).eqTrans
      (signed_congr J top (.eqRefl _) (by unfold S D; ipra_ring) (by unfold V U'; ipra_ring))
  have step : Γ ⊢[PRAAx] distanceBounded (finePoint J R b i F δ top)
      (signedPoint J (x*F) D U' top) δ D := by
    cases top
    · exact horizontal_step J (x*F) D zero U' δ hD
    · exact horizontal_step J (x*F) D U' zero δ hD
  have paid : Γ ⊢[PRAAx] le (δ*e) (num 7*D) :=
    le_congr (congrMul (.eqRefl _) eqe).eqSymm (by unfold S D; ipra_ring) (mul_le_mul_right S hδ)
  exact bounded_radius_mono _ _ _ _ _ hD he paid
    (bound_congr (qsub_congr (.eqRefl _) coarse).eqSymm (.eqRefl _) (.eqRefl _) step)

/-- At the same native signed mark, each literal fine cell's rounded pole
cost is paid by its report quadrature node plus two rounding units. -/
theorem fine_pole_cost_le_report (J R b i F δ r : PTm n) (top : Bool)
    (hF : Γ ⊢[PRAAx] le one F) (hδ : Γ ⊢[PRAAx] le δ (num 7*F))
    (gap : Γ ⊢[PRAAx] le (one*rootGapDenominator (reportHeightDivisions R) r)
      (safetyDenominator R*signedGap J R b r top)) :
    let W := valueRounding R
    let G := safetyDenominator R
    Γ ⊢[PRAAx] le
      (roundedNumerator W G (qsub (finePoint J R b i F δ top) r))
      (roundedNumerator W G (qsub (reportPoint J R b (quadratureCount R) i top) r)+two) := by
  let M := reportHeightDivisions R
  let U := J*M+b
  let Q := quadratureCount R
  let G := safetyDenominator R
  have hG := safety_positive (Γ := Γ) R
  have hM := height_mesh_positive (Γ := Γ) R
  have hQ : Γ ⊢[PRAAx] le one Q :=
    le_congr (.eqRefl _) (quadrature_count_eq_height_divisions R).eqSymm hM
  have four : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
  have lower_at (C x : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
      Γ ⊢[PRAAx] lower (qsub (signedPoint J x (C*M) (C*U) top) r) one G := by
    have g := scale_clearance C M r one G _ _ (scale_signed_gap C J R b r top) gap
    exact factor_lower J x (C*M) (if top then C*U else zero) (if top then zero else C*U)
      r one G (positive_product _ _ hC hM) hG g
  have loc := lower_at (num 4*F) ((M+num 7*i)*F+δ) (positive_product _ _ four hF)
  have report := lower_at (num 4*Q) ((Q+num 7*i)*M) (positive_product _ _ four hQ)
  have dx := fine_point_distance J R b i F δ top hF hδ
  have e := GaussianNameArithmetic.sum_difference_cancel_right (Γ := Γ) (finePoint J R b i F δ top)
    (reportPoint J R b Q i top) (GaussianRationalMetric.qnegative r)
  exact rounded_pole_report_cell_variation R _ _ loc report
    (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) dx)


open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedHorizontalContourGeometry (rowCount row_index_bounds)
open RetainedHorizontalContourFold (queryRows query_lookup)
open RetainedHorizontalContourClearance (heightGuard height_guard_at)
open RetainedHorizontalMarkSearch (findMark find_mark_accepted)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

private def cellOffset (M a A j : PTm n) : PTm n := A*a*M+j

/-- The auxiliary report node associated with an actual horizontal row. -/
def coarseIndex (N M a A j : PTm n) : PTm n :=
  quo (cellOffset M a A j) (num 7*(A*two*N))

/-- The row offset within the exact auxiliary node's block. -/
def fineIndex (N M a A j : PTm n) : PTm n :=
  rem (cellOffset M a A j) (num 7*(A*two*N))
ipra_subst cellOffset
ipra_subst coarseIndex [PTm.subst_num,two,PTm.subst_succ,PTm.subst_zero]
ipra_subst fineIndex [PTm.subst_num,two,PTm.subst_succ,PTm.subst_zero]

/-- Every literal original horizontal row belongs to the report cell
selected by its quotient, and the remainder recovers the exact code. -/
theorem actual_report_cell (J R N a b A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hj : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] lt j (rowCount (A*meshDenominator N M) (A*leftNumerator N M a))) :
    let M := reportHeightDivisions R
    let F := A*two*N
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let i := coarseIndex N M a A j
    let δ := fineIndex N M a A j
    Γ ⊢[PRAAx] lt i (quadratureCount R) ⋏
      (lt δ (num 7*F) ⋏ entry V j ≐ finePoint J R b i F δ top) := by
  let M := reportHeightDivisions R
  let F := A*two*N
  let S := A*meshDenominator N M
  let L := A*leftNumerator N M a
  let U := A*heightNumerator J N M b
  let V := queryRows J S L (if top then U else zero) (if top then zero else U)
  let i := coarseIndex N M a A j
  let δ := fineIndex N M a A j
  let e := cellOffset M a A j
  let D := num 7*F
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _ (positive_product _ _ hA (le_succ_self one)) hN
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (Common.one_le_succ (num 6)) hF
  have div : Γ ⊢[PRAAx] (e ≐ D*i+δ) ⋏ lt δ D :=
    div_mod_at (Common.pos_of_one_le hD)
  have actual_x : Γ ⊢[PRAAx] L+j ≐ (M+num 7*i)*F+δ := by
    have base : Γ ⊢[PRAAx] L+j ≐ F*M+e := by unfold L F e cellOffset leftNumerator; ipra_ring
    exact base.eqTrans ((congrAdd (.eqRefl _) div.andE₁).eqTrans (by unfold D; ipra_ring))
  have actual_D : Γ ⊢[PRAAx] S ≐ (num 4*F)*M := by unfold S F meshDenominator; ipra_ring
  have actual_U : Γ ⊢[PRAAx] U ≐ (num 4*F)*(J*M+b) := by unfold U F heightNumerator; ipra_ring
  have hrow := (row_index_bounds S L j hL hj).andE₂
  have ofs_lt : Γ ⊢[PRAAx] lt e (D*M) := by
    apply le_of_add_le_add_right (c := F*M)
    exact le_congr (by unfold e F L cellOffset leftNumerator; ipra_ring)
      (by unfold D F S meshDenominator; ipra_ring) hrow
  have hcoarse : Γ ⊢[PRAAx] lt i (quadratureCount R) :=
    lt_congr (.eqRefl _) (quadrature_count_eq_height_divisions R).eqSymm
      (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hD) ofs_lt)
  have read : Γ ⊢[PRAAx] entry V j ≐ signedPoint J (L+j) S U top := query_lookup _ _ _ _ _ _ hj
  exact .andI hcoarse (.andI div.andE₂
    (read.eqTrans (signed_congr J top actual_x actual_D actual_U)))

/-- The code actually read by the marked horizontal returned fold is paid,
root by root, by the auxiliary report node at the same signed mark. -/
theorem marked_actual_pole_cost_le_report (q J R N a atop abot A j k : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hj : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] lt j (rowCount (A*meshDenominator N M) (A*leftNumerator N M a)))
    (hk : Γ ⊢[PRAAx] lt k (length R))
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R)) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let i := coarseIndex N M a A j
    let r := entry R k
    let W := valueRounding R
    let G := safetyDenominator R
    Γ ⊢[PRAAx] lt i (quadratureCount R) ⋏
      le (roundedNumerator W G (qsub (entry V j) r))
        (roundedNumerator W G (qsub (reportPoint J R b (quadratureCount R) i top) r)+two) := by
  let b := findMark q J R atop abot
  let M := reportHeightDivisions R
  let F := A*two*N
  let i := coarseIndex N M a A j
  let δ := fineIndex N M a A j
  let r := entry R k
  let W := valueRounding R
  let G := safetyDenominator R
  have ready := find_mark_accepted q J R atop abot hb
  have hF : Γ ⊢[PRAAx] le one F := positive_product _ _ (positive_product _ _ hA (le_succ_self one)) hN
  have cell := actual_report_cell J R N a b A j top hA hN hL hj
  have gap : Γ ⊢[PRAAx] le (one*rootGapDenominator M r) (G*signedGap J R b r top) := by
    cases top
    · exact height_guard_at R M zero (J*M+b) one G k ready.andE₂.andE₁ hk
    · exact height_guard_at R M (J*M+b) zero one G k ready.andE₁ hk
  have paid := fine_pole_cost_le_report J R b i F δ r top hF (le_of_lt cell.andE₂.andE₁) gap
  have exactNumerator {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
      Γ ⊢[PRAAx] roundedNumerator W G (qsub x r) ≐ roundedNumerator W G (qsub y r) := by
    ipra_congr (roundedNumerator (var 0) (var 1) (qsub (var 2) (var 3)) : PTm 4)
      with [.eqRefl W,.eqRefl G,e,.eqRefl r]
      using [RetainedHorizontalCostSample.subst_roundedNumerator,GaussianRationalMetric.subst_qsub]
  exact .andI cell.andE₁ (le_congr (exactNumerator cell.andE₂.andE₂).eqSymm (.eqRefl _) paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCellTransport
