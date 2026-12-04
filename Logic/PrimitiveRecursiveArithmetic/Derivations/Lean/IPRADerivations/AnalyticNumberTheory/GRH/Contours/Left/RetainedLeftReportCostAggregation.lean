import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportCellTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftMaskedBinArea
import IPRADerivations.Core.SumReflect

/-! Sum the rounded left-row transfer over the literal bin membership mask. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportCostAggregation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalMetric (qsub subst_qsub)
open RetainedHorizontalCostSample (roundedNumerator subst_roundedNumerator subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedLeftContourFold (queryRows subst_queryRows)
open RetainedLeftMaskedBinArea (gridData subst_gridData sampleMatrix marked_cell_at)
open RetainedLeftPoleGrid (gridPoint poleAt subst_gridPoint subst_poleAt)
open RetainedLeftReportCellTransport (reportIndex subst_reportIndex actual_left_pole_cost_le_report)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard subst_realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Read the original left row order as reflected negative rows, the center,
and then positive rows with the center skipped. -/
theorem split_left_row_sum (body : PTm 2) (U p : PTm n) (hU : Γ ⊢[PRAAx] le one U) :
    Γ ⊢[PRAAx] ap2 (sumF body) (two*U) p ≐
      (ap2 (sumF (rflBody body)) U (pairT U p)+inst2 body U p) +
        ap2 (sumF (offB body)) (pred U) (pairT (succ U) p) := by
  have size : Γ ⊢[PRAAx] two*U ≐ succ U+pred U :=
    (show Γ ⊢[PRAAx] two*U ≐ U+U by ipra_ring).eqTrans
      ((congrAdd (.eqRefl U) (Common.pos_of_one_le hU)).eqTrans (by ipra_ring))
  exact (congrAp2 (sumF body) size (.eqRefl p)).eqTrans
    ((sum_split body (succ U) (pred U) p).eqTrans
      (congrAdd ((sum_succ' body U p).eqTrans (congrAdd (sum_reflect body U p) (.eqRefl _))) (.eqRefl _)))

def rowData (R p z : PTm n) : PTm n := pairT (pairT R p) z

def rowBody (mask : PTm 2) : PTm 2 :=
  let R := fstT (fstT (var 1))
  let p := sndT (fstT (var 1))
  inst2 mask (var 0) p * roundedNumerator (valueRounding R) (safetyDenominator R)
    (qsub (sndT (var 1)) (entry R (var 0)))

ipra_subst rowData
ipra_subst valueRounding [PTm.subst_succ]
ipra_subst meshDenominator [PTm.subst_num]
ipra_subst leftNumerator [two,PTm.subst_succ,PTm.subst_zero]
ipra_subst heightNumerator [PTm.subst_num]

/-- The rounded reciprocal sum for the exact list of retained occurrences
and the mask of the assigned signed bin. -/
def maskedRowCost (mask : PTm 2) (R p z : PTm n) : PTm n :=
  ap2 (sumF (rowBody mask)) (length R) (rowData R p z)

ipra_subst maskedRowCost [subst_length, subst_rowData]

/-- Read one masked rounded pole from the exact row-cost program. -/
theorem row_at (mask : PTm 2) (R p z k : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowBody mask) k (rowData R p z) ≐
      inst2 mask k p*roundedNumerator (valueRounding R) (safetyDenominator R) (qsub z (entry R k)) := by
  change Γ ⊢[PRAAx] Syn.subst ![k, rowData R p z] (rowBody mask) ≐ _
  simp only [rowBody,subst_inst2,subst_valueRounding,subst_safetyDenominator,subst_roundedNumerator,
    subst_qsub,subst_entry,PTm.subst_mul,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have data := fst_pair (Γ := Γ) (pairT R p) z
  refine congrMul (congrInst2 mask (.eqRefl k) data.sndE) ?_
  ipra_congr (roundedNumerator (valueRounding (var 0)) (safetyDenominator (var 0))
    (qsub (var 1) (entry (var 0) (var 2))) : PTm 3)
    with [data.fstE,snd_pair (pairT R p) z,.eqRefl k]
    using [rowData,subst_valueRounding,subst_safetyDenominator,subst_roundedNumerator,subst_qsub,subst_entry]

/-- The row total in the original marked pole matrix is the same masked
reciprocal sum used to pay the refined contour rows. -/
theorem marked_masked_row (mask : PTm 2) (J j R N a i p : PTm n) (top : Bool)
    (hi : Γ ⊢[PRAAx] lt i (reportHeightDivisions R)) :
    let Q := reportHeightDivisions R
    let H := pairT (length R) (gridData J j R N p)
    Γ ⊢[PRAAx] inst2 (oB (sampleMatrix mask top)) (a*Q+i) H ≐
      maskedRowCost mask R p (gridPoint J j R N a i top) := by
  intro Q H
  unfold maskedRowCost
  refine (oB_at (sampleMatrix mask top) (a*Q+i) (length R) (gridData J j R N p)).eqTrans
    (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  let sh (z : PTm n) := Syn.shift z
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh (length R)) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (sh R)
  let x := sh a*Q'+sh i
  let p' := gridData (sh J) (sh j) (sh R) (sh N) (sh p)
  have valid : Δ ⊢[PRAAx] lt (sh i) Q' := by
    simpa only [Δ,Q,Q',sh,Fm.shift,Syn.shift,subst_lt,subst_reportHeightDivisions] using
      hi.shift.wk (ψ := lt k (sh (length R)))
  have orig : Δ ⊢[PRAAx] inst2 (rowB (sampleMatrix mask top)) k (pairT x p') ≐
      inst2 mask k (sh p)*poleAt (sh J) (sh j) (sh R) (sh N) (sh a) (sh i) (entry (sh R) k) top := by
    rw [inst2_rowB]
    exact (congrInst3 (sampleMatrix mask top) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (marked_cell_at mask (sh J) (sh j) (sh R) (sh N) (sh p) (sh a) (sh i) k top valid)
  have actual := row_at (Γ := Δ) mask (sh R) (sh p) (gridPoint (sh J) (sh j) (sh R) (sh N) (sh a) (sh i) top) k
  have same := orig.eqTrans actual.eqSymm
  simpa only [Δ,k,sh,Syn.shift,x,p',Q,Q',subst_pairT,subst_rowData,subst_gridData,subst_gridPoint,
    PTm.subst_mul,PTm.subst_add,subst_reportHeightDivisions] using same

/-- At an actual left contour row, summing over the original mask pays
the rounded report row plus one unit for each selected occurrence. -/
theorem actual_left_masked_row_cost_le_report (mask : PTm 2) (J R N a b A j p : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let x := reportIndex F j U top
    let t := quo x Q
    let i := rem x Q
    let V := entry (queryRows J S L U) j
    let C := gridPoint J t R N a i top
    Γ ⊢[PRAAx] le (maskedRowCost mask R p V)
      (maskedRowCost mask R p C+ap2 (sumF mask) (length R) p) := by
  intro Q F S L U x t i V C
  unfold maskedRowCost
  refine le_congr (one_mul _) (congrAdd (one_mul _) (one_mul _))
    (sum_scaled_le_weighted_pair _ _ _ one one one _ _ _ _ (.allI (.impI ?_)))
  let sh (x : PTm n) := Syn.shift x
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh (length R)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt k (length (sh R)) := by
    have h : Δ ⊢[PRAAx] lt k (sh (length R)) := .hyp0
    simpa only [sh,Syn.shift,subst_length] using h
  have hbs : Δ ⊢[PRAAx] le (sh b) (reportHeightDivisions (sh R)) := by
    simpa only [Δ,sh,Syn.shift,subst_reportHeightDivisions] using (Order.shift_le hb).wk (ψ := lt k (sh (length R)))
  have hjs : Δ ⊢[PRAAx] lt (sh j) (two*(sh A*heightNumerator (sh J) (sh N) (reportHeightDivisions (sh R)) (sh b))) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
      subst_heightNumerator,subst_reportHeightDivisions] using hj.shift.wk (ψ := lt k (sh (length R)))
  have sides : Δ ⊢[PRAAx] if top then le (sh A*heightNumerator (sh J) (sh N) (reportHeightDivisions (sh R)) (sh b)) (sh j)
      else le (sh j) (sh A*heightNumerator (sh J) (sh N) (reportHeightDivisions (sh R)) (sh b)) := by
    cases top <;> simpa only [Bool.false_eq_true,if_false,if_true,Δ,sh,Syn.shift,PTm.subst_mul,
      subst_heightNumerator,subst_reportHeightDivisions] using (Order.shift_le side).wk (ψ := lt k (sh (length R)))
  have guards : Δ ⊢[PRAAx] realGuard (sh R) (sh J) (leftNumerator (sh N) (reportHeightDivisions (sh R)) (sh a))
        (meshDenominator (sh N) (reportHeightDivisions (sh R))) one (safetyDenominator (sh R)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_realGuard,subst_leftNumerator,subst_meshDenominator,
      subst_reportHeightDivisions,subst_safetyDenominator,one,PTm.subst_succ,PTm.subst_zero] using
      guard.shift.wk (ψ := lt k (sh (length R)))
  have point := (actual_left_pole_cost_le_report (sh J) (sh R) (sh N) (sh a) (sh b) (sh A) (sh j) k top
    (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk hbs hjs live sides guards).andE₂.andE₂
  let Q₁ := reportHeightDivisions (sh R)
  let F₁ := sh A*(num 8*sh N)
  let S₁ := sh A*meshDenominator (sh N) Q₁
  let L₁ := sh A*leftNumerator (sh N) Q₁ (sh a)
  let U₁ := sh A*heightNumerator (sh J) (sh N) Q₁ (sh b)
  let x₁ := reportIndex F₁ (sh j) U₁ top
  have hv : sh V = entry (queryRows (sh J) S₁ L₁ U₁) (sh j) := by
    simp only [sh,Syn.shift,V,S,L,U,Q,S₁,L₁,U₁,Q₁,subst_entry,subst_queryRows,
      PTm.subst_mul,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,subst_reportHeightDivisions]
  have hc : sh C = gridPoint (sh J) (quo x₁ Q₁) (sh R) (sh N) (sh a) (rem x₁ Q₁) top := by
    simp only [sh,Syn.shift,C,t,i,x,F,U,Q,x₁,F₁,U₁,Q₁,subst_gridPoint,subst_ap2,
      subst_reportIndex,PTm.subst_mul,PTm.subst_num,subst_heightNumerator,subst_reportHeightDivisions]
  have transported : Δ ⊢[PRAAx] le
      (roundedNumerator (valueRounding (sh R)) (safetyDenominator (sh R)) (qsub (sh V) (entry (sh R) k)))
      (roundedNumerator (valueRounding (sh R)) (safetyDenominator (sh R)) (qsub (sh C) (entry (sh R) k))+one) := by
    rw [hv, hc]
    exact point
  have first := row_at (Γ := Δ) mask (sh R) (sh p) (sh V) k
  have second := row_at (Γ := Δ) mask (sh R) (sh p) (sh C) k
  let bit := inst2 mask k (sh p)
  have weighted := le_congr
    ((congrMul (.eqRefl one) first).eqTrans (one_mul _)).eqSymm
    ((congrAdd ((congrMul (.eqRefl one) second).eqTrans (one_mul _)) (one_mul bit)).eqSymm)
    (le_congr (.eqRefl _) (by dsimp only [bit]; ipra_ring) (mul_le_mul_left bit transported))
  simpa only [sh,Δ,k,bit,Syn.shift,subst_rowData,one,PTm.subst_succ,PTm.subst_zero] using weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportCostAggregation
