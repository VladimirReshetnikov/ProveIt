import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedLocalRows
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedScore

/-! Identify weighted left report-node blocks with the original report score. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedReportBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedHorizontalMarkedResidual (height_mesh_positive)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftMaskedBinArea (gridData subst_gridData sampleMatrix markedPoleBody markedData subst_markedData)
open RetainedLeftPoleGrid (gridPoint subst_gridPoint)
open RetainedLeftReportCostAggregation (maskedRowCost subst_maskedRowCost marked_masked_row)
open RetainedLeftContourFold (queryRows)
open RetainedLeftWeightedLocalRows (reportNodeCost reportRowBody reportRowData subst_reportRowData report_row_at
  actualRowBody actualRowData weighted_left_rows_le_report)
open RetainedLeftWeightedScore (binCaps binScore matrixData subst_matrixData scoreMatrix score_cell_at
  signedData reportScoreBody reportScoreData reportBudget find_weighted_mark_of_bin_caps)
open RetainedLeftMarkAggregate (findMark)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem report_node_at_grid (mask : PTm 2) (J H R N a T j i : PTm n) (top : Bool)
    (hi : Γ ⊢[PRAAx] lt i (reportHeightDivisions R)) :
    let Q := reportHeightDivisions R
    let p := entry T j
    Γ ⊢[PRAAx] reportNodeCost mask J H R N a T (j*Q+i) top ≐ weightNumerator J H j*
      (maskedRowCost mask R p (gridPoint J j R N a i top)+ap2 (sumF mask) (length R) p) := by
  intro Q p
  have qr := BlockSum.qr_block (Common.pos_of_one_le (height_mesh_positive (Γ := Γ) R)) hi (i := j)
  let t := quo (j*Q+i) Q
  let k := rem (j*Q+i) Q
  have bin : Γ ⊢[PRAAx] entry T t ≐ p := by
    ipra_congr (entry (var 0) (var 1) : PTm 2)
      with [.eqRefl T,qr.andE₁] using [subst_entry]
  have w : Γ ⊢[PRAAx] weightNumerator J H t ≐ weightNumerator J H j := by
    ipra_congr (weightNumerator (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl J,.eqRefl H,qr.andE₁] using [subst_weightNumerator]
  have node : Γ ⊢[PRAAx] gridPoint J t R N a k top ≐ gridPoint J j R N a i top := by
    ipra_congr (gridPoint (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) top : PTm 6)
      with [.eqRefl J,qr.andE₁,.eqRefl R,.eqRefl N,.eqRefl a,qr.andE₂] using [subst_gridPoint]
  have poles : Γ ⊢[PRAAx] maskedRowCost mask R (entry T t) (gridPoint J t R N a k top) ≐
      maskedRowCost mask R p (gridPoint J j R N a i top) := by
    ipra_congr (maskedRowCost mask (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl R,bin,node] using [subst_maskedRowCost]
  exact congrMul w (congrAdd poles (congrAp2 (sumF mask) (.eqRefl _) bin))

private theorem report_row_cost_for_score (mask : PTm 2) (J H R N a T j i : PTm n) (top : Bool)
    (hi : Γ ⊢[PRAAx] lt i (reportHeightDivisions R)) :
    let Q := reportHeightDivisions R
    let p := entry T j
    let d := pairT (a*Q) (pairT (length R) (gridData J j R N p))
    Γ ⊢[PRAAx] inst2 (offB (reportRowBody mask top)) i (pairT (j*Q) (reportRowData J H R N a T)) ≐
      weightNumerator J H j*(inst2 (offB (oB (sampleMatrix mask top))) i d+ap2 (sumF mask) (length R) p) := by
  intro Q p d
  exact (inst2_offB_pair (reportRowBody mask top) i (j*Q) _).eqTrans
    ((report_row_at mask J H R N a T (j*Q+i) top).eqTrans
    ((report_node_at_grid mask J H R N a T j i top hi).eqTrans
      (congrMul (.eqRefl _) (congrAdd
        ((inst2_offB_pair (oB (sampleMatrix mask top)) i (a*Q) _).eqTrans
          (marked_masked_row mask J j R N a i p top hi)).eqSymm (.eqRefl _)))))

/-- The block of weighted report nodes is exactly the marked pole score plus
one masked count per report ordinate, with the same bin weight. -/
theorem report_bin_node_sum (mask : PTm 2) (J H R N a T j : PTm n) (top : Bool) :
    let Q := reportHeightDivisions R
    let p := entry T j
    Γ ⊢[PRAAx] inst2 (BlockSum.blkB (reportRowBody mask top)) j (pairT Q (reportRowData J H R N a T)) ≐
      weightNumerator J H j*
        (inst2 (markedPoleBody mask top) a (markedData J j R N p)+Q*ap2 (sumF mask) (length R) p) := by
  intro Q p
  let f := offB (oB (sampleMatrix mask top))
  let g := (var 1 : PTm 2)
  let d := pairT (a*Q) (pairT (length R) (gridData J j R N p))
  let count := ap2 (sumF mask) (length R) p
  let w := weightNumerator J H j
  refine (BlockSum.blk_at (reportRowBody mask top) j Q _).eqTrans ?_
  refine (sum_scale_bounded (offB (reportRowBody mask top)) (PairedSum.mixB f g) Q w
    (pairT d count) (pairT (j*Q) (reportRowData J H R N a T)) (.allI (.impI ?_))).eqTrans ?_
  · let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh Q) :: Γ.map Fm.shift
    let Q' := reportHeightDivisions (sh R)
    let p' := entry (sh T) (sh j)
    let d' := pairT (sh a*Q') (pairT (length (sh R)) (gridData (sh J) (sh j) (sh R) (sh N) p'))
    let count' := ap2 (sumF mask) (length (sh R)) p'
    have live : Δ ⊢[PRAAx] lt i Q' := by
      simpa only [Δ,sh,Syn.shift,Q,Q',subst_reportHeightDivisions] using
        (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh Q))
    have read := report_row_cost_for_score mask (sh J) (sh H) (sh R) (sh N) (sh a) (sh T) (sh j) i top live
    have pair := PairedSum.mix_at (Γ := Δ) f g i d' count'
    have fixed : inst2 g i count' = count' := by simp [g,inst2]
    rw [fixed] at pair
    have eq := read.eqTrans (congrMul (.eqRefl (weightNumerator (sh J) (sh H) (sh j))) pair.eqSymm)
    simpa only [Δ,sh,i,Syn.shift,Q,Q',p,p',d,d',count,count',w,subst_pairT,subst_gridData,subst_entry,
      subst_length,subst_ap2,subst_reportHeightDivisions,subst_weightNumerator,subst_reportRowData,PTm.subst_mul] using eq
  · refine congrMul (.eqRefl w) ((PairedSum.sum_mix f g Q d count).eqTrans ?_)
    exact congrAdd (BlockSum.blk_at (oB (sampleMatrix mask top)) a Q _).eqSymm (sum_const_param Q count)

private theorem report_bin_le_score (mask charge : PTm 2) (J H R N a T C u j : PTm n) (top : Bool)
    (cap : Γ ⊢[PRAAx] le (C*ap2 (sumF mask) (length R) (entry T j)) (num 45*inst2 charge j u)) :
    let Q := reportHeightDivisions R
    let L := BlockSum.blkB (reportRowBody mask top)
    let S := scoreMatrix mask charge top
    Γ ⊢[PRAAx] le (C*inst2 L j (pairT Q (reportRowData J H R N a T)))
      (inst2 (rowB S) j (pairT a (matrixData J H R N C u T))) := by
  intro Q L S
  let W := valueRounding R
  let E := inst2 charge j u
  let w := weightNumerator J H j
  let count := ap2 (sumF mask) (length R) (entry T j)
  let pole := inst2 (markedPoleBody mask top) a (markedData J j R N (entry T j))
  let base := num 850*E+num 3*C
  have scale : Γ ⊢[PRAAx] le (num 45) (num 850) :=
    le_of_eq_add (d := num 805) (by ipra_ring)
  have allowance : Γ ⊢[PRAAx] le (C*count) base :=
    le_trans cap (le_trans (mul_le_mul_right E scale) (le_add_right _ _))
  have rounding : Γ ⊢[PRAAx] le (C*(Q*count)) (base*Q*W) := by
    have wPos : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
    have useRounding : Γ ⊢[PRAAx] le (Q*base) (base*Q*W) :=
      le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (base*Q) wPos)
    exact le_congr (by ipra_ring) (.eqRefl _) (le_trans (mul_le_mul_left Q allowance) useRounding)
  have left : Γ ⊢[PRAAx] C*inst2 L j (pairT Q (reportRowData J H R N a T)) ≐ w*(C*pole+C*(Q*count)) :=
    (congrMul (.eqRefl C) (report_bin_node_sum mask J H R N a T j top)).eqTrans
      (by change Γ ⊢[PRAAx] C*(w*(pole+Q*count)) ≐ w*(C*pole+C*(Q*count)); ipra_ring)
  have right : Γ ⊢[PRAAx] inst2 (rowB S) j (pairT a (matrixData J H R N C u T)) ≐
      binScore mask charge J H R N C u T a j top := by
    rw [inst2_rowB]
    exact (congrInst3 S (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (score_cell_at mask charge J H R N C u T a j top)
  exact le_congr left.eqSymm (right.eqTrans (by
    change Γ ⊢[PRAAx] w*(base*Q*W+C*pole) ≐ w*(C*pole+base*Q*W)
    ipra_ring)).eqSymm (mul_le_mul_left w (add_le_add₂ (le_refl (C*pole)) rounding))

/-- The original signed score pays the masked pole cost and its per-node
rounding allowance, using the same mask, charge, and abscissa. -/
theorem signed_report_nodes_le_score (mask charge : PTm 2) (J H R N a T C u : PTm n) (top : Bool)
    (caps : Γ ⊢[PRAAx] binCaps mask charge J R C u T) :
    let Q := reportHeightDivisions R
    Γ ⊢[PRAAx] le (C*ap2 (sumF (reportRowBody mask top)) (succ J*Q) (reportRowData J H R N a T))
      (inst2 (oB (scoreMatrix mask charge top)) a (signedData J H R N C u T)) := by
  intro Q
  let f := reportRowBody mask top
  let g := scoreMatrix mask charge top
  let p := reportRowData J H R N a T
  let z := matrixData J H R N C u T
  let L := BlockSum.blkB f
  have bound := sum_scaled_le_weighted_pair (Γ := Γ) L (rowB g) (var 1) C one zero
    (pairT Q p) (pairT a z) zero (succ J) (.allI (.impI (by
      let sh (t : PTm n) := Syn.shift t
      let j : PTm (n+1) := var 0
      let Δ := lt j (sh (succ J)) :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt j (sh (succ J)) := .hyp0
      have hit := (caps.allOpen.wk.impE live).andE₂
      have row := report_bin_le_score mask charge (sh J) (sh H) (sh R) (sh N) (sh a) (sh T) (sh C) (sh u)
        j top hit
      let s := inst2 (rowB g) j (pairT (sh a) (matrixData (sh J) (sh H) (sh R) (sh N) (sh C) (sh u) (sh T)))
      have drop : Δ ⊢[PRAAx] one*s+zero*inst2 (var 1) j zero ≐ s :=
        (congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _)
      have convert := le_congr (.eqRefl _) drop.eqSymm row
      simpa only [Δ,sh,j,Syn.shift,Q,L,f,g,p,z,s,subst_pairT,subst_reportHeightDivisions,subst_reportRowData,
        subst_matrixData,one,PTm.subst_succ,PTm.subst_zero] using convert)))
  have paid := le_congr (.eqRefl _) ((congrAdd (one_mul _) (zero_mul _)).eqTrans (add_zero _)) bound
  exact le_congr (congrMul (.eqRefl C) (BlockSum.block_sum f (succ J) Q p)).eqSymm
    (oB_at g a (succ J) z).eqSymm paid

/-- Both complete signed grids are paid by the literal report score at the
same mark, including the charge scaling. -/
theorem report_nodes_le_score (mask charge : PTm 2) (J H R N a lowerBins upperBins C u : PTm n)
    (lowerCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u lowerBins)
    (upperCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u upperBins) :
    let B := succ J*reportHeightDivisions R
    let lo := ap2 (sumF (reportRowBody mask false)) B (reportRowData J H R N a lowerBins)
    let hi := ap2 (sumF (reportRowBody mask true)) B (reportRowData J H R N a upperBins)
    Γ ⊢[PRAAx] le (C*(lo+hi))
      (inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u upperBins lowerBins)) := by
  intro B lo hi
  have split := PairedSum.mix_at (Γ := Γ) (oB (scoreMatrix mask charge true))
    (oB (scoreMatrix mask charge false)) a (signedData J H R N C u upperBins) (signedData J H R N C u lowerBins)
  have upper := signed_report_nodes_le_score mask charge J H R N a upperBins C u true upperCaps
  have lower := signed_report_nodes_le_score mask charge J H R N a lowerBins C u false lowerCaps
  have scale : Γ ⊢[PRAAx] C*hi+C*lo ≐ C*(lo+hi) := by ipra_ring
  exact le_congr scale split.eqSymm (add_le_add₂ upper lower)

/-- The cleared literal left row sum is paid by the selected score. One
additional report-grid copy covers the center's separate contribution. -/
theorem weighted_left_rows_le_score (mask charge : PTm 2) (J H R N a b A lowerBins upperBins C u : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J N (reportHeightDivisions R) b))
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R))
    (lowerCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u lowerBins)
    (upperCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u upperBins) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let V := queryRows J (A*meshDenominator N Q) (A*leftNumerator N Q a) U
    Γ ⊢[PRAAx] le (C*ap2 (sumF (actualRowBody mask)) (two*U) (actualRowData J H R F U V lowerBins upperBins))
      (succ F*inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u upperBins lowerBins)) := by
  intro Q F U V
  let B := succ J*Q
  let lo := ap2 (sumF (reportRowBody mask false)) B (reportRowData J H R N a lowerBins)
  let hi := ap2 (sumF (reportRowBody mask true)) B (reportRowData J H R N a upperBins)
  let center := reportNodeCost mask J H R N a upperBins zero true
  have pos : Γ ⊢[PRAAx] lt zero B :=
    Common.one_le_mul _ _ (Common.one_le_succ J) (height_mesh_positive R)
  have centerLe : Γ ⊢[PRAAx] le center hi :=
    le_congr (report_row_at mask J H R N a upperBins zero true) (.eqRefl _)
      (sum_term_le (reportRowBody mask true) pos)
  have oneMore : Γ ⊢[PRAAx] F*(lo+hi)+(lo+hi) ≐ succ F*(lo+hi) := by ipra_ring
  have copies : Γ ⊢[PRAAx] le (F*(lo+hi)+center) (succ F*(lo+hi)) :=
    le_congr (.eqRefl _) oneMore
      (add_le_add₂ (le_refl (F*(lo+hi))) (le_trans centerLe (le_add_left hi lo)))
  have rows := weighted_left_rows_le_report mask J H R N a b A lowerBins upperBins hA hN hb hU guard
  have score := report_nodes_le_score mask charge J H R N a lowerBins upperBins C u lowerCaps upperCaps
  have scale : Γ ⊢[PRAAx] C*(succ F*(lo+hi)) ≐ succ F*(C*(lo+hi)) := by ipra_ring
  exact le_trans (le_congr (.eqRefl _) scale (mul_le_mul_left C (le_trans rows copies)))
    (mul_le_mul_left (succ F) score)

/-- Read the existing weighted passing mark and use its original report budget
to pay the weighted masked poles on every refined left row. -/
theorem weighted_left_rows_le_report_budget (mask charge : PTm 2) (J H R y h b A lowerBins upperBins C u : PTm n)
    (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one (reportLeftDivisions R J y h))
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J (reportLeftDivisions R J y h) (reportHeightDivisions R) b))
    (lowerCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u lowerBins)
    (upperCaps : Γ ⊢[PRAAx] binCaps mask charge J R C u upperBins) :
    let Q := reportHeightDivisions R
    let N := reportLeftDivisions R J y h
    let a := findMark (reportScoreBody mask charge) (reportScoreData J H R N C u upperBins lowerBins) J R N
      (reportBudget charge J H R u)
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let V := queryRows J (A*meshDenominator N Q) (A*leftNumerator N Q a) U
    Γ ⊢[PRAAx] le (C*ap2 (sumF (actualRowBody mask)) (two*U) (actualRowData J H R F U V lowerBins upperBins))
      (succ F*reportBudget charge J H R u) := by
  intro Q N a F U V
  have mark := find_weighted_mark_of_bin_caps mask charge J H R y h C u upperBins lowerBins upperCaps lowerCaps
  exact le_trans (weighted_left_rows_le_score mask charge J H R N a b A lowerBins upperBins C u
    hA hN hb hU mark.andE₂.andE₁ lowerCaps upperCaps) (mul_le_mul_left (succ F) mark.andE₂.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedReportBudget
