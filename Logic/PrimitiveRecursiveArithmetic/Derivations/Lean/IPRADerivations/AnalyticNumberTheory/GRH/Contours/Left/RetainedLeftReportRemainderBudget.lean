import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedReportBudget

/-! Spend the original 850-unit base of the selected report score on the
analytic remainder, with the exact finite pole-cost rounding exposed. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportRemainderBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedLeftBinWeights (weightNumerator)
open RetainedLeftMaskedBinArea (markedPoleBody markedData)
open RetainedLeftWeightedLocalRows (reportRowBody reportRowData subst_reportRowData)
open RetainedLeftWeightedReportBudget (report_bin_node_sum)
open RetainedLeftWeightedScore (binCaps binScore matrixData subst_matrixData scoreMatrix score_cell_at
  signedData weightedChargeBody weightedChargeMass weighted_charge_at reportScoreBody reportScoreData
  reportBudget find_weighted_mark_of_bin_caps)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)
open RetainedLeftMarkAggregate (findMark)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem augmented_bin_le_score (mask charge : PTm 2) (J H R N a T C u j : PTm n) (top : Bool)
    (cap : Γ ⊢[PRAAx] le (C*ap2 (sumF mask) (length R) (entry T j)) (num 45*inst2 charge j u)) :
    let Q := reportHeightDivisions R
    let W := valueRounding R
    let L := BlockSum.blkB (reportRowBody mask top)
    let S := scoreMatrix mask charge top
    let w := inst2 (weightedChargeBody charge) j (pairT (pairT J H) u)
    Γ ⊢[PRAAx] le (C*inst2 L j (pairT Q (reportRowData J H R N a T))+(num 850*Q*W)*w)
      (inst2 (rowB S) j (pairT a (matrixData J H R N C u T))+(num 45*Q)*w) := by
  intro Q W L S w
  let E := inst2 charge j u
  let weight := weightNumerator J H j
  let pole := inst2 (markedPoleBody mask top) a (markedData J j R N (entry T j))
  let count := ap2 (sumF mask) (length R) (entry T j)
  let base := num 850*E
  let rooms := (base+num 3*C)*Q*W+C*pole
  let P := C*pole+base*Q*W
  have wReader : Γ ⊢[PRAAx] w ≐ weight*E := weighted_charge_at charge J H u j
  have left : Γ ⊢[PRAAx] C*inst2 L j (pairT Q (reportRowData J H R N a T))+(num 850*Q*W)*w ≐
      weight*(P+Q*(C*count)) :=
    (congrAdd (congrMul (.eqRefl C) (report_bin_node_sum mask J H R N a T j top))
      (congrMul (.eqRefl _) wReader)).eqTrans
      (by change Γ ⊢[PRAAx] C*(weight*(pole+Q*count))+(num 850*Q*W)*(weight*E) ≐
        weight*((C*pole+(num 850*E)*Q*W)+Q*(C*count))
          ipra_ring)
  have cell : Γ ⊢[PRAAx] inst2 (rowB S) j (pairT a (matrixData J H R N C u T)) ≐ weight*rooms := by
    rw [inst2_rowB]
    exact (congrInst3 S (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      (score_cell_at mask charge J H R N C u T a j top)
  have right : Γ ⊢[PRAAx] inst2 (rowB S) j (pairT a (matrixData J H R N C u T))+(num 45*Q)*w ≐
      weight*(rooms+Q*(num 45*E)) :=
    (congrAdd cell (congrMul (.eqRefl _) wReader)).eqTrans (by ipra_ring)
  have hp : Γ ⊢[PRAAx] le P rooms :=
    le_congr (add_comm _ _) (.eqRefl _)
      (add_le_add_right (C*pole) (mul_le_mul_right W (mul_le_mul_right Q (le_add_right base (num 3*C)))))
  have hc : Γ ⊢[PRAAx] le (C*count) (num 45*E) := cap
  exact le_congr left.eqSymm right.eqSymm
    (mul_le_mul_left weight (add_le_add₂ hp (mul_le_mul_left Q hc)))

/-- The weighted signed report nodes, including the exact 850 remainder
reserve, fit the score plus only the counted rounding allowance. -/
theorem signed_report_nodes_with_remainder_le_score (mask charge : PTm 2)
    (J H R N a T C u : PTm n) (top : Bool)
    (caps : Γ ⊢[PRAAx] binCaps mask charge J R C u T) :
    let Q := reportHeightDivisions R
    let W := valueRounding R
    let A := weightedChargeMass charge J H u
    let cost := ap2 (sumF (reportRowBody mask top)) (succ J*Q) (reportRowData J H R N a T)
    Γ ⊢[PRAAx] le (C*cost+(num 850*Q*W)*A)
      (inst2 (oB (scoreMatrix mask charge top)) a (signedData J H R N C u T)+(num 45*Q)*A) := by
  intro Q W A cost
  let f := reportRowBody mask top
  let g := scoreMatrix mask charge top
  let w := weightedChargeBody charge
  let p := reportRowData J H R N a T
  let x := pairT (pairT J H) u
  let z := matrixData J H R N C u T
  let L := BlockSum.blkB f
  have bound := sum_weighted_pair_le (Γ := Γ) L w (rowB g) w C (num 850*Q*W) one (num 45*Q)
    (pairT Q p) x (pairT a z) x (succ J) (.allI (.impI (by
      let sh (t : PTm n) := Syn.shift t
      let j : PTm (n+1) := var 0
      let Δ := lt j (sh (succ J)) :: Γ.map Fm.shift
      have live : Δ ⊢[PRAAx] lt j (sh (succ J)) := .hyp0
      have hit := (caps.allOpen.wk.impE live).andE₂
      have row := augmented_bin_le_score mask charge (sh J) (sh H) (sh R) (sh N) (sh a) (sh T) (sh C) (sh u)
        j top hit
      let s := inst2 (rowB g) j (pairT (sh a) (matrixData (sh J) (sh H) (sh R) (sh N) (sh C) (sh u) (sh T)))
      have read : Δ ⊢[PRAAx] one*s ≐ s := one_mul _
      have convert := le_congr (.eqRefl _) (congrAdd read (.eqRefl _)).eqSymm row
      simpa only [Δ,sh,j,Syn.shift,Q,W,L,f,g,w,p,x,z,s,subst_pairT,subst_reportHeightDivisions,
        subst_reportRowData,subst_matrixData,valueRounding,subst_length,PTm.subst_num,PTm.subst_mul,
        one,PTm.subst_succ,PTm.subst_zero] using convert)))
  have left : Γ ⊢[PRAAx] C*ap2 (sumF L) (succ J) (pairT Q p)+(num 850*Q*W)*A ≐
      C*cost+(num 850*Q*W)*A :=
    congrAdd (congrMul (.eqRefl C) (BlockSum.block_sum f (succ J) Q p)).eqSymm (.eqRefl _)
  have right : Γ ⊢[PRAAx] one*ap2 (sumF (rowB g)) (succ J) (pairT a z)+(num 45*Q)*A ≐
      inst2 (oB g) a (signedData J H R N C u T)+(num 45*Q)*A :=
    congrAdd ((one_mul _).eqTrans (oB_at g a (succ J) z).eqSymm) (.eqRefl _)
  exact le_congr left right bound

/-- The same literal score pays the report nodes on both signed bins
and their entire analytic reserve, with one explicit rounding allowance. -/
theorem report_nodes_with_remainder_le_score (mask charge : PTm 2)
    (J H R N a lo hi C u : PTm n)
    (lower : Γ ⊢[PRAAx] binCaps mask charge J R C u lo)
    (upper : Γ ⊢[PRAAx] binCaps mask charge J R C u hi) :
    let Q := reportHeightDivisions R
    let W := valueRounding R
    let A := weightedChargeMass charge J H u
    let low := ap2 (sumF (reportRowBody mask false)) (succ J*Q) (reportRowData J H R N a lo)
    let high := ap2 (sumF (reportRowBody mask true)) (succ J*Q) (reportRowData J H R N a hi)
    Γ ⊢[PRAAx] le (C*(low+high)+(num 850*Q*W)*(A+A))
      (inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u hi lo)+(num 45*Q)*(A+A)) := by
  intro Q W A low high
  let gLo := oB (scoreMatrix mask charge false)
  let gHi := oB (scoreMatrix mask charge true)
  let xLo := signedData J H R N C u lo
  let xHi := signedData J H R N C u hi
  let SLo := inst2 gLo a xLo
  let SHi := inst2 gHi a xHi
  let G := inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u hi lo)
  let allowance := num 45*Q
  let reserve := num 850*Q*W
  have sumLo : Γ ⊢[PRAAx] le (C*low+reserve*A) (SLo+allowance*A) :=
    signed_report_nodes_with_remainder_le_score mask charge J H R N a lo C u false lower
  have sumHi : Γ ⊢[PRAAx] le (C*high+reserve*A) (SHi+allowance*A) :=
    signed_report_nodes_with_remainder_le_score mask charge J H R N a hi C u true upper
  have read : Γ ⊢[PRAAx] G ≐ SHi+SLo := PairedSum.mix_at gHi gLo a xHi xLo
  have lhs : Γ ⊢[PRAAx] (C*low+reserve*A)+(C*high+reserve*A) ≐ C*(low+high)+reserve*(A+A) := by ipra_ring
  have rhs : Γ ⊢[PRAAx] (SLo+allowance*A)+(SHi+allowance*A) ≐ (SHi+SLo)+allowance*(A+A) := by ipra_ring
  exact le_congr lhs (rhs.eqTrans (congrAdd read.eqSymm (.eqRefl _))) (add_le_add₂ sumLo sumHi)

/-- At the same computed passing mark, the original 2000-unit score and
the separate finite rounding charge cost at most 2045 signed units. -/
theorem report_nodes_with_remainder_at_mark (mask charge : PTm 2) (J H R y h lo hi C u : PTm n)
    (lower : Γ ⊢[PRAAx] binCaps mask charge J R C u lo)
    (upper : Γ ⊢[PRAAx] binCaps mask charge J R C u hi) :
    let Q := reportHeightDivisions R
    let W := valueRounding R
    let A := weightedChargeMass charge J H u
    let N := reportLeftDivisions R J y h
    let a := findMark (reportScoreBody mask charge) (reportScoreData J H R N C u hi lo)
      J R N (reportBudget charge J H R u)
    let low := ap2 (sumF (reportRowBody mask false)) (succ J*Q) (reportRowData J H R N a lo)
    let high := ap2 (sumF (reportRowBody mask true)) (succ J*Q) (reportRowData J H R N a hi)
    Γ ⊢[PRAAx] le (C*(low+high)+(num 850*Q*W)*(A+A)) (num 2045*(Q*W)*(A+A)) := by
  intro Q W A N a low high
  have pay := report_nodes_with_remainder_le_score mask charge J H R N a lo hi C u lower upper
  have passing := find_weighted_mark_of_bin_caps mask charge J H R y h C u hi lo upper lower
  have score : Γ ⊢[PRAAx] le (inst2 (reportScoreBody mask charge) a (reportScoreData J H R N C u hi lo))
      (num 2000*(Q*W)*(A+A)) := passing.andE₂.andE₂
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ _
  have allowance : Γ ⊢[PRAAx] le ((num 45*Q)*(A+A)) (num 45*(Q*W)*(A+A)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left ((num 45*Q)*(A+A)) hW)
  exact le_trans pay (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ score allowance))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftReportRemainderBudget
