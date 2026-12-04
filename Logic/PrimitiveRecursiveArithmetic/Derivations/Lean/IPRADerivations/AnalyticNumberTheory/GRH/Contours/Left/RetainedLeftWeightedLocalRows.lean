import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinMask
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftReportRowSum
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinWeights
import IPRADerivations.Foundations.GuardedTotalization

/-! The rounded left-row pole costs for the computed signed masks and weights. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedLocalRows

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedHorizontalCostSample (subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalMarkedResidual (height_mesh_positive)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftContourFold (queryRows subst_queryRows)
open RetainedLeftPoleGrid (gridPoint subst_gridPoint)
open RetainedLeftReportCellTransport (reportIndex subst_reportIndex lower_reflected_report_index
  upper_shifted_report_index center_report_index)
open RetainedLeftReportCostAggregation (maskedRowCost subst_maskedRowCost actual_left_masked_row_cost_le_report
  subst_meshDenominator subst_leftNumerator subst_heightNumerator)
open RetainedLeftReportRowSum (left_row_sum_le_report)
open RetainedRectangleRootSelection (heightNumerator leftNumerator meshDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedVerticalContourClearance (realGuard subst_realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Weighted report-node pole cost with the exact charge for rounding the
selected occurrences. The same fixed bin mask is read at every node of the bin. -/
def reportNodeCost (mask : PTm 2) (J H R N a T x : PTm n) (top : Bool) : PTm n :=
  let Q := reportHeightDivisions R
  let t := quo x Q
  let p := entry T t
  weightNumerator J H t *
    (maskedRowCost mask R p (gridPoint J t R N a (rem x Q) top)+ap2 (sumF mask) (length R) p)

ipra_subst reportNodeCost [subst_reportHeightDivisions, subst_weightNumerator, subst_entry,
  subst_maskedRowCost, subst_gridPoint, subst_length]

/-- Weight the literal refined row by the bin assigned to its signed coordinate. -/
def actualNodeCost (mask : PTm 2) (J H R F U V T j : PTm n) (top : Bool) : PTm n :=
  let t := quo (reportIndex F j U top) (reportHeightDivisions R)
  weightNumerator J H t*maskedRowCost mask R (entry T t) (entry V j)

ipra_subst actualNodeCost [subst_reportHeightDivisions, subst_weightNumerator, subst_reportIndex,
  subst_maskedRowCost, subst_entry]

/-- The same literal weight and mask data are used on both sides of the
rounded row comparison. The supplied report index can be a quotient read
after reflecting or shifting the literal row. -/
theorem actual_node_cost_le_report (mask : PTm 2) (J H R N a b A T j x : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R))
    (hx : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] reportIndex (A*(num 8*N)) j U top ≐ x) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let V := queryRows J (A*meshDenominator N Q) (A*leftNumerator N Q a) U
    Γ ⊢[PRAAx] le (actualNodeCost mask J H R F U V T j top) (reportNodeCost mask J H R N a T x top) := by
  intro Q F U V
  let y := reportIndex F j U top
  let t := quo y Q
  have row := actual_left_masked_row_cost_le_report mask J R N a b A j (entry T t) top
    hA hN hb hj side guard
  have cost : Γ ⊢[PRAAx] reportNodeCost mask J H R N a T y top ≐ reportNodeCost mask J H R N a T x top := by
    ipra_congr (reportNodeCost mask (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) top : PTm 7)
      with [.eqRefl J,.eqRefl H,.eqRefl R,.eqRefl N,.eqRefl a,.eqRefl T,hx] using [subst_reportNodeCost]
  exact le_congr (.eqRefl _) cost (mul_le_mul_left (weightNumerator J H t) row)

def reportRowData (J H R N a T : PTm n) : PTm n :=
  pairT (pairT (pairT J H) (pairT R N)) (pairT a T)

ipra_subst reportRowData

def reportRowBody (mask : PTm 2) (top : Bool) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let jh := fstT x
  let rn := sndT x
  reportNodeCost mask (fstT jh) (sndT jh) (fstT rn) (sndT rn) (fstT y) (sndT y) (var 0) top

theorem report_row_at (mask : PTm 2) (J H R N a T i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (reportRowBody mask top) i (reportRowData J H R N a T) ≐
      reportNodeCost mask J H R N a T i top := by
  simp only [reportRowBody, inst2, subst_reportNodeCost, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have x := fst_pair (Γ := Γ) (pairT (pairT J H) (pairT R N)) (pairT a T)
  have y := snd_pair (Γ := Γ) (pairT (pairT J H) (pairT R N)) (pairT a T)
  ipra_congr (reportNodeCost mask (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) top : PTm 7)
    with [x.fstE.fstE,x.fstE.sndE,x.sndE.fstE,x.sndE.sndE,y.fstE,y.sndE,.eqRefl i]
    using [subst_reportNodeCost, reportRowData]

def signedNodeCost (mask : PTm 2) (J H R F U V lowerBins upperBins j : PTm n) : PTm n :=
  sel (ltBit j U) (actualNodeCost mask J H R F U V lowerBins j false) (actualNodeCost mask J H R F U V upperBins j true)

ipra_subst signedNodeCost [sel, subst_ltBit, subst_actualNodeCost]

def actualRowData (J H R F U V lowerBins upperBins : PTm n) : PTm n :=
  pairT (pairT (pairT J H) (pairT R F)) (pairT (pairT U V) (pairT lowerBins upperBins))

ipra_subst actualRowData

def actualRowBody (mask : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let jh := fstT x
  let rf := sndT x
  let uv := fstT y
  let bins := sndT y
  signedNodeCost mask (fstT jh) (sndT jh) (fstT rf) (sndT rf) (fstT uv) (sndT uv)
    (fstT bins) (sndT bins) (var 0)

theorem actual_row_at (mask : PTm 2) (J H R F U V lowerBins upperBins j : PTm n) :
    Γ ⊢[PRAAx] inst2 (actualRowBody mask) j (actualRowData J H R F U V lowerBins upperBins) ≐
      signedNodeCost mask J H R F U V lowerBins upperBins j := by
  simp only [actualRowBody, inst2, subst_signedNodeCost, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have x := fst_pair (Γ := Γ) (pairT (pairT J H) (pairT R F)) (pairT (pairT U V) (pairT lowerBins upperBins))
  have y := snd_pair (Γ := Γ) (pairT (pairT J H) (pairT R F)) (pairT (pairT U V) (pairT lowerBins upperBins))
  ipra_congr (signedNodeCost mask (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [x.fstE.fstE,x.fstE.sndE,x.sndE.fstE,x.sndE.sndE,y.fstE.fstE,y.fstE.sndE,y.sndE.fstE,y.sndE.sndE,.eqRefl j]
    using [subst_signedNodeCost, actualRowData]

theorem negative_node_cost (mask : PTm 2) (J H R F U V lowerBins upperBins j : PTm n) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] signedNodeCost mask J H R F U V lowerBins upperBins j ≐ actualNodeCost mask J H R F U V lowerBins j false :=
  sel_one ((lt_bit_one_iff _ _).iffMpr hj)

theorem nonnegative_node_cost (mask : PTm 2) (J H R F U V lowerBins upperBins j : PTm n) (hj : Γ ⊢[PRAAx] le U j) :
    Γ ⊢[PRAAx] signedNodeCost mask J H R F U V lowerBins upperBins j ≐ actualNodeCost mask J H R F U V upperBins j true := by
  have zeroBit : Γ ⊢[PRAAx] ltBit j U ≐ zero := by
    refine .orE (lt_bit_cases j U) Prf.hyp0 ?_
    exact .botE _ (le_lt_absurd _ hj.wk ((lt_bit_one_iff _ _).wk.iffMp Prf.hyp0))
  exact sel_zero zeroBit

/-- The literal bin mask parameter used on the signed contour row. -/
def assignedBinData (R F U lowerBins upperBins j : PTm n) : PTm n :=
  let Q := reportHeightDivisions R
  sel (ltBit j U) (entry lowerBins (quo (reportIndex F j U false) Q))
    (entry upperBins (quo (reportIndex F j U true) Q))

ipra_subst assignedBinData [sel,subst_ltBit,subst_entry,subst_reportIndex,subst_reportHeightDivisions]

/-- The original report weight numerator at the same assigned bin. -/
def assignedBinWeight (J H R F U j : PTm n) : PTm n :=
  let Q := reportHeightDivisions R
  sel (ltBit j U) (weightNumerator J H (quo (reportIndex F j U false) Q))
    (weightNumerator J H (quo (reportIndex F j U true) Q))

ipra_subst assignedBinWeight [sel,subst_ltBit,subst_weightNumerator,subst_reportIndex,subst_reportHeightDivisions]

/-- The actual row cost uses the same signed mask parameter as the
Gaussian root sum and the same weight as the stored kernel bound. -/
theorem signed_node_factors (mask : PTm 2) (J H R F U V lowerBins upperBins j : PTm n) :
    Γ ⊢[PRAAx] signedNodeCost mask J H R F U V lowerBins upperBins j ≐
      assignedBinWeight J H R F U j*maskedRowCost mask R (assignedBinData R F U lowerBins upperBins j) (entry V j) := by
  let T := assignedBinData R F U lowerBins upperBins j
  let W := assignedBinWeight J H R F U j
  let Z := entry V j
  have factor {Δ : List (Fm PTm n)} {t data : PTm n}
      (w : Δ ⊢[PRAAx] W ≐ weightNumerator J H t) (p : Δ ⊢[PRAAx] T ≐ data) :
      Δ ⊢[PRAAx] W*maskedRowCost mask R T Z ≐ weightNumerator J H t*maskedRowCost mask R data Z := by
    apply congrMul w
    ipra_congr (maskedRowCost mask (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl R,p,.eqRefl Z] using [subst_maskedRowCost]
  refine .orE (lt_bit_cases j U) ?_ ?_
  · let Δ := (ltBit j U ≐ zero) :: Γ
    have bit : Δ ⊢[PRAAx] ltBit j U ≐ zero := .hyp0
    exact (sel_zero bit).eqTrans (factor (sel_zero bit) (sel_zero bit)).eqSymm
  · let Δ := (ltBit j U ≐ one) :: Γ
    have bit : Δ ⊢[PRAAx] ltBit j U ≐ one := .hyp0
    exact (sel_one bit).eqTrans (factor (sel_one bit) (sel_one bit)).eqSymm

/-- All literal refined rows use the same signed report masks and bin weights.
Each report node pays for a block of refined rows, with a separate center
charge and exactly one rounding unit per selected occurrence and row. -/
theorem weighted_left_rows_le_report (mask : PTm 2) (J H R N a b A lowerBins upperBins : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J N (reportHeightDivisions R) b))
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let V := queryRows J (A*meshDenominator N Q) (A*leftNumerator N Q a) U
    let B := succ J*Q
    let lo := ap2 (sumF (reportRowBody mask false)) B (reportRowData J H R N a lowerBins)
    let hi := ap2 (sumF (reportRowBody mask true)) B (reportRowData J H R N a upperBins)
    Γ ⊢[PRAAx] le (ap2 (sumF (actualRowBody mask)) (two*U) (actualRowData J H R F U V lowerBins upperBins))
      (F*(lo+hi)+reportNodeCost mask J H R N a upperBins zero true) := by
  intro Q F U V B lo hi
  have hF : Γ ⊢[PRAAx] le one F :=
    Common.one_le_mul _ _ hA (Common.one_le_mul _ _ (Common.one_le_succ (num 7)) hN)
  have fit : Γ ⊢[PRAAx] le U (B*F) :=
    le_congr (by dsimp only [U,F,heightNumerator]; ipra_ring) (by dsimp only [B]; ipra_ring)
      (mul_le_mul_left F (add_le_add_left (J*Q) hb))
  let sh (z : PTm n) := Syn.shift z
  let k : PTm (n+1) := var 0
  let Q' := reportHeightDivisions (sh R)
  let F' := sh A*(num 8*sh N)
  let U' := sh A*heightNumerator (sh J) (sh N) Q' (sh b)
  let V' := queryRows (sh J) (sh A*meshDenominator (sh N) Q') (sh A*leftNumerator (sh N) Q' (sh a)) U'
  have fShift : sh F = F' := by
    simp only [sh, Syn.shift, F, F', PTm.subst_mul, PTm.subst_num]
  have uShift : sh U = U' := by
    simp only [sh, Syn.shift, U, U', Q, Q', PTm.subst_mul, subst_heightNumerator, subst_reportHeightDivisions]
  have vShift : sh V = V' := by
    simp only [V, V', sh, Syn.shift, Q, Q', U, U', subst_queryRows, PTm.subst_mul, subst_meshDenominator,
      subst_leftNumerator, subst_heightNumerator, subst_reportHeightDivisions]
  have bs : Γ.map Fm.shift ⊢[PRAAx] le (sh b) Q' := by
    simpa only [Q,Q',sh,Syn.shift,subst_reportHeightDivisions] using Order.shift_le hb
  have gs : Γ.map Fm.shift ⊢[PRAAx] realGuard (sh R) (sh J) (leftNumerator (sh N) Q' (sh a))
      (meshDenominator (sh N) Q') one (safetyDenominator (sh R)) := by
    simpa only [Q,Q',sh,Syn.shift,Fm.shift,subst_realGuard,subst_leftNumerator,subst_meshDenominator,
      subst_reportHeightDivisions,subst_safetyDenominator,one,PTm.subst_succ,PTm.subst_zero] using guard.shift
  have hULe : Γ.map Fm.shift ⊢[PRAAx] le one U' := by rw [← uShift]; exact Order.shift_one_le hU
  refine le_congr (.eqRefl _) (congrAdd (.eqRefl _) (report_row_at mask J H R N a upperBins zero true))
    (left_row_sum_le_report (actualRowBody mask) (reportRowBody mask false) (reportRowBody mask true)
      U B F (actualRowData J H R F U V lowerBins upperBins) (reportRowData J H R N a lowerBins) (reportRowData J H R N a upperBins)
      hU hF fit (.allI (.impI ?_)) (.allI (.impI ?_)) ?_)
  · let Δ := lt k (sh U) :: Γ.map Fm.shift
    let j := monus U' (succ k)
    have live : Δ ⊢[PRAAx] lt k U' := by rw [← uShift]; exact .hyp0
    have ord := lower_reflected_report_index F' U' k live
    have size : Δ ⊢[PRAAx] U'+U' ≐ two*U' := by ipra_ring
    have stays := lt_of_lt_of_le ord.andE₁ (le_congr (.eqRefl _) size (le_add_right U' U'))
    have row := actual_node_cost_le_report mask (sh J) (sh H) (sh R) (sh N) (sh a) (sh b) (sh A)
      (sh lowerBins) j (quo k F') false (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk bs.wk
      stays (le_of_lt ord.andE₁) gs.wk ord.andE₂
    have left := (actual_row_at (Γ := Δ) mask (sh J) (sh H) (sh R) F' U' V' (sh lowerBins) (sh upperBins) j).eqTrans
      (negative_node_cost mask (sh J) (sh H) (sh R) F' U' V' (sh lowerBins) (sh upperBins) j ord.andE₁)
    have right := report_row_at (Γ := Δ) mask (sh J) (sh H) (sh R) (sh N) (sh a) (sh lowerBins) (quo k F') false
    simpa only [← uShift,← vShift,← fShift,Δ,k,j,sh,Syn.shift,subst_reportRowData,subst_actualRowData] using
      le_congr left.eqSymm right.eqSymm row
  · let Δ := lt k (sh (pred U)) :: Γ.map Fm.shift
    let j := U'+succ k
    have live : Δ ⊢[PRAAx] lt k (pred U') := by
      rw [← uShift]
      simpa only [sh,Syn.shift,PTm.subst_pred,Δ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt k (sh (pred U)))
    have ord := upper_shifted_report_index F' U' k (lt_of_le_of_lt live (Common.pred_lt (Common.pos_of_one_le hULe.wk)))
    have row := actual_node_cost_le_report mask (sh J) (sh H) (sh R) (sh N) (sh a) (sh b) (sh A)
      (sh upperBins) j (quo k F') true (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk bs.wk
      ord.andE₁ ord.andE₂.andE₁ gs.wk ord.andE₂.andE₂
    have left := (actual_row_at (Γ := Δ) mask (sh J) (sh H) (sh R) F' U' V' (sh lowerBins) (sh upperBins) j).eqTrans
      (nonnegative_node_cost mask (sh J) (sh H) (sh R) F' U' V' (sh lowerBins) (sh upperBins) j ord.andE₂.andE₁)
    have right := report_row_at (Γ := Δ) mask (sh J) (sh H) (sh R) (sh N) (sh a) (sh upperBins) (quo k F') true
    simpa only [← uShift,← vShift,← fShift,Δ,k,j,sh,Syn.shift,subst_reportRowData,subst_actualRowData] using
      le_congr left.eqSymm right.eqSymm row
  · have size : Γ ⊢[PRAAx] U+U ≐ two*U := by ipra_ring
    have live : Γ ⊢[PRAAx] lt U (two*U) :=
      le_congr (succ_eq_add_one U).eqSymm size (add_le_add_left U (show Γ ⊢[PRAAx] le one U from hU))
    have row := actual_node_cost_le_report mask J H R N a b A upperBins U zero true
      hA hN hb live (le_refl U) guard (center_report_index F U true)
    have left := (actual_row_at (Γ := Γ) mask J H R F U V lowerBins upperBins U).eqTrans
      (nonnegative_node_cost mask J H R F U V lowerBins upperBins U (le_refl U))
    exact le_congr left.eqSymm (report_row_at mask J H R N a upperBins zero true).eqSymm row

/-- Use the retained radius tables to compute the original masks in both
signed bins before summing the refined row costs. -/
theorem computed_weighted_left_rows_le_report (J H R N a b A lowerRadii upperRadii : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J N (reportHeightDivisions R) b))
    (guard : let Q := reportHeightDivisions R
      Γ ⊢[PRAAx] realGuard R J (leftNumerator N Q a) (meshDenominator N Q) one (safetyDenominator R)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let V := queryRows J (A*meshDenominator N Q) (A*leftNumerator N Q a) U
    let B := succ J*Q
    let mask := RetainedLeftBinMask.mask
    let lowerBins := RetainedLeftBinMask.dataTable J R lowerRadii false
    let upperBins := RetainedLeftBinMask.dataTable J R upperRadii true
    let lo := ap2 (sumF (reportRowBody mask false)) B (reportRowData J H R N a lowerBins)
    let hi := ap2 (sumF (reportRowBody mask true)) B (reportRowData J H R N a upperBins)
    Γ ⊢[PRAAx] le (ap2 (sumF (actualRowBody mask)) (two*U) (actualRowData J H R F U V lowerBins upperBins))
      (F*(lo+hi)+reportNodeCost mask J H R N a upperBins zero true) :=
  weighted_left_rows_le_report RetainedLeftBinMask.mask J H R N a b A
    (RetainedLeftBinMask.dataTable J R lowerRadii false) (RetainedLeftBinMask.dataTable J R upperRadii true)
    hA hN hb hU guard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftWeightedLocalRows
