import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftAssignedChargeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExactLogRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge

/-! Use the original 850-unit exterior charge on every sampled row of
the original signed left edge. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorFold850

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open RetainedCenteredRadiusMark (radiusMarkAt)
open RetainedHorizontalWideChart (binCenter)
open RetainedHorizontalReturnedCost (sum_cost_bound)
open RetainedLeftAssignedBinChart (actual_left_query_in_bin_chart)
open RetainedLeftAssignedChargeMass (assignedCharge subst_chargeData chargeData chargeRow charge_row_at)
open RetainedLeftCommonCharge (chargeBody chargeDenominator chargeNumerator charge_body_at subst_chargeNumerator)
open RetainedLeftComputedBinMask (radiusTable subst_radiusTable radius_at)
open RetainedLeftBinDiskCount (binCount subst_binCount)
open RetainedLeftBinMask (mask data subst_data dataTable subst_dataTable data_at)
open RetainedLeftExactLogRemainder (exterior_row_bound_850)
open RetainedLeftExteriorFoldBudget (assignedBinIndex binCap subst_binCap signedBinCaps subst_signedBinCaps)
open RetainedLeftMaskedPoleFold (maskedWeightedRow complement contourData subst_contourData contourBody contour_row_at
  exteriorFold signedWeightBounds)
open RetainedLeftReportCellTransport (reportIndex actual_left_report_cell)
open RetainedLeftWeightedLocalRows (assignedBinData assignedBinWeight)
open RetainedLeftWeightedScore (binCaps)
open RetainedLeftContourFold (queryRows weightRows subst_queryRows subst_weightRows)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedLeftReportCostAggregation (subst_meshDenominator subst_leftNumerator subst_heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def computedBinTable (J R : PTm n) (top : Bool) : PTm n := dataTable J R (radiusTable J R top) top
ipra_subst computedBinTable [subst_dataTable,subst_radiusTable]

def countCap (q J R t : PTm n) (top : Bool) : Fm PTm n :=
  le (num 16*binCount mask R (entry (computedBinTable J R top) t)) (num 45*chargeNumerator q t)
ipra_subst countCap [subst_computedBinTable,subst_binCount,subst_entry,subst_chargeNumerator,PTm.subst_num]

def signedCountCaps (q J R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift J)) ⟶
    (countCap (Syn.shift q) (Syn.shift J) (Syn.shift R) (var 0) false ⋏
      countCap (Syn.shift q) (Syn.shift J) (Syn.shift R) (var 0) true))
ipra_subst signedCountCaps [subst_countCap,Syn.subst_shift,Syn.shift_subst]

/-- The same computed count certificates already used to choose the
passing mark supply the exterior count bounds. -/
theorem signed_count_caps_of_report (q J R : PTm n)
    (lo : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R false))
    (hi : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R true)) :
    Γ ⊢[PRAAx] signedCountCaps q J R := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (succ (sh J)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt j (succ (sh J)) := .hyp0
  have read (top : Bool)
      (h : Γ ⊢[PRAAx] binCaps mask chargeBody J R chargeDenominator q (computedBinTable J R top)) :
      Δ ⊢[PRAAx] countCap (sh q) (sh J) (sh R) j top := by
    have term : Δ ⊢[PRAAx] le (num 16*binCount mask (sh R) (entry (computedBinTable (sh J) (sh R) top) j))
        (num 45*inst2 chargeBody j (sh q)) := by
      simpa only [Δ,sh,j,Syn.shift,chargeDenominator,PTm.subst_num,subst_computedBinTable,binCount] using
        (h.allOpen.wk.impE live).andE₂
    exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (charge_body_at (sh q) j)) term
  exact .andI (read false lo) (read true hi)

private theorem bin_caps_at (q J R t : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] signedBinCaps q J R) (counts : Γ ⊢[PRAAx] signedCountCaps q J R)
    (ht : Γ ⊢[PRAAx] lt t (succ J)) :
    Γ ⊢[PRAAx] binCap q J R t top ⋏ countCap q J R t top := by
  have a : Γ ⊢[PRAAx] lt t (succ J) ⟶ (binCap q J R t false ⋏ binCap q J R t true) := by
    simpa only [signedBinCaps,Fm.subst_imp,Fm.subst_and,subst_lt,PTm.subst_succ,subst_binCap,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE t
  have b : Γ ⊢[PRAAx] lt t (succ J) ⟶ (countCap q J R t false ⋏ countCap q J R t true) := by
    simpa only [signedCountCaps,Fm.subst_imp,Fm.subst_and,subst_lt,PTm.subst_succ,subst_countCap,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using counts.allE t
  cases top
  · exact .andI (a.impE ht).andE₁ (b.impE ht).andE₁
  · exact .andI (a.impE ht).andE₂ (b.impE ht).andE₂

private theorem bin_data_read (J R t : PTm n) (top : Bool) (ht : Γ ⊢[PRAAx] lt t (succ J)) :
    let c := binCenter J t top
    Γ ⊢[PRAAx] entry (computedBinTable J R top) t ≐ data R c (radiusMarkAt c R) := by
  intro c
  refine (data_at J R (radiusTable J R top) t top ht).eqTrans ?_
  ipra_congr (data (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl R,.eqRefl c,radius_at J R t top ht] using [subst_data]

private theorem exterior_side_row_850 (p y h q J H R N a b A j C E : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (select : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] ltBit j U ≐ if top then zero else one)
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (caps : Γ ⊢[PRAAx] signedBinCaps q J R) (counts : Γ ⊢[PRAAx] signedCountCaps q J R)
    (hw : let Q := reportHeightDivisions R
      let F := A*(num 8*N)
      let S := A*meshDenominator N Q
      let L := A*leftNumerator N Q a
      let U := A*heightNumerator J N Q b
      Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*assignedBinWeight J H R F U j) E) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let lo := computedBinTable J R false
    let hi := computedBinTable J R true
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T j (assignedBinData R F U lo hi j))
      ((num 850*C)*assignedCharge chargeBody J H R F U q j) (num 16*E) := by
  intro Q F S L U lo hi V T
  let t := quo (reportIndex F j U top) Q
  let c := binCenter J t top
  let m := data R c (radiusMarkAt c R)
  let d := assignedBinData R F U lo hi j
  let W := assignedBinWeight J H R F U j
  have live : Γ ⊢[PRAAx] lt t (succ J) := (actual_left_report_cell J R N a b A j top hA hN hb hj side).andE₁
  have pos : Γ ⊢[PRAAx] bounded (qsub (entry V j) c) (num 233) (num 128) :=
    actual_left_query_in_bin_chart J R N a b A j top hA hN ha hj side
  have cb := bin_caps_at q J R t top caps counts live
  have dataRead := bin_data_read J R t top live
  have fit : Γ ⊢[PRAAx] le (num 16*binCount mask R m) (num 45*chargeNumerator q t) :=
    le_congr (congrMul (.eqRefl _) (congrAp2 (sumF mask) (.eqRefl _) dataRead)) (.eqRefl _) cb.andE₂
  have pay := exterior_row_bound_850 q t c R V T j (C*W) E hq hE pos hw cb.andE₁ fit
  have k : Γ ⊢[PRAAx] assignedBinIndex R F U j ≐ t := by
    cases top
    · exact sel_one select
    · exact sel_zero select
  have assigned : Γ ⊢[PRAAx] d ≐ m := by
    cases top
    · exact (sel_one select : Γ ⊢[PRAAx] d ≐ entry lo t).eqTrans dataRead
    · exact (sel_zero select : Γ ⊢[PRAAx] d ≐ entry hi t).eqTrans dataRead
  have charge : Γ ⊢[PRAAx] inst2 chargeBody (assignedBinIndex R F U j) q ≐ chargeNumerator q t :=
    (congrInst2 chargeBody k (.eqRefl _)).eqTrans (charge_body_at q t)
  have cross : Γ ⊢[PRAAx] (C*W)*(num 850*chargeNumerator q t) ≐ (num 850*C)*(W*chargeNumerator q t) := by
    ipra_ring
  have radius : Γ ⊢[PRAAx] (C*W)*(num 850*chargeNumerator q t) ≐ (num 850*C)*assignedCharge chargeBody J H R F U q j :=
    cross.eqTrans (congrMul (.eqRefl _) (congrMul (.eqRefl _) charge.eqSymm))
  have row : Γ ⊢[PRAAx] maskedWeightedRow (complement mask) R V T j m ≐ maskedWeightedRow (complement mask) R V T j d :=
    GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _) (congrPairT assigned.eqSymm (.eqRefl _))
  exact bound_congr row radius (.eqRefl _) pay

/-- Match the literal signed assignment in the original contour fold,
including the zero-ordinate row at the positive bin center. -/
private theorem assigned_exterior_row_850 (p y h q J H R N a b A j C E : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (caps : Γ ⊢[PRAAx] signedBinCaps q J R) (counts : Γ ⊢[PRAAx] signedCountCaps q J R)
    (hw : let Q := reportHeightDivisions R
      let F := A*(num 8*N)
      let S := A*meshDenominator N Q
      let L := A*leftNumerator N Q a
      let U := A*heightNumerator J N Q b
      Γ ⊢[PRAAx] bounded (entry (weightRows p y h S L U) j) (C*assignedBinWeight J H R F U j) E) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let lo := dataTable J R (radiusTable J R false) false
    let hi := dataTable J R (radiusTable J R true) true
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] bounded (maskedWeightedRow (complement mask) R V T j (assignedBinData R F U lo hi j))
      ((num 850*C)*assignedCharge chargeBody J H R F U q j) (num 16*E) := by
  intro Q F S L U lo hi V T
  refine .orE (lt_or_le j U) ?_ ?_
  · let Δ := lt j U :: Γ
    have ltj : Δ ⊢[PRAAx] lt j U := .hyp0
    exact exterior_side_row_850 p y h q J H R N a b A j C E false hA.wk hN.wk ha.wk hb.wk hj.wk
      (le_of_lt ltj) ((lt_bit_one_iff _ _).iffMpr ltj) hq.wk hE.wk caps.wk counts.wk hw.wk
  · let Δ := le U j :: Γ
    have above : Δ ⊢[PRAAx] le U j := .hyp0
    have bit : Δ ⊢[PRAAx] ltBit j U ≐ zero := by
      refine .orE (lt_bit_cases j U) .hyp0 ?_
      exact .botE _ (le_lt_absurd _ above.wk ((lt_bit_one_iff _ _).wk.iffMp .hyp0))
    exact exterior_side_row_850 p y h q J H R N a b A j C E true hA.wk hN.wk ha.wk hb.wk hj.wk
      above bit hq.wk hE.wk caps.wk counts.wk hw.wk


/-- Sum exactly the original sampled exterior fold against the computed
natural cost for each literal signed row, using the common kernel units. -/
theorem actual_exterior_fold_850 (p y h q J H R N a b A C E : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hq : Γ ⊢[PRAAx] le one q) (hE : Γ ⊢[PRAAx] le one E)
    (caps : Γ ⊢[PRAAx] signedBinCaps q J R) (counts : Γ ⊢[PRAAx] signedCountCaps q J R)
    (weights : let Q := reportHeightDivisions R
      let U := A*heightNumerator J N Q b
      let T := weightRows p y h (A*meshDenominator N Q) (A*leftNumerator N Q a) U
      Γ ⊢[PRAAx] signedWeightBounds J H R (A*(num 8*N)) U T C E) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let S := A*meshDenominator N Q
    let L := A*leftNumerator N Q a
    let U := A*heightNumerator J N Q b
    let lo := dataTable J R (radiusTable J R false) false
    let hi := dataTable J R (radiusTable J R true) true
    let V := queryRows J S L U
    let T := weightRows p y h S L U
    Γ ⊢[PRAAx] bounded (exteriorFold mask R V T F U lo hi)
      ((num 850*C)*ap2 (sumF (chargeRow chargeBody)) (two*U) (chargeData J H R F U q)) (num 16*E) := by
  intro Q F S L U lo hi V T
  refine sum_cost_bound (contourBody (complement mask)) (chargeRow chargeBody) (two*U)
    (contourData R V T F U lo hi) (chargeData J H R F U q) (num 850*C) (num 16*E)
    (positive_product _ _ (Common.one_le_succ (num 15)) hE) (.allI (.impI ?_))
  let sh (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh (two*U)) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (sh R)
  let F' := sh A*(num 8*sh N)
  let S' := sh A*meshDenominator (sh N) Q'
  let L' := sh A*leftNumerator (sh N) Q' (sh a)
  let U' := sh A*heightNumerator (sh J) (sh N) Q' (sh b)
  let lo' := dataTable (sh J) (sh R) (radiusTable (sh J) (sh R) false) false
  let hi' := dataTable (sh J) (sh R) (radiusTable (sh J) (sh R) true) true
  let V' := queryRows (sh J) S' L' U'
  let T' := weightRows (sh p) (sh y) (sh h) S' L' U'
  have live : Δ ⊢[PRAAx] lt j (sh (two*U)) := .hyp0
  have hj : Δ ⊢[PRAAx] lt j (two*U') := by
    simpa only [Δ,sh,Syn.shift,U,U',Q,Q',PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
      subst_heightNumerator,subst_reportHeightDivisions] using live
  have hb' : Δ ⊢[PRAAx] le (sh b) Q' := by
    simpa only [Δ,sh,Syn.shift,Q',subst_reportHeightDivisions] using (Order.shift_le hb).wk
  have hc : Δ ⊢[PRAAx] signedBinCaps (sh q) (sh J) (sh R) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_signedBinCaps] using caps.shift.wk
  have hcount : Δ ⊢[PRAAx] signedCountCaps (sh q) (sh J) (sh R) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_signedCountCaps] using counts.shift.wk
  have weight : Δ ⊢[PRAAx] bounded (entry T' j) (sh C*assignedBinWeight (sh J) (sh H) (sh R) F' U' j) (sh E) := by
    simpa only [Δ,sh,Syn.shift,T',F',S',L',U',Q',PTm.subst_mul,PTm.subst_num,
      subst_weightRows,subst_entry,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
      subst_reportHeightDivisions] using weights.allOpen.wk.impE live
  have row := assigned_exterior_row_850 (sh p) (sh y) (sh h) (sh q) (sh J) (sh H) (sh R) (sh N) (sh a)
    (sh b) (sh A) j (sh C) (sh E) (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk (Order.shift_le ha).wk
    hb' hj (Order.shift_one_le hq).wk (Order.shift_one_le hE).wk hc hcount weight
  have query := contour_row_at (Γ := Δ) (complement mask) (sh R) V' T' F' U' lo' hi' j
  have read := charge_row_at (Γ := Δ) chargeBody (sh J) (sh H) (sh R) F' U' (sh q) j
  simpa only [Δ,sh,j,Syn.shift,F,F',S,S',L,L',U,U',V,V',T,T',Q,Q',lo,lo',hi,hi',subst_contourData,
    subst_chargeData,subst_queryRows,subst_weightRows,subst_reportHeightDivisions,subst_meshDenominator,
    subst_leftNumerator,subst_heightNumerator,subst_dataTable,subst_radiusTable,PTm.subst_mul,PTm.subst_num] using
    bound_congr query.eqSymm (congrMul (.eqRefl _) read.eqSymm) (.eqRefl _) row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorFold850
