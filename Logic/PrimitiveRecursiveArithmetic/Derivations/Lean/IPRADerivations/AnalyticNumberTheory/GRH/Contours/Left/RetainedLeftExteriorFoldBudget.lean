import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftBinExteriorBound
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftAssignedBinChart
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftComputedBinMask

/-! Sum the exterior analytic row bounds on the exact original marked
left grid, retaining its stored weights and computed signed bin masks. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorFoldBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit subst_ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded qsub subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open CountedDiskMercatorDerivativeCap (affineCircleCap subst_affineCircleCap)
open GeneratedExponentTables (count subst_count)
open RetainedCenteredRadiusMark (radiusMarkAt subst_radiusMarkAt)
open RetainedHorizontalWideChart (binCenter subst_binCenter)
open RetainedHorizontalReturnedCost (termBounds sum_cost_bound)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent subst_chargeExponent)
open RetainedHorizontalSelectedDiskScorerCap
  (scorerCap subst_scorerCap principalRoots subst_principalRoots nonprincipalRoots subst_nonprincipalRoots)
open RetainedLeftAssignedBinChart (actual_left_query_in_bin_chart)
open RetainedLeftReportCellTransport (reportIndex subst_reportIndex actual_left_report_cell)
open RetainedLeftBinLogSlopes (slopesAt subst_slopesAt)
open RetainedLeftBinMask (data subst_data mask dataTable subst_dataTable data_at)
open RetainedLeftComputedBinMask (radiusTable subst_radiusTable radius_at)
open RetainedLeftBinDiskCount (binCount subst_binCount)
open RetainedLeftBinExteriorBound (rowCost exterior_log_row_bound)
open RetainedLeftBinAffineCap (principal_affine_circle_cap nonprincipal_affine_circle_cap)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftWeightedLocalRows (assignedBinData subst_assignedBinData assignedBinWeight subst_assignedBinWeight)
open RetainedLeftContourFold (queryRows weightRows subst_queryRows subst_weightRows)
open RetainedLeftMaskedPoleFold (maskedWeightedRow complement contourData subst_contourData contourBody contour_row_at
  exteriorFold signedWeightBounds)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedLeftReportCostAggregation (subst_meshDenominator subst_leftNumerator subst_heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def binCap (q J R t : PTm n) (top : Bool) : Fm PTm n :=
  affineCircleCap (slopesAt (binCenter J t top) R) (length R) (chargeExponent (scorerCap q t))
ipra_subst binCap [subst_affineCircleCap, subst_slopesAt, subst_binCenter, subst_length, subst_chargeExponent, subst_scorerCap]

/-- Both original charts are paid at every live bin of the same split. -/
def signedBinCaps (q J R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift J)) ⟶
    (binCap (Syn.shift q) (Syn.shift J) (Syn.shift R) (var 0) false ⋏
      binCap (Syn.shift q) (Syn.shift J) (Syn.shift R) (var 0) true))

ipra_subst signedBinCaps [subst_binCap,Syn.subst_shift,Syn.shift_subst]

theorem principal_signed_bin_caps (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) : Γ ⊢[PRAAx] signedBinCaps q J (principalRoots q J L) := by
  refine .allI (.impI ?_)
  let sh (a : PTm n) := Syn.shift a
  let t : PTm (n+1) := var 0
  let Δ := lt t (succ (sh J)) :: Γ.map Fm.shift
  have fit : Δ ⊢[PRAAx] le t (sh J) := Common.le_of_lt_succ (Prf.hyp0 : Δ ⊢[PRAAx] lt t (succ (sh J)))
  have q' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have L' : Δ ⊢[PRAAx] le (num 8) (sh L) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_zero,PTm.subst_succ] using hL.shift.wk
  exact .andI
    (by simpa only [Δ,sh,t,Syn.shift,subst_principalRoots,binCap] using principal_affine_circle_cap (sh q) (sh J) t (sh L) false fit q' L')
    (by simpa only [Δ,sh,t,Syn.shift,subst_principalRoots,binCap] using principal_affine_circle_cap (sh q) (sh J) t (sh L) true fit q' L')

theorem nonprincipal_signed_bin_caps (q ordinal J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] signedBinCaps q J (nonprincipalRoots q ordinal J k) := by
  refine .allI (.impI ?_)
  let sh (a : PTm n) := Syn.shift a
  let t : PTm (n+1) := var 0
  let Δ := lt t (succ (sh J)) :: Γ.map Fm.shift
  have fit : Δ ⊢[PRAAx] le t (sh J) := Common.le_of_lt_succ (Prf.hyp0 : Δ ⊢[PRAAx] lt t (succ (sh J)))
  have q' : Δ ⊢[PRAAx] le one (sh q) := (Order.shift_one_le hq).wk
  have o' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have k' : Δ ⊢[PRAAx] le (num 550) (sh k) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num,PTm.subst_zero,PTm.subst_succ] using hk.shift.wk
  exact .andI
    (by simpa only [Δ,sh,t,Syn.shift,subst_nonprincipalRoots,binCap] using
      nonprincipal_affine_circle_cap (sh q) (sh ordinal) (sh J) t (sh k) false fit q' o' k')
    (by simpa only [Δ,sh,t,Syn.shift,subst_nonprincipalRoots,binCap] using
      nonprincipal_affine_circle_cap (sh q) (sh ordinal) (sh J) t (sh k) true fit q' o' k')

private theorem bin_cap_at (q J R t : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] signedBinCaps q J R) (ht : Γ ⊢[PRAAx] lt t (succ J)) :
    Γ ⊢[PRAAx] binCap q J R t top := by
  have e : Γ ⊢[PRAAx] lt t (succ J) ⟶ (binCap q J R t false ⋏ binCap q J R t true) := by
    simpa only [signedBinCaps,Fm.subst_imp,Fm.subst_and,subst_lt,PTm.subst_succ,subst_binCap,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE t
  cases top
  · exact (e.impE ht).andE₁
  · exact (e.impE ht).andE₂

def assignedBinIndex (R F U j : PTm n) : PTm n :=
  let Q := reportHeightDivisions R
  sel (ltBit j U) (quo (reportIndex F j U false) Q) (quo (reportIndex F j U true) Q)

ipra_subst assignedBinIndex [sel,subst_ltBit,subst_reportIndex,subst_reportHeightDivisions]

def exteriorRowCost (q J H R F U lowerBins upperBins j : PTm n) : PTm n :=
  let t := assignedBinIndex R F U j
  let B := chargeExponent (scorerCap q t)
  let p := assignedBinData R F U lowerBins upperBins j
  assignedBinWeight J H R F U j*((two+num 800*succ (succ B))+num 20*binCount mask R p)

ipra_subst exteriorRowCost [subst_assignedBinIndex,subst_chargeExponent,subst_scorerCap,subst_assignedBinData,
  subst_assignedBinWeight,subst_binCount,two,one,PTm.subst_num,PTm.subst_zero,PTm.subst_succ]

private theorem bin_data_read (J R t : PTm n) (top : Bool) (ht : Γ ⊢[PRAAx] lt t (succ J)) :
    let c := binCenter J t top
    Γ ⊢[PRAAx] entry (dataTable J R (radiusTable J R top) top) t ≐ data R c (radiusMarkAt c R) := by
  let c := binCenter J t top
  let r := radiusTable J R top
  refine (data_at J R r t top ht).eqTrans ?_
  ipra_congr (data (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl R, .eqRefl c, radius_at J R t top ht] using [subst_data]

private theorem exterior_side_row_bound (p y h q J H R N a b A j C E : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (side : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] if top then le U j else le j U)
    (select : let U := A*heightNumerator J N (reportHeightDivisions R) b
      Γ ⊢[PRAAx] ltBit j U ≐ if top then zero else one)
    (hE : Γ ⊢[PRAAx] le one E) (caps : Γ ⊢[PRAAx] signedBinCaps q J R)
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
      (C*exteriorRowCost q J H R F U lo hi j) E := by
  intro Q F S L U lo hi V T
  let t := quo (reportIndex F j U top) Q
  let c := binCenter J t top
  let m := data R c (radiusMarkAt c R)
  let d := assignedBinData R F U lo hi j
  let W := assignedBinWeight J H R F U j
  let B := chargeExponent (scorerCap q t)
  have live : Γ ⊢[PRAAx] lt t (succ J) := (actual_left_report_cell J R N a b A j top hA hN hb hj side).andE₁
  have pos : Γ ⊢[PRAAx] bounded (qsub (entry V j) c)
      (num 233) (num 128) := actual_left_query_in_bin_chart J R N a b A j top hA hN ha hj side
  have k : Γ ⊢[PRAAx] assignedBinIndex R F U j ≐ t := by
    cases top
    · exact sel_one select
    · exact sel_zero select
  have assigned : Γ ⊢[PRAAx] d ≐ m := by
    cases top
    · exact (sel_one select : Γ ⊢[PRAAx] d ≐ entry lo t).eqTrans (bin_data_read J R t false live)
    · exact (sel_zero select : Γ ⊢[PRAAx] d ≐ entry hi t).eqTrans (bin_data_read J R t true live)
  have pay := exterior_log_row_bound c R V T j B (C*W) E hE pos hw (bin_cap_at q J R t top caps live)
  have e : Γ ⊢[PRAAx] B ≐ chargeExponent (scorerCap q (assignedBinIndex R F U j)) := by
    ipra_congr (chargeExponent (scorerCap (var 0) (var 1)) : PTm 2)
      with [.eqRefl q,k.eqSymm] using [subst_chargeExponent,subst_scorerCap]
  have cnt : Γ ⊢[PRAAx] binCount mask R m ≐ binCount mask R d :=
    congrAp2 (sumF mask) (.eqRefl _) assigned.eqSymm
  have charge : Γ ⊢[PRAAx] rowCost c R B ≐
      (two+num 800*succ (succ (chargeExponent (scorerCap q (assignedBinIndex R F U j)))))+num 20*binCount mask R d :=
    congrAdd (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrSucc (congrSucc e)))) (congrMul (.eqRefl _) cnt)
  have budget := (congrMul (.eqRefl (C*W)) charge).eqTrans (mul_assoc _ _ _)
  have row : Γ ⊢[PRAAx] maskedWeightedRow (complement mask) R V T j m ≐ maskedWeightedRow (complement mask) R V T j d :=
    GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _) (congrPairT assigned.eqSymm (.eqRefl _))
  exact bound_congr row budget (.eqRefl _) pay

/-- Match the literal signed assignment in the original contour fold,
including the zero-ordinate row at the positive bin center. -/
theorem assigned_exterior_row_bound (p y h q J H R N a b A j C E : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hj : Γ ⊢[PRAAx] lt j (two*(A*heightNumerator J N (reportHeightDivisions R) b)))
    (hE : Γ ⊢[PRAAx] le one E) (caps : Γ ⊢[PRAAx] signedBinCaps q J R)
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
      (C*exteriorRowCost q J H R F U lo hi j) E := by
  intro Q F S L U lo hi V T
  refine .orE (lt_or_le j U) ?_ ?_
  · let Δ := lt j U :: Γ
    have ltj : Δ ⊢[PRAAx] lt j U := .hyp0
    exact exterior_side_row_bound p y h q J H R N a b A j C E false hA.wk hN.wk ha.wk hb.wk hj.wk
      (le_of_lt ltj) ((lt_bit_one_iff _ _).iffMpr ltj) hE.wk caps.wk hw.wk
  · let Δ := le U j :: Γ
    have above : Δ ⊢[PRAAx] le U j := .hyp0
    have bit : Δ ⊢[PRAAx] ltBit j U ≐ zero := by
      refine .orE (lt_bit_cases j U) .hyp0 ?_
      exact .botE _ (le_lt_absurd _ above.wk ((lt_bit_one_iff _ _).wk.iffMp .hyp0))
    exact exterior_side_row_bound p y h q J H R N a b A j C E true hA.wk hN.wk ha.wk hb.wk hj.wk
      above bit hE.wk caps.wk hw.wk


def exteriorCostData (q J H R F U lo hi : PTm n) : PTm n :=
  pairT (pairT q (pairT J H)) (pairT R (pairT (pairT F U) (pairT lo hi)))

ipra_subst exteriorCostData

def exteriorCostBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let mesh := fstT (sndT y)
  let bins := sndT (sndT y)
  exteriorRowCost (fstT x) (fstT (sndT x)) (sndT (sndT x)) (fstT y)
    (fstT mesh) (sndT mesh) (fstT bins) (sndT bins) (var 0)

theorem exterior_cost_at (q J H R F U lo hi j : PTm n) :
    Γ ⊢[PRAAx] inst2 exteriorCostBody j (exteriorCostData q J H R F U lo hi) ≐ exteriorRowCost q J H R F U lo hi j := by
  let x := pairT q (pairT J H)
  let y := pairT R (pairT (pairT F U) (pairT lo hi))
  have hx := fst_pair (Γ := Γ) x y
  have hy := snd_pair (Γ := Γ) x y
  simp only [exteriorCostBody,inst2,subst_exteriorRowCost,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (exteriorRowCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [hx.fstE,hx.sndE.fstE,hx.sndE.sndE,hy.fstE,hy.sndE.fstE.fstE,hy.sndE.fstE.sndE,
      hy.sndE.sndE.fstE,hy.sndE.sndE.sndE,.eqRefl j] using [subst_exteriorRowCost,exteriorCostData,x,y]

/-- Sum exactly the original sampled exterior fold against the computed
natural cost for each literal signed row, using the common kernel units. -/
theorem actual_exterior_fold_bound (p y h q J H R N a b A C E : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N) (ha : Γ ⊢[PRAAx] le a N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hE : Γ ⊢[PRAAx] le one E) (caps : Γ ⊢[PRAAx] signedBinCaps q J R)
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
      (C*ap2 (sumF exteriorCostBody) (two*U) (exteriorCostData q J H R F U lo hi)) E := by
  intro Q F S L U lo hi V T
  refine sum_cost_bound (contourBody (complement mask)) exteriorCostBody (two*U)
    (contourData R V T F U lo hi) (exteriorCostData q J H R F U lo hi) C E hE (.allI (.impI ?_))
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
  have weight : Δ ⊢[PRAAx] bounded (entry T' j) (sh C*assignedBinWeight (sh J) (sh H) (sh R) F' U' j) (sh E) := by
    simpa only [Δ,sh,Syn.shift,T',F',S',L',U',Q',PTm.subst_mul,PTm.subst_num,
      subst_weightRows,subst_entry,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
      subst_reportHeightDivisions] using weights.allOpen.wk.impE live
  have row := assigned_exterior_row_bound (sh p) (sh y) (sh h) (sh q) (sh J) (sh H) (sh R) (sh N) (sh a)
    (sh b) (sh A) j (sh C) (sh E) (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk (Order.shift_le ha).wk
    hb' hj (Order.shift_one_le hE).wk hc weight
  have query := contour_row_at (Γ := Δ) (complement mask) (sh R) V' T' F' U' lo' hi' j
  have read := exterior_cost_at (Γ := Δ) (sh q) (sh J) (sh H) (sh R) F' U' lo' hi' j
  simpa only [Δ,sh,j,Syn.shift,F,F',S,S',L,L',U,U',V,V',T,T',Q,Q',lo,lo',hi,hi',subst_contourData,
    subst_exteriorCostData,subst_queryRows,subst_weightRows,subst_reportHeightDivisions,subst_meshDenominator,
    subst_leftNumerator,subst_heightNumerator,subst_dataTable,subst_radiusTable,PTm.subst_mul,PTm.subst_num] using
    bound_congr query.eqSymm (congrMul (.eqRefl _) read.eqSymm) (.eqRefl _) row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorFoldBudget
