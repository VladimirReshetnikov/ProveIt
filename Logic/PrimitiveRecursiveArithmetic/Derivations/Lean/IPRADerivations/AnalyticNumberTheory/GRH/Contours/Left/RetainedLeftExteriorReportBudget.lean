import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExteriorFoldBudget

/-! Collect the original exterior left-row costs at the same signed report bins. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorReportBudget

open_ipra
open LeanProofs.IPRA.BlockRepeat (repeatOffsetBody repeatOffsetData subst_repeatOffsetData repeat_offset_at sum_repeat_offset_le)
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedHorizontalSelectedDiskScorerCap (scorerCap subst_scorerCap)
open RetainedHorizontalSelectedDiskSourceCap (chargeExponent subst_chargeExponent)
open RetainedLeftBinDiskCount (binCount subst_binCount)
open RetainedLeftBinMask (mask)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftExteriorFoldBudget (assignedBinIndex exteriorRowCost exteriorCostBody exteriorCostData
  subst_exteriorCostData exterior_cost_at)
open RetainedLeftReportCellTransport (reportIndex lower_reflected_report_index upper_shifted_report_index
  center_report_index)
open RetainedLeftReportCostAggregation (subst_heightNumerator)
open RetainedLeftReportRowSum (left_row_sum_le_report)
open RetainedLeftWeightedLocalRows (assignedBinData assignedBinWeight)
open RetainedRectangleRootSelection (heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def binCost (q J H R T t : PTm n) : PTm n :=
  weightNumerator J H t*((two+num 800*succ (succ (chargeExponent (scorerCap q t))))+
    num 20*binCount mask R (entry T t))

ipra_subst binCost [subst_weightNumerator,subst_chargeExponent,subst_scorerCap,subst_binCount,subst_entry,
  two,one,PTm.subst_num,PTm.subst_zero,PTm.subst_succ]

def binData (q J H R T : PTm n) : PTm n := pairT (pairT q J) (pairT (pairT H R) T)

ipra_subst binData

def binBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  binCost (fstT x) (sndT x) (fstT (fstT y)) (sndT (fstT y)) (sndT y) (var 0)

theorem bin_at (q J H R T t : PTm n) :
    Γ ⊢[PRAAx] inst2 binBody t (binData q J H R T) ≐ binCost q J H R T t := by
  simp only [binBody,inst2,subst_binCost,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have x := fst_pair (Γ := Γ) (pairT q J) (pairT (pairT H R) T)
  have y := snd_pair (Γ := Γ) (pairT q J) (pairT (pairT H R) T)
  ipra_congr (binCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [x.fstE,x.sndE,y.fstE.fstE,y.fstE.sndE,y.sndE,.eqRefl t] using [subst_binCost,binData]

private theorem node_at (q J H R T x : PTm n) :
    let Q := reportHeightDivisions R
    Γ ⊢[PRAAx] inst2 (repeatOffsetBody binBody) x (repeatOffsetData Q zero (binData q J H R T)) ≐
      binCost q J H R T (quo x Q) := by
  intro Q
  exact (repeat_offset_at binBody Q zero (binData q J H R T) x).eqTrans
    ((congrInst2 binBody (congrAp2 quoF (zero_add x) (.eqRefl Q)) (.eqRefl _)).eqTrans
      (bin_at q J H R T (quo x Q)))

private theorem assigned_node_at (q J H R F U lo hi j x : PTm n) (top : Bool)
    (bit : Γ ⊢[PRAAx] ltBit j U ≐ if top then zero else one)
    (index : Γ ⊢[PRAAx] reportIndex F j U top ≐ x) :
    Γ ⊢[PRAAx] exteriorRowCost q J H R F U lo hi j ≐
      binCost q J H R (if top then hi else lo) (quo x (reportHeightDivisions R)) := by
  let Q := reportHeightDivisions R
  let t := quo (reportIndex F j U top) Q
  let T := if top then hi else lo
  have k : Γ ⊢[PRAAx] assignedBinIndex R F U j ≐ t := by
    cases top
    · exact sel_one bit
    · exact sel_zero bit
  have w : Γ ⊢[PRAAx] assignedBinWeight J H R F U j ≐ weightNumerator J H t := by
    cases top
    · exact sel_one bit
    · exact sel_zero bit
  have d : Γ ⊢[PRAAx] assignedBinData R F U lo hi j ≐ entry T t := by
    cases top
    · exact sel_one bit
    · exact sel_zero bit
  have e : Γ ⊢[PRAAx] chargeExponent (scorerCap q (assignedBinIndex R F U j)) ≐ chargeExponent (scorerCap q t) := by
    ipra_congr (chargeExponent (scorerCap (var 0) (var 1)) : PTm 2)
      with [.eqRefl q,k] using [subst_chargeExponent,subst_scorerCap]
  have row : Γ ⊢[PRAAx] exteriorRowCost q J H R F U lo hi j ≐ binCost q J H R T t :=
    congrMul w (congrAdd (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (congrSucc (congrSucc e))))
      (congrMul (.eqRefl _) (congrAp2 (sumF mask) (.eqRefl _) d)))
  refine row.eqTrans ?_
  ipra_congr (binCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl q,.eqRefl J,.eqRefl H,.eqRefl R,.eqRefl T,congrAp2 quoF index (.eqRefl Q)] using [subst_binCost]

private theorem nonnegative_bit (j U : PTm n) (h : Γ ⊢[PRAAx] le U j) :
    Γ ⊢[PRAAx] ltBit j U ≐ zero := by
  refine .orE (lt_bit_cases j U) .hyp0 ?_
  exact .botE _ (le_lt_absurd _ h.wk ((lt_bit_one_iff _ _).wk.iffMp .hyp0))

private theorem exterior_cost_mass_le_bins (q J H R F U lo hi : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hU : Γ ⊢[PRAAx] le one U)
    (fit : Γ ⊢[PRAAx] le U ((succ J*reportHeightDivisions R)*F)) :
    let Q := reportHeightDivisions R
    let sum (T : PTm n) := ap2 (sumF binBody) (succ J) (binData q J H R T)
    Γ ⊢[PRAAx] le (ap2 (sumF exteriorCostBody) (two*U) (exteriorCostData q J H R F U lo hi))
      ((F*Q)*(sum lo+sum hi)+binCost q J H R hi zero) := by
  intro Q sum
  let B := succ J*Q
  let node := repeatOffsetBody binBody
  let d (T : PTm n) := repeatOffsetData Q zero (binData q J H R T)
  let sh (z : PTm n) := Syn.shift z
  let k : PTm (n+1) := var 0
  have read {m : ℕ} {Δ : List (Fm PTm m)} (q' J' H' R' F' U' lo' hi' j x : PTm m) (top : Bool)
      (bit : Δ ⊢[PRAAx] ltBit j U' ≐ if top then zero else one)
      (index : Δ ⊢[PRAAx] reportIndex F' j U' top ≐ x) :
      Δ ⊢[PRAAx] inst2 exteriorCostBody j (exteriorCostData q' J' H' R' F' U' lo' hi') ≐
        inst2 node x (repeatOffsetData (reportHeightDivisions R') zero (binData q' J' H' R' (if top then hi' else lo'))) :=
    (exterior_cost_at q' J' H' R' F' U' lo' hi' j).eqTrans
      ((assigned_node_at q' J' H' R' F' U' lo' hi' j x top bit index).eqTrans
        (node_at q' J' H' R' (if top then hi' else lo') x).eqSymm)
  have center := read (Δ := Γ) q J H R F U lo hi U zero true (nonnegative_bit U U (le_refl U)) (center_report_index F U true)
  have rows := left_row_sum_le_report exteriorCostBody node node U B F (exteriorCostData q J H R F U lo hi)
    (d lo) (d hi) hU hF fit (.allI (.impI (by
      let Δ := lt k (sh U) :: Γ.map Fm.shift
      let j := monus (sh U) (succ k)
      have parts := lower_reflected_report_index (Γ := Δ) (sh F) (sh U) k .hyp0
      have eq := read (sh q) (sh J) (sh H) (sh R) (sh F) (sh U) (sh lo) (sh hi)
        j (quo k (sh F)) false ((lt_bit_one_iff _ _).iffMpr parts.andE₁) parts.andE₂
      simpa only [Δ,k,j,sh,Syn.shift,d,Q,subst_exteriorCostData,subst_repeatOffsetData,subst_binData,
        subst_reportHeightDivisions,PTm.subst_zero,if_false,Bool.false_eq_true] using le_congr (.eqRefl _) eq (le_refl _))))
    (.allI (.impI (by
      let Δ := lt k (sh (pred U)) :: Γ.map Fm.shift
      let j := sh U+succ k
      have hf : Δ ⊢[PRAAx] le one (sh U) := (Order.shift_one_le hU).wk
      have hk : Δ ⊢[PRAAx] lt k (pred (sh U)) := by
        simpa only [Δ,k,sh,Syn.shift,PTm.subst_pred] using (Prf.hyp0 : Δ ⊢[PRAAx] lt k (sh (pred U)))
      have parts := upper_shifted_report_index (sh F) (sh U) k (lt_of_le_of_lt hk (Common.pred_lt (Common.pos_of_one_le hf)))
      have eq := read (sh q) (sh J) (sh H) (sh R) (sh F) (sh U) (sh lo) (sh hi)
        j (quo k (sh F)) true (nonnegative_bit j (sh U) parts.andE₂.andE₁) parts.andE₂.andE₂
      simpa only [Δ,k,j,sh,Syn.shift,d,Q,subst_exteriorCostData,subst_repeatOffsetData,subst_binData,
        subst_reportHeightDivisions,PTm.subst_zero,if_true] using le_congr (.eqRefl _) eq (le_refl _))))
    (le_congr (.eqRefl _) center (le_refl _))
  have hQ := RetainedHorizontalMarkedResidual.height_mesh_positive (Γ := Γ) R
  have collapse (T : PTm n) : Γ ⊢[PRAAx] le (ap2 (sumF node) B (d T)) (Q*sum T) :=
    sum_repeat_offset_le binBody (succ J) Q zero B (binData q J H R T) hQ
      (le_congr (zero_add B).eqSymm (.eqRefl _) (le_refl B))
  have z : Γ ⊢[PRAAx] inst2 node zero (d hi) ≐ binCost q J H R hi zero := by
    refine (node_at q J H R hi zero).eqTrans ?_
    ipra_congr (binCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl q,.eqRefl J,.eqRefl H,.eqRefl R,.eqRefl hi,quo_zero Q] using [subst_binCost]
  exact le_trans rows (le_congr (.eqRefl _) (by ipra_ring)
    (add_le_add₂ (mul_le_mul_left F (add_le_add₂ (collapse lo) (collapse hi))) (le_congr (.eqRefl _) z (le_refl _))))

/-- The computed exterior cost on the original refined left edge is paid by
one mesh multiple of the two signed report bin sums and the center row. -/
theorem actual_exterior_cost_le_report_bins (q J H R N b A lo hi : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J N (reportHeightDivisions R) b)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let sum (T : PTm n) := ap2 (sumF binBody) (succ J) (binData q J H R T)
    Γ ⊢[PRAAx] le (ap2 (sumF exteriorCostBody) (two*U) (exteriorCostData q J H R F U lo hi))
      ((F*Q)*(sum lo+sum hi)+binCost q J H R hi zero) := by
  intro Q F U sum
  have hF : Γ ⊢[PRAAx] le one F :=
    Common.one_le_mul _ _ hA (Common.one_le_mul _ _ (Common.one_le_succ (num 7)) hN)
  have fit : Γ ⊢[PRAAx] le U ((succ J*Q)*F) :=
    le_congr (by dsimp only [U,F,heightNumerator]; ipra_ring) (by ipra_ring)
      (mul_le_mul_left F (add_le_add_left (J*Q) hb))
  exact exterior_cost_mass_le_bins q J H R F U lo hi hF hU fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExteriorReportBudget
