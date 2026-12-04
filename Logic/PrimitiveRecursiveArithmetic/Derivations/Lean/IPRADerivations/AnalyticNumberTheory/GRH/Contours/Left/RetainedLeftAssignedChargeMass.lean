import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExteriorFoldBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftWeightedScore

/-! Compare the exact charge of the original signed refined rows with
the original weighted report charge on both signs and the center. -/

set_option autoImplicit false
set_option maxHeartbeats 625000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftAssignedChargeMass

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_zero sel_one)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedLeftBinWeights (weightNumerator)
open RetainedLeftExteriorFoldBudget (assignedBinIndex subst_assignedBinIndex)
open RetainedLeftReportCellTransport (reportIndex lower_reflected_report_index upper_shifted_report_index
  center_report_index)
open RetainedLeftReportRowSum (left_row_sum_le_report)
open RetainedLeftWeightedLocalRows (assignedBinWeight subst_assignedBinWeight)
open RetainedLeftWeightedScore (weightedChargeBody weightedChargeMass weighted_charge_at)
open RetainedRectangleRootSelection (heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def assignedCharge (charge : PTm 2) (J H R F U u j : PTm n) : PTm n :=
  assignedBinWeight J H R F U j*inst2 charge (assignedBinIndex R F U j) u

ipra_subst assignedCharge [subst_assignedBinWeight,subst_assignedBinIndex,subst_inst2]

def chargeData (J H R F U u : PTm n) : PTm n :=
  pairT (pairT J H) (pairT (pairT R u) (pairT F U))

ipra_subst chargeData

def chargeRow (charge : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let ru := fstT y
  let fu := sndT y
  assignedCharge charge (fstT x) (sndT x) (fstT ru) (fstT fu) (sndT fu) (sndT ru) (var 0)

theorem charge_row_at (charge : PTm 2) (J H R F U u j : PTm n) :
    Γ ⊢[PRAAx] inst2 (chargeRow charge) j (chargeData J H R F U u) ≐ assignedCharge charge J H R F U u j := by
  simp only [chargeRow,inst2,subst_assignedCharge,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := fst_pair (Γ := Γ) (pairT J H) (pairT (pairT R u) (pairT F U))
  have t := snd_pair (Γ := Γ) (pairT J H) (pairT (pairT R u) (pairT F U))
  ipra_congr (assignedCharge charge (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [h.fstE,h.sndE,t.fstE.fstE,t.sndE.fstE,t.sndE.sndE,t.fstE.sndE,.eqRefl j]
    using [subst_assignedCharge,chargeData]

private theorem read_report_charge (charge : PTm 2) (J H R F U u j t : PTm n) (top : Bool)
    (bit : Γ ⊢[PRAAx] ltBit j U ≐ if top then zero else one)
    (index : Γ ⊢[PRAAx] quo (reportIndex F j U top) (reportHeightDivisions R) ≐ t) :
    Γ ⊢[PRAAx] inst2 (chargeRow charge) j (chargeData J H R F U u) ≐
      inst2 (weightedChargeBody charge) t (pairT (pairT J H) u) := by
  let k := quo (reportIndex F j U top) (reportHeightDivisions R)
  have b : Γ ⊢[PRAAx] assignedBinIndex R F U j ≐ k := by
    cases top
    · exact sel_one bit
    · exact sel_zero bit
  have w : Γ ⊢[PRAAx] assignedBinWeight J H R F U j ≐ weightNumerator J H k := by
    cases top
    · exact sel_one bit
    · exact sel_zero bit
  have weight : Γ ⊢[PRAAx] weightNumerator J H k ≐ weightNumerator J H t := by
    ipra_congr (weightNumerator (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl J,.eqRefl H,index] using [RetainedLeftBinWeights.subst_weightNumerator]
  exact (charge_row_at charge J H R F U u j).eqTrans
    ((congrMul (w.eqTrans weight) (congrInst2 charge (b.eqTrans index) (.eqRefl u))).eqTrans
      (weighted_charge_at charge J H u t).eqSymm)

private theorem nonnegative_bit (j U : PTm n) (h : Γ ⊢[PRAAx] le U j) : Γ ⊢[PRAAx] ltBit j U ≐ zero := by
  refine .orE (lt_bit_cases j U) .hyp0 ?_
  exact .botE _ (le_lt_absurd _ h.wk ((lt_bit_one_iff _ _).wk.iffMp .hyp0))

/-- The original refined left rows spend one mesh multiple of the signed
charge and the charge of the original center row. -/
theorem actual_charge_mass_le_report (charge : PTm 2) (J H R N b A u : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le b (reportHeightDivisions R))
    (hU : Γ ⊢[PRAAx] le one (A*heightNumerator J N (reportHeightDivisions R) b)) :
    let Q := reportHeightDivisions R
    let F := A*(num 8*N)
    let U := A*heightNumerator J N Q b
    let M := weightedChargeMass charge J H u
    Γ ⊢[PRAAx] le (ap2 (sumF (chargeRow charge)) (two*U) (chargeData J H R F U u))
      ((F*Q)*(M+M)+inst2 (weightedChargeBody charge) zero (pairT (pairT J H) u)) := by
  intro Q F U M
  let sh (x : PTm n) := Syn.shift x
  let k : PTm (n+1) := var 0
  let z := pairT (pairT J H) u
  have hF : Γ ⊢[PRAAx] le one F :=
    Common.one_le_mul _ _ hA (Common.one_le_mul _ _ (Common.one_le_succ (num 7)) hN)
  have hQ := RetainedHorizontalMarkedResidual.height_mesh_positive (Γ := Γ) R
  have hMesh := Common.one_le_mul _ _ hF hQ
  have fit : Γ ⊢[PRAAx] le U (succ J*(F*Q)) :=
    le_congr (by dsimp only [U,F,heightNumerator]; ipra_ring) (by ipra_ring)
      (mul_le_mul_left F (add_le_add_left (J*Q) hb))
  have center := read_report_charge (Γ := Γ) charge J H R F U u U zero true
    (nonnegative_bit U U (le_refl U))
    ((congrAp2 quoF (center_report_index F U true) (.eqRefl Q)).eqTrans (quo_zero Q))
  have read {ψ : Fm PTm (n+1)} (j : PTm (n+1)) (top : Bool)
      (bit : ψ :: Γ.map Fm.shift ⊢[PRAAx] ltBit j (sh U) ≐ if top then zero else one)
      (index : ψ :: Γ.map Fm.shift ⊢[PRAAx] reportIndex (sh F) j (sh U) top ≐ quo k (sh F)) :
      ψ :: Γ.map Fm.shift ⊢[PRAAx] inst2 (chargeRow charge) j (chargeData (sh J) (sh H) (sh R) (sh F) (sh U) (sh u)) ≐
        inst2 (weightedChargeBody charge) (quo k (sh F*sh Q)) (pairT (pairT (sh J) (sh H)) (sh u)) := by
    let Δ := ψ :: Γ.map Fm.shift
    have hFs : Δ ⊢[PRAAx] le one (sh F) := (Order.shift_one_le hF).wk
    have hQs : Δ ⊢[PRAAx] le one (sh Q) := (Order.shift_one_le hQ).wk
    have mesh : sh Q = reportHeightDivisions (sh R) := by
      simp only [Q,sh,Syn.shift,subst_reportHeightDivisions]
    have facts : Δ ⊢[PRAAx] quo (quo k (sh F)) (sh Q) ≐ quo k (sh F*sh Q) :=
      (Prf.andE₁ (Division.div_mod_mul (Common.pos_of_one_le hFs) (Common.pos_of_one_le hQs) (x := k))).eqSymm
    exact read_report_charge charge (sh J) (sh H) (sh R) (sh F) (sh U) (sh u) j (quo k (sh F*sh Q))
      top bit (by rw [← mesh]; exact (congrAp2 quoF index (.eqRefl _)).eqTrans facts)
  refine left_row_sum_le_report (chargeRow charge) (weightedChargeBody charge) (weightedChargeBody charge)
    U (succ J) (F*Q) (chargeData J H R F U u) z z hU hMesh fit (.allI (.impI ?_)) (.allI (.impI ?_))
    (le_congr (.eqRefl _) center (le_refl _))
  · let Δ := lt k (sh U) :: Γ.map Fm.shift
    let j := monus (sh U) (succ k)
    have ord := lower_reflected_report_index (Γ := Δ) (sh F) (sh U) k .hyp0
    have eq := read (ψ := lt k (sh U)) j false ((lt_bit_one_iff _ _).iffMpr ord.andE₁) ord.andE₂
    simpa only [Δ,sh,k,j,z,Syn.shift,PTm.subst_mul,subst_pairT,subst_chargeData] using
      le_congr (.eqRefl _) eq (le_refl _)
  · let Δ := lt k (sh (pred U)) :: Γ.map Fm.shift
    let j := sh U+succ k
    have pos : Δ ⊢[PRAAx] le one (sh U) := (Order.shift_one_le hU).wk
    have live : Δ ⊢[PRAAx] lt k (pred (sh U)) := by
      simpa only [Δ,sh,Syn.shift,PTm.subst_pred] using (Prf.hyp0 : Δ ⊢[PRAAx] lt k (sh (pred U)))
    have ord := upper_shifted_report_index (sh F) (sh U) k (lt_of_le_of_lt live (Common.pred_lt (Common.pos_of_one_le pos)))
    have eq := read (ψ := lt k (sh (pred U))) j true (nonnegative_bit j (sh U) ord.andE₂.andE₁) ord.andE₂.andE₂
    simpa only [Δ,sh,k,j,z,Syn.shift,PTm.subst_mul,subst_pairT,subst_chargeData] using
      le_congr (.eqRefl _) eq (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftAssignedChargeMass
