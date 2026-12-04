import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCrossedRootCount
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftCommonCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightLiteralEulerWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularSubstitution

/-! Sum the selected principal occurrences against the original signed bin weights. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCrossedRootCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open PrincipalRightLiteralEulerWindow (subst_reportSplitStage)
open PrincipalTaylorSplit (subst_roots)
open RetainedCrossedRootBinMask (data mask subst_data)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinDiskCount (binCount subst_binCount)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftCommonCharge (chargeDenominator chargeNumerator chargeBody charge_body_at count_le_common_charge_at)
open RetainedLeftWeightedScore (weightedChargeBody weightedChargeMass weighted_charge_at)
open RetainedPrincipalCrossedRootCount (principal_crossed_root_count)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open RetainedRegularSubstitution (subst_strictInterior)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def countData (J S X U R : PTm n) : PTm n := pairT (pairT J S) (pairT (pairT X U) R)

ipra_subst countData

def countBody (top : Bool) : PTm 2 :=
  let d := var 1
  let a := fstT d
  let b := fstT (sndT d)
  let R := sndT (sndT d)
  binCount (mask top) R (data (fstT a) (sndT a) (fstT b) (sndT b) R (var 0))

theorem count_body_at (J S X U R j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (countBody top) j (countData J S X U R) ≐ binCount (mask top) R (data J S X U R j) := by
  simp only [countBody,inst2,subst_binCount,subst_data,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT J S) (pairT (pairT X U) R)
  have rest := snd_pair (Γ := Γ) (pairT J S) (pairT (pairT X U) R)
  have b := rest.fstE
  ipra_congr (binCount (mask top) (var 4) (data (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) : PTm 6)
    with [a.fstE,a.sndE,b.fstE,b.sndE,rest.sndE,.eqRefl j] using [countData,subst_binCount,subst_data]

/-- The two finite sums use the literal floor assignment and the same weights as the original left score. -/
def weightedCounts (J H S X U R : PTm n) (top : Bool) : PTm n :=
  weightedChargeMass (countBody top) J H (countData J S X U R)

private theorem shift_under {m : ℕ} (σ : Fin n → PTm m) (t : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift t) = Syn.shift (Syn.subst σ t) := by
  rw [Syn.subst_shift,Syn.shift_subst]
  simp

private theorem subst_succ_vars {k : ℕ} (t : PTm k) :
    Syn.subst (fun i => var i.succ) t = Syn.shift t := rfl

/-- Both signed sets of actual crossed principal roots, with each occurrence counted separately,
are paid by twenty-eight times the original weighted upper-charge numerator. -/
theorem principal_weighted_count_paid (q J L H S X U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) :
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶
      (crossingBit (s J) (s S) (s X) (s U) (entry (s R) i) ≐ one ⟶
        strictInterior (s J) (s S) (s X) (s U) (entry (s R) i)))) →
    (Γ ⊢[PRAAx] le (chargeDenominator*(weightedCounts J H S X U R true+weightedCounts J H S X U R false))
      (num 28*weightedChargeMass chargeBody J H q)) := by
  intro R s i strict
  let C : PTm n := chargeDenominator
  let T := weightedChargeBody chargeBody
  let P (top : Bool) := weightedChargeBody (countBody top)
  let x := pairT (pairT J H) (countData J S X U R)
  let z := pairT (pairT J H) q
  have both := sum_weighted_pair_le (Γ := Γ) (P true) (P false) T T C C (num 14) (num 14) x x z z (succ J)
  refine le_congr (by change Γ ⊢[PRAAx] C*weightedCounts J H S X U R true+C*weightedCounts J H S X U R false ≐ C*(weightedCounts J H S X U R true+weightedCounts J H S X U R false); ipra_ring)
    (by change Γ ⊢[PRAAx] num 14*weightedChargeMass chargeBody J H q+num 14*weightedChargeMass chargeBody J H q ≐ _; ipra_ring)
    (both (.allI (.impI ?_)))
  let Δ := lt i (s (succ J)) :: Γ.map Fm.shift
  let R' := PrincipalTaylorSplit.roots (s q) (s J) (reportSplitStage (s q) (s J) (s L))
  have rootShift : s R = R' := by simp only [s,R,R',Syn.shift,subst_roots,subst_reportSplitStage]
  have strict' : Δ ⊢[PRAAx] .all (lt (var 0) (length (Syn.shift R')) ⟶
      (crossingBit (Syn.shift (s J)) (Syn.shift (s S)) (Syn.shift (s X)) (Syn.shift (s U))
        (entry (Syn.shift R') (var 0)) ≐ one ⟶
        strictInterior (Syn.shift (s J)) (Syn.shift (s S)) (Syn.shift (s X)) (Syn.shift (s U))
          (entry (Syn.shift R') (var 0)))) := by
    rw [← rootShift]
    simpa only [Fm.shift, Fm.subst_all,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_length,subst_entry,
      subst_crossingBit,subst_strictInterior,shift_under,Syn.subst_var,Syn.up_zero,one,PTm.subst_succ,
      PTm.subst_zero,subst_succ_vars,s,i] using strict.shift.wk
  have live : Δ ⊢[PRAAx] le i (s J) := Common.le_of_lt_succ (by simpa only [Δ,s,Syn.shift,PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (s (succ J))))
  have oneSide (top : Bool) : Δ ⊢[PRAAx] le
      (num 16*inst2 (P top) i (s x)) (num 14*inst2 T i (s z)) := by
    have nBound := principal_crossed_root_count (Γ := Δ) (s q) (s J) (s L) (s S) (s X) (s U) i top
      (by simpa [Δ,s,Fm.shift,Syn.shift,one] using hq.shift.wk)
      (by simpa [Δ,s,Fm.shift,Syn.shift] using hL.shift.wk)
      (by simpa [Δ,s,Fm.shift,Syn.shift,one] using hS.shift.wk)
      (by simpa [Δ,s,Fm.shift,Syn.shift] using hX.shift.wk)
      (by simpa [Δ,s,Fm.shift,Syn.shift] using hU.shift.wk) live strict'
    have cb := count_le_common_charge_at (s q) i (binCount (mask top) R' (data (s J) (s S) (s X) (s U) R' i)) (num 14) nBound
    have rd := (weighted_charge_at (Γ := Δ) (countBody top) (s J) (s H) (countData (s J) (s S) (s X) (s U) R') i).eqTrans
      (congrMul (.eqRefl _) (count_body_at (s J) (s S) (s X) (s U) R' i top))
    have rz := (weighted_charge_at (Γ := Δ) chargeBody (s J) (s H) (s q) i).eqTrans
      (congrMul (.eqRefl _) (charge_body_at (s q) i))
    have paid := le_congr ((congrMul (.eqRefl (num 16)) rd).eqTrans (show Δ ⊢[PRAAx] _ ≐
      weightNumerator (s J) (s H) i*(chargeDenominator*binCount (mask top) R' (data (s J) (s S) (s X) (s U) R' i)) by
        unfold chargeDenominator; ipra_ring)).eqSymm
      ((congrMul (.eqRefl (num 14)) rz).eqTrans (show Δ ⊢[PRAAx] _ ≐
        weightNumerator (s J) (s H) i*(num 14*chargeNumerator (s q) i) by ipra_ring)).eqSymm
      (mul_le_mul_left (weightNumerator (s J) (s H) i) cb)
    rw [← rootShift] at paid
    simpa only [P,T,x,z,s,Syn.shift,subst_pairT,subst_countData] using paid
  simpa only [C,chargeDenominator,Syn.shift,PTm.subst_num,Δ,s,i] using add_le_add₂ (oneSide true) (oneSide false)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCrossedRootCharge
