import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootFoldBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootWeightCap

/-! The full crossed-root term on the original principal split, conditional on the source abscissa guard. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCrossedRootPayoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalMetric (bounded)
open RetainedCrossedRootBin (binIndex realCut)
open RetainedCrossedRootFoldBudget (principal_residue_fold_paid)
open RetainedCrossedRootWeightCap
  (weightedScale weightedScaleAt commonRounding commonDenominator subst_weightedScaleAt subst_commonRounding subst_commonDenominator
    common_denominator_positive crossed_root_weight_cap_at_amplitude)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinWeights (weightNumerator)
open RetainedLeftCommonCharge (chargeDenominator chargeBody)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (rootKernel residueFold)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual principal crossed-root term is paid by the original signed harmonic charge at all three bin branches. -/
theorem principal_crossed_root_payoff_at_amplitude (K p y h q J L H S X U T B Bhi : PTm n)
    (hK : Γ ⊢[PRAAx] le (num 8) K) (hPeak : Γ ⊢[PRAAx] le (num 27*Bhi) (num 4*K*B))
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le one H) (Hbound : Γ ⊢[PRAAx] le H h) (scale : Γ ⊢[PRAAx] le y (h*H))
    (short : Γ ⊢[PRAAx] le (num 8*h) y)
    (hdy : Γ ⊢[PRAAx] le y (unit T)) (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*T)))
    (hsquare : Γ ⊢[PRAAx] le y (B*B)) (hHiSquare : Γ ⊢[PRAAx] le (y+h) (Bhi*Bhi)) :
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScaleAt K p h B)*weightedChargeMass chargeBody J H q+chargeDenominator*(length R*commonRounding p y h J B))
      (chargeDenominator*commonDenominator p h J)) := by
  intro R s i r hit strict cutoff
  refine principal_residue_fold_paid p y h q J L H S X U (weightedScaleAt K p h B) (commonRounding p y h J B)
    (commonDenominator p h J) hq hL hS hX hU (common_denominator_positive p h J hh) strict (.allI (.impI (.impI ?_)))
  let Δ := hit :: lt i (length (s R)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := Prf.hyp1
  have cross : Δ ⊢[PRAAx] hit := Prf.hyp0
  have stable (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) : Δ ⊢[PRAAx] le (s a) (s b) := by
    simpa only [s,Δ,Fm.shift,Syn.shift,subst_le] using h.shift.wk.wk
  have row := crossed_root_weight_cap_at_amplitude (Γ := Δ) (s K) (s p) (s y) (s h) (s J) (s S) (s X) (s U)
    (s T) (s H) (s B) (s Bhi) r
    (by simpa only [s,Syn.shift,PTm.subst_num] using stable _ _ hK)
    (by simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_num] using stable _ _ hPeak)
    (Order.shift_one_le hy).wk.wk (Order.shift_one_le hh).wk.wk (Order.shift_one_le hT).wk.wk
    (Order.shift_one_le hS).wk.wk
    (by simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_num] using stable _ _ hX)
    (by simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_succ] using stable _ _ hU)
    ((strict.allOpen.wk.wk.impE live).impE cross) ((cutoff.allOpen.wk.wk.impE live).impE cross)
    (Order.shift_one_le hH).wk.wk (stable _ _ Hbound)
    (by simpa only [s,Syn.shift,PTm.subst_mul] using stable _ _ scale)
    (by simpa only [s,Syn.shift,PTm.subst_mul,PTm.subst_num] using stable _ _ short)
    (by simpa only [s,Syn.shift,subst_unit] using stable _ _ hdy)
    (by simpa only [s,Syn.shift,PTm.subst_add,PTm.subst_mul,subst_unit,two,one,PTm.subst_succ,PTm.subst_zero]
      using stable _ _ hdyadic)
    (by simpa only [s,Syn.shift,PTm.subst_mul] using stable _ _ hsquare)
    (by simpa only [s,Syn.shift,PTm.subst_add,PTm.subst_mul] using stable _ _ hHiSquare)
  simpa only [s,Δ,hit,r,i,R,Syn.shift,subst_weightedScaleAt,subst_commonRounding,subst_commonDenominator] using row

theorem principal_crossed_root_payoff_at_original_clock (p y h q J L H S X U T B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le one H) (Hbound : Γ ⊢[PRAAx] le H h) (scale : Γ ⊢[PRAAx] le y (h*H))
    (short : Γ ⊢[PRAAx] le (num 8*h) y)
    (hdy : Γ ⊢[PRAAx] le y (unit T)) (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit (two*T)))
    (hsquare : Γ ⊢[PRAAx] le (y+h) (B*B)) :
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScale p h B)*weightedChargeMass chargeBody J H q+chargeDenominator*(length R*commonRounding p y h J B))
      (chargeDenominator*commonDenominator p h J)) :=
  principal_crossed_root_payoff_at_amplitude (num 9) p y h q J L H S X U T B B (le_succ_self (num 8))
    (le_of_eq_add (d := num 9*B) (by ipra_ring)) hq hL hS hX hU hy hh hT hH Hbound scale short hdy hdyadic
    (le_trans (le_add_right y h) hsquare) hsquare

theorem principal_crossed_root_payoff (p y h q J L H S X U T B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X)) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hT : Γ ⊢[PRAAx] le one T)
    (hH : Γ ⊢[PRAAx] le one H) (Hbound : Γ ⊢[PRAAx] le H h) (scale : Γ ⊢[PRAAx] le y (h*H))
    (short : Γ ⊢[PRAAx] le (num 8*h) y)
    (hdyadic : Γ ⊢[PRAAx] le (y+h) (unit T)) (hsquare : Γ ⊢[PRAAx] le (y+h) (B*B)) :
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ realCut (s J) (s T) r))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*weightedScale p h B)*weightedChargeMass chargeBody J H q+chargeDenominator*(length R*commonRounding p y h J B))
      (chargeDenominator*commonDenominator p h J)) :=
  principal_crossed_root_payoff_at_original_clock p y h q J L H S X U T B hq hL hS hX hU hy hh hT hH Hbound scale short
    (le_trans (le_add_right y h) hdyadic)
    (le_trans hdyadic (pw_le_pw_exp (Common.one_le_succ one)
      (le_congr (.eqRefl _) (by ipra_ring) (le_add_right T T)))) hsquare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalCrossedRootPayoff
