import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootWeightSum
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleResidueSampling

/-! Transfer exact row estimates to the retained principal residue fold. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootFoldBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianReconstructionRoots (distance_zero_iff)
open RetainedCrossedRootBin (binIndex)
open RetainedCrossedRootBinMask (subst_binIndex)
open RetainedCrossedRootWeightSum (dataWithWeights subst_dataWithWeights occurrenceBody occurrenceWeight occurrence_at occurrence_weight_sum_le)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftCommonCharge (chargeDenominator chargeBody)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedPrincipalCrossedRootCharge (weightedCounts principal_weighted_count_paid)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases subst_crossingBit)
open RetainedRectangleResidueSampling (rootKernel residueRow residue_row_selected residue_row_rejected residueFold
  foldBody foldData fold_body_at subst_foldData)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_bounded (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded qzero A D :=
  bounded_radius_mono _ zero D A D hD hD (le_congr (zero_mul D).eqSymm (.eqRefl _) (zero_le _)) ((distance_zero_iff qzero zero D hD).iffMp
    (distance_refl_zero qzero D hD))

private theorem fold_affine_cap (f g : PTm 2) (N x y A E D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ bounded (inst2 f (var 0) (Syn.shift x))
      (Syn.shift A*inst2 g (var 0) (Syn.shift y)+Syn.shift E) (Syn.shift D))) :
    Γ ⊢[PRAAx] bounded (sum f N x) (A*ap2 (sumF g) N y+N*E) D := by
  let s (t : PTm n) := Syn.shift t
  let P := bounded (sum f (var 0) (s x)) (s A*ap2 (sumF g) (var 0) (s y)+var 0*s E) (s D)
  have qf : P.QF := by simp [P,bounded,RationalArgmin.rationalLE,le_QF]
  suffices finish : Γ ⊢[PRAAx] P.subst (Syn.inst N) by simpa [P,s] using finish
  refine qfIndUpTo N qf ?_ ?_
  · simp only [P,s,subst_bounded,subst_sum,subst_ap2,PTm.subst_mul,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    exact bound_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm (.eqRefl _) (.eqRefl _) (zero_bounded _ D hD)
  · simp only [P,s,subst_bounded,subst_sum,subst_ap2,PTm.subst_mul,PTm.subst_add,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
    refine .impI (bound_congr (GaussianRationalFiniteSum.sum_succ f _ _).eqSymm ?_ (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ (Order.shift_one_le hD).wk.wk Prf.hyp1 (.impE h.allOpen.wk.wk Prf.hyp0)))
    refine (by ipra_ring : _ ⊢[PRAAx] _ ≐
      s A*(ap2 (sumF g) (var 0) (s y)+inst2 g (var 0) (s y))+succ (var 0)*s E).eqTrans ?_
    exact congrAdd (congrMul (.eqRefl _) (sum_succ' g (var 0) (s y)).eqSymm) (.eqRefl _)

/-- A uniform weighted cap, with a shared additive rounding allowance,
pays the original Gaussian residue sum on the actual principal table. -/
theorem principal_residue_fold_paid (p y h q J L H S X U A E D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hX : Γ ⊢[PRAAx] le S (num 4*X))
    (hU : Γ ⊢[PRAAx] le U (S*succ J)) (hD : Γ ⊢[PRAAx] le one D) :
    let R := PrincipalTaylorSplit.roots q J (reportSplitStage q J L)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let r := entry (s R) i
    let hit := crossingBit (s J) (s S) (s X) (s U) r ≐ one
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ strictInterior (s J) (s S) (s X) (s U) r))) →
    (Γ ⊢[PRAAx] .all (lt i (length (s R)) ⟶ (hit ⟶ bounded (rootKernel (s p) (s y) (s h) (s J) r)
      (s A*weightNumerator (s J) (s H) (binIndex r)+s E) (s D)))) →
    (Γ ⊢[PRAAx] bounded (residueFold p y h J S X U R)
      ((num 28*A)*weightedChargeMass chargeBody J H q+chargeDenominator*(length R*E))
      (chargeDenominator*D)) := by
  intro R s i r hit strict rows
  let Z := dataWithWeights J H S X U R
  let W := ap2 (sumF occurrenceBody) (length R) Z
  let C : PTm n := chargeDenominator
  let T := weightedChargeMass chargeBody J H q
  have count := principal_weighted_count_paid q J L H S X U hq hL hS hX hU strict
  have assignment := occurrence_weight_sum_le J H S X U R hU strict
  have paid : Γ ⊢[PRAAx] le (C*W) (num 28*T) := le_trans (mul_le_mul_left C assignment) count
  have scaled := add_le_add_right (C*(length R*E)) (mul_le_mul_left A paid)
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_succ (num 15)
  have hCD := positive_product C D hC hD
  refine bounded_radius_mono _ (A*W+length R*E) D _ _ hD hCD ?_ ?_
  · change Γ ⊢[PRAAx] le ((A*W+length R*E)*(C*D)) (((num 28*A)*T+C*(length R*E))*D)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right D scaled)
  refine fold_affine_cap foldBody occurrenceBody (length R) (foldData p y h J S X U R) Z A E D hD (.allI (.impI ?_))
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  let M := foldData (s p) (s y) (s h) (s J) (s S) (s X) (s U) (s R)
  let Z' := dataWithWeights (s J) (s H) (s S) (s X) (s U) (s R)
  let row := residueRow (s p) (s y) (s h) (s J) (s S) (s X) (s U) r
  let w := weightNumerator (s J) (s H) (binIndex r)
  have d : Δ ⊢[PRAAx] le one (s D) := (Order.shift_one_le hD).wk
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := Prf.hyp0
  have cap := rows.allOpen.wk.impE live
  have atRow : Δ ⊢[PRAAx] inst2 foldBody i M ≐ row := fold_body_at _ _ _ _ _ _ _ _ _
  have read : Δ ⊢[PRAAx] inst2 occurrenceBody i Z' ≐ crossingBit (s J) (s S) (s X) (s U) r*w :=
    occurrence_at _ _ _ _ _ _ _
  have bound : Δ ⊢[PRAAx] bounded (inst2 foldBody i M) (s A*inst2 occurrenceBody i Z'+s E) (s D) := by
    refine .orE (crossing_bit_cases (s J) (s S) (s X) (s U) r) ?_ ?_
    · exact bound_congr (atRow.wk.eqTrans (residue_row_rejected _ _ _ _ _ _ _ _ Prf.hyp0)).eqSymm
        (.eqRefl _) (.eqRefl _) (zero_bounded _ _ d.wk)
    · have eq := read.wk.eqTrans ((congrMul (Prf.hyp0 : (hit :: Δ) ⊢[PRAAx] hit) (.eqRefl w)).eqTrans (one_mul w))
      exact bound_congr (atRow.wk.eqTrans (residue_row_selected _ _ _ _ _ _ _ _ Prf.hyp0)).eqSymm
        (congrAdd (congrMul (.eqRefl _) eq.eqSymm) (.eqRefl _)) (.eqRefl _) (cap.wk.impE Prf.hyp0)
  simpa only [Δ,s,i,M,Z,Z',Syn.shift,subst_length,subst_foldData,subst_dataWithWeights] using bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootFoldBudget
