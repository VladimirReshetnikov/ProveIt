import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostBoxCount
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.NaturalBinaryDecaySum

/-! # Sum the strict exceedance bounds on the original horizontal grid -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDyadicTail

open_ipra
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalPassingMark (valueRounding quadratureCount)
open RetainedHorizontalCostSample (subst_reportHeightDivisions)
open RetainedHorizontalCostBoxCount (subst_valueRounding subst_quadratureCount)
open RetainedHorizontalCostBoxCount (largeCount subst_boxData large_count_inverse_square large_count_zero_of_cap)
open RetainedHorizontalForbiddenHeight (radiusSteps height_divisions_factor)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Analysis.NaturalBinaryDecaySum (sum_le_of_binary_decay)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst largeCount [subst_reportHeightDivisions, subst_quadratureCount, subst_boxData]

/-- The strict exceedance contribution at the given inverse radius. -/
def layerCost (J R r T : PTm n) (top : Bool) : PTm n :=
  valueRounding R*T*largeCount J R r T top

ipra_subst layerCost [subst_valueRounding, subst_largeCount]

private theorem cap_le_height (R : PTm n) : Γ ⊢[PRAAx] le (safetyDenominator R) (reportHeightDivisions R) := by
  let w := succ (length R)
  have wpos : Γ ⊢[PRAAx] le one w := Common.one_le_succ _
  have zpos : Γ ⊢[PRAAx] le one (num 1024 : PTm n) := Common.one_le_succ (num 1023)
  have kpos : Γ ⊢[PRAAx] le one (radiusSteps R) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ zpos wpos) wpos
  exact le_congr (Common.mul_one_right _) (height_divisions_factor R).eqSymm
    (mul_le_mul_left (safetyDenominator R) kpos)

/-- The weighted count decays at least inversely in the threshold.
Thresholds outside the useful range have zero strict count. -/
theorem layer_cost_times_threshold (J R r T : PTm n) (top : Bool) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (T*layerCost J R r T top)
      (num 9*(reportHeightDivisions R*quadratureCount R)*valueRounding R) := by
  refine .orE (lt_or_le (reportHeightDivisions R) T) ?_ ?_
  · have h := large_count_zero_of_cap J R r T top (le_trans (cap_le_height (Γ := Γ) R).wk (le_of_lt Prf.hyp0))
    have e := (congrMul (.eqRefl (valueRounding R*T)) h).eqTrans (mul_zero _)
    have z := (congrMul (.eqRefl T) e).eqTrans (mul_zero _)
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)
  · have h := large_count_inverse_square J R r T top hT.wk Prf.hyp0
    have paid := mul_le_mul_right (valueRounding R) h
    exact le_congr (by unfold layerCost; ipra_ring) (.eqRefl _) paid

/-- Sum the actual grid exceedance layers with a literal readback at
each power-of-two threshold. -/
theorem sum_pole_layers_le (f : PTm 2) (J R r K x : PTm n) (top : Bool)
    (read : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift K) ⟶
      (inst2 f (var 0) (Syn.shift x) ≐
        layerCost (Syn.shift J) (Syn.shift R) (Syn.shift r) (pw two (var 0)) top))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) K x)
      (num 18*(reportHeightDivisions R*quadratureCount R)*valueRounding R) := by
  let L := num 9*(reportHeightDivisions R*quadratureCount R)*valueRounding R
  refine le_congr (.eqRefl _) (by unfold L; ipra_ring) (sum_le_of_binary_decay f K x L (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift K) :: Γ.map Fm.shift
  let T : PTm (n+1) := pw two (var 0)
  have index : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := Prf.hyp0
  have paid := layer_cost_times_threshold (Syn.shift J) (Syn.shift R) (Syn.shift r) T top
    (pw_one_le (Γ := Δ) Common.one_le_two (var 0))
  have transfer := le_congr (congrMul (.eqRefl T) (read.allOpen.wk.impE index)).eqSymm (.eqRefl _) paid
  simpa only [L, T, Syn.shift, PTm.subst_num, PTm.subst_mul, subst_reportHeightDivisions,
    subst_quadratureCount, subst_valueRounding] using transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalDyadicTail
