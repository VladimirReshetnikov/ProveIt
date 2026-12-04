import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostDyadicLayers
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDyadicTail

/-! # The original finite horizontal pole area bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPoleArea

open_ipra
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostBoxCount (subst_quadratureCount subst_valueRounding)
open RetainedHorizontalCostSample (subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalCostDyadicLayers (poleMass poleData layerBody layer_at pole_mass_le_dyadic_layers)
open RetainedHorizontalDyadicTail (layerCost sum_pole_layers_le)
open LeanProofs.IPRA.Analysis.NaturalDyadicCostLayers (threshold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cap_horizon (G : PTm n) : Γ ⊢[PRAAx] le G (pw two (succ G)) := by
  have left := congrAdd (pw_base_one (Γ := Γ) (succ G))
    ((congrMul (.eqRefl (succ G)) (pw_base_one G)).eqTrans (Common.mul_one_right _))
  have upper : Γ ⊢[PRAAx] le (one+succ G) (pw two (succ G)) :=
    le_congr left (.eqRefl _) (pw_bernoulli_unit one G)
  exact le_trans (le_succ_self G) (le_trans (le_add_left _ _) upper)

/-- For one original returned occurrence and one sign, the total rounded
pole score over the prescribed two-dimensional grid is at most nineteen
times the baseline of one unit per sample. -/
theorem original_pole_grid_mass_le (J R r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le (poleMass J R r top)
      (num 19*(succ (reportHeightDivisions R)*quadratureCount R*valueRounding R)) := by
  let M := reportHeightDivisions R
  let Q := quadratureCount R
  let W := valueRounding R
  let K := succ (safetyDenominator R)
  let X := poleData J R r
  have initial := pole_mass_le_dyadic_layers (Γ := Γ) J R r K top (cap_horizon (safetyDenominator R))
  have tail := sum_pole_layers_le (Γ := Γ) (layerBody top) J R r K X top (.allI (.impI ?_))
  · refine le_trans initial (le_trans (add_le_add_left (succ M*(Q*W)) tail) ?_)
    have t := mul_le_mul_right (Q*W) (mul_le_mul_left (num 18) (le_succ_self (Γ := Γ) M))
    exact le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (succ M*(Q*W)) t)
  · let s (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (s K) :: Γ.map Fm.shift
    have atLayer := layer_at (Γ := Δ) (s J) (s R) (s r) (var 0) top
    simpa only [Δ, s, X, Syn.shift, RetainedHorizontalCostDyadicLayers.subst_poleData, threshold,
      layerCost] using atLayer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalPoleArea
