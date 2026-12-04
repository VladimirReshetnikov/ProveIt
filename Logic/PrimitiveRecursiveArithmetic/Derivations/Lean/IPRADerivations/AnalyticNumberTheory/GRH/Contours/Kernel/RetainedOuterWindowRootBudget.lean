import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorOuterBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorCommonSampling

/-!
# The original root clock pays the outer Taylor window correction

The root sampler can pay both the requested suffix precision and the
binary length of the literal Taylor cutoff. The fixed cycle overhead
fits in the term count, leaving the observation stage to pay the suffix.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOuterWindowRootBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open NonprincipalTaylorCoefficientProgram (cutoff valuePrecision)
open RetainedTaylorCommonSampling (rootClock)
open QuarticTaylorBudgets (coefficientPrecisionFor termCountFor)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedCharacterDyadicCycle (cyclePrecision)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedTaylorOuterBudget (term_add_stage_le_precision cycle_floor_le_term_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def meanPrecision (N r : PTm n) : PTm n := r+succ (binaryLength N)

private theorem length_mono {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (binaryLength a) (binaryLength b) := by
  refine .orE (lt_or_le (binaryLength b) (binaryLength a)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal a (binaryLength b) Prf.hyp0)
    (le_trans h (binary_length_correct b).andE₁).wk)

theorem root_and_mean_guards (q J k H r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] le r k)
    (hH : Γ ⊢[PRAAx] le H (cutoff q J (coefficientPrecisionFor q J k))) :
    let N := cutoff q J (coefficientPrecisionFor q J k)
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q (meanPrecision N r))) (rootClock q J k) ⋏
      le ((N+H)*unit r) (unit (meanPrecision N r)) := by
  let S := coefficientPrecisionFor q J k
  let M := termCountFor q J k
  let N := cutoff q J S
  let j := pred M
  let w := binaryLength N
  have hN : Γ ⊢[PRAAx] le one N :=
    Common.one_le_mul _ _ hq (Common.one_le_mul _ _ (le_add_left one (anchor J)) (unit_positive (succ S)))
  have hb : Γ ⊢[PRAAx] le w (binaryLength (N*pw N j)) :=
    length_mono (le_congr (Common.mul_one_right N) (.eqRefl _)
      (mul_le_mul_left N (pw_one_le hN j)))
  have hCycle := cycle_floor_le_term_count (Γ := Γ) q J k
  have hQR := term_add_stage_le_precision (Γ := Γ) q J k
  have root : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q (meanPrecision N r))) (rootClock q J k) := by
    change Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q (meanPrecision N r)))
      (S+two+binaryLength (N*pw N j))
    dsimp only [phasePrecisionFloor,cyclePrecision,meanPrecision] at *
    ipra_le sl hCycle + sl hQR + sl hr + sl hb + 1
  have cap : Γ ⊢[PRAAx] le N (unit w) := (binary_length_correct (Γ := Γ) N).andE₁
  have addCap : Γ ⊢[PRAAx] le (N+H) (unit (succ w)) := by
    have hCap := le_trans hH cap
    have hsum : Γ ⊢[PRAAx] le (N+H) (unit w+unit w) := by
      ipra_le sl cap + sl hCap
    exact le_congr (.eqRefl _) ((pw_succ two w).eqTrans (by unfold unit; ipra_ring)).eqSymm hsum
  have divEq : Γ ⊢[PRAAx] unit (meanPrecision N r) ≐ unit (succ w)*unit r :=
    (pw_add two r (succ w)).eqTrans (mul_comm _ _)
  exact .andI root (le_congr (.eqRefl _) divEq.eqSymm (mul_le_mul_right (unit r) addCap))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedOuterWindowRootBudget
