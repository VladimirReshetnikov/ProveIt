import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronCommonCutoffClocks
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronMixedPayments

/-! Instantiate the two actual sampled cutoff rows with a computed common
mesh and full-turn precision. The chosen analytic scales remain explicit. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronComputedCutoffRows

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinFullTurnName (fullTurnName)
open ComplexQuarticDyadicTail (dyadic subst_dyadic)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianReciprocalSquareMixedTail (rowNumerator rowDenominator)
open RetainedPerronCommonClosureMesh (commonClosureRefinement)
open RetainedPerronCommonCutoffClocks (cutoff subst_cutoff commonRefinementBudget subst_commonRefinementBudget
  commonTurnPrecision subst_commonTurnPrecision payments_at common_refinement_budget_positive)
open RetainedPerronMixedPayments (cutoffSideBudget cutoffUniformBudget refinedBudgetDenominator)
open RetainedPerronMixedRowError (phaseErrorNumerator phaseErrorDenominator)
open RetainedPerronOuterSideCaps (outerSideRadius subst_outerSideRadius)
open RetainedPerronRationalWinding (chartPole chartPoleNumerator chartDenominator chartDilation)
open RetainedPerronScalarClosureTransfer (cutoff_window_against_positive_part)
open RetainedPerronWindingGeometry (closingScale poleNumerator)
open RetainedPrimePowerEulerName (shell subst_shell clock subst_clock)
open RetainedRightPerronSmoothedAverage (cutoffMixedRowErrors)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def poleDenominatorProduct (J M S₀ U : PTm n) : PTm n :=
  let d (left atZero : Bool) := rawDen (chartPole J M S₀ U left atZero)
  (d true true*d true false)*(d false true*d false false)

private theorem subst_common_refinement {m : ℕ} (σ : Fin n → PTm m) (J M S₀ U F : PTm n) :
    Syn.subst σ (commonClosureRefinement J M S₀ U F) =
      commonClosureRefinement (Syn.subst σ J) (Syn.subst σ M) (Syn.subst σ S₀) (Syn.subst σ U) (Syn.subst σ F) := by
  change Syn.subst σ (F*poleDenominatorProduct J M S₀ U) =
    Syn.subst σ F*poleDenominatorProduct (Syn.subst σ J) (Syn.subst σ M) (Syn.subst σ S₀) (Syn.subst σ U)
  simp [poleDenominatorProduct,chartPole,chartPoleNumerator,chartDenominator,chartDilation,closingScale,poleNumerator]

/-- Physical grid refinement shared by both original cutoffs. -/
def refinement (s p y h G J M S₀ H T : PTm n) : PTm n :=
  commonClosureRefinement J M S₀ (S₀*M) (commonRefinementBudget p y h G J M S₀ H T (dyadic (shell s)))

/-- Full-turn sample at the largest required precision on that grid. -/
def turnSample (s p y h G J M S₀ H T z : PTm n) : PTm n :=
  ap2 fullTurnName (commonTurnPrecision p y h G J M S₀ H T (dyadic (shell s))) z

ipra_subst refinement [subst_common_refinement]
private theorem subst_turnSample {m : ℕ} (σ : Fin n → PTm m) (s p y h G J M S₀ H T z : PTm n) :
    Syn.subst σ (turnSample s p y h G J M S₀ H T z) =
      turnSample (Syn.subst σ s) (Syn.subst σ p) (Syn.subst σ y) (Syn.subst σ h) (Syn.subst σ G)
        (Syn.subst σ J) (Syn.subst σ M) (Syn.subst σ S₀) (Syn.subst σ H) (Syn.subst σ T) (Syn.subst σ z) := by
  simp only [turnSample,subst_ap2,subst_commonTurnPrecision,subst_dyadic,subst_shell]

ipra_subst phaseErrorNumerator [subst_clock,pw,subst_ap2,two,PTm.subst_num]
ipra_subst phaseErrorDenominator [subst_clock,PTm.subst_num]
ipra_subst cutoffSideBudget [pw,subst_ap2,two,PTm.subst_num]
ipra_subst cutoffUniformBudget [pw,subst_ap2,two,PTm.subst_num]
ipra_subst refinedBudgetDenominator

/-- The computed refinement gives a positive physical grid denominator
and the original height bound on that same grid. -/
theorem refined_window_geometry (s p y h G J M S₀ H T : PTm n)
    (hS₀ : Γ ⊢[PRAAx] le one S₀) (hH : Γ ⊢[PRAAx] le M H) :
    let A := refinement s p y h G J M S₀ H T
    Γ ⊢[PRAAx] le one (A*S₀) ⋏ le (A*(S₀*M)) ((A*S₀)*H) := by
  let U := S₀*M
  let X := dyadic (shell s)
  let F := commonRefinementBudget p y h G J M S₀ H T X
  let A := refinement s p y h G J M S₀ H T
  have hF := common_refinement_budget_positive (Γ := Γ) p y h G J M S₀ H T X
    (unit_positive (two*shell s))
  have hA : Γ ⊢[PRAAx] le one A := by
    change Γ ⊢[PRAAx] le one (F*poleDenominatorProduct J M S₀ U)
    exact positive_product _ _ hF
      (positive_product _ _
        (positive_product _ _ (raw_den_positive _) (raw_den_positive _))
        (positive_product _ _ (raw_den_positive _) (raw_den_positive _)))
  exact .andI (positive_product _ _ hA hS₀)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (A*S₀) hH))

/-- The computed common clocks pay every in-range row of either actual
cutoff, with the same original report weight observation k. -/
theorem computed_cutoff_rows (k s p y h G J M S₀ H T z : PTm n) (upper : Bool)
    (hp : Γ ⊢[PRAAx] le one p) (hy : Γ ⊢[PRAAx] le one y)
    (hY : Γ ⊢[PRAAx] le (y+h) (unit G)) (hX : Γ ⊢[PRAAx] le (dyadic (shell s)) (unit G))
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hh : Γ ⊢[PRAAx] le one h)
    (hH : Γ ⊢[PRAAx] le M H) (hT : Γ ⊢[PRAAx] le one T)
    (hk : Γ ⊢[PRAAx] le p k)
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*outerSideRadius M H)+num 46) (unit p)) :
    let X := dyadic (shell s)
    let B := cutoff y h upper
    let A := refinement s p y h G J M S₀ H T
    let Z := turnSample s p y h G J M S₀ H T z
    Γ ⊢[PRAAx] cutoffMixedRowErrors k s B h (A*S₀) H (A*(S₀*M)) Z
      (cutoffSideBudget B) (h*M) (cutoffUniformBudget B X M T s p h) (refinedBudgetDenominator s p h T) := by
  let sh (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let X := dyadic (shell (sh s))
  let I := lt i X
  let Δ := I :: Γ.map Fm.shift
  let B := cutoff (sh y) (sh h) upper
  let N := succ i
  let F := commonRefinementBudget (sh p) (sh y) (sh h) (sh G) (sh J) (sh M) (sh S₀) (sh H) (sh T) X
  let t := commonTurnPrecision (sh p) (sh y) (sh h) (sh G) (sh J) (sh M) (sh S₀) (sh H) (sh T) X
  let kN := sh p+clock (sh s)
  have hb : Γ ⊢[PRAAx] le one (cutoff y h upper) := by
    cases upper
    · exact hy
    · exact le_trans hy (le_add_right y h)
  have hbg : Γ ⊢[PRAAx] le (cutoff y h upper) (unit G) := by
    cases upper
    · exact le_trans (le_add_right y h) hY
    · exact hY
  refine .allI (.impI ?_)
  have hi : Δ ⊢[PRAAx] lt i X := Prf.hyp0
  have hng : Δ ⊢[PRAAx] le N (unit (sh G)) :=
    le_trans hi (by simpa only [sh,X,Syn.shift,subst_shell,subst_dyadic,subst_unit] using
      (Order.shift_le hX).wk (ψ := I))
  have hleft := payments_at (Γ := Δ) (sh p) (sh y) (sh h) (sh G) (sh J) (sh M) (sh S₀) (sh H) (sh T)
    X i upper true hi
  have hright := payments_at (Γ := Δ) (sh p) (sh y) (sh h) (sh G) (sh J) (sh M) (sh S₀) (sh H) (sh T)
    X i upper false hi
  have point := cutoff_window_against_positive_part (Γ := Δ) (sh s) (sh p) (sh k) kN B N X (sh h) (sh G)
    (sh J) (sh M) (sh S₀) (sh H) F t (sh z) (sh T)
    (Order.shift_one_le hp).wk
    (by simpa only [B,sh,Syn.shift,subst_cutoff] using (Order.shift_one_le hb).wk (ψ := I))
    (Common.one_le_succ i) hi
    (by simpa only [B,sh,Syn.shift,subst_cutoff,subst_unit] using (Order.shift_le hbg).wk (ψ := I))
    hng
    (by simpa only [sh,Syn.shift,PTm.subst_succ,PTm.subst_zero] using (Order.shift_le hM).wk (ψ := I))
    (Order.shift_one_le hS₀).wk (Order.shift_one_le hh).wk
    (Order.shift_le hH).wk (Order.shift_one_le hT).wk (Order.shift_le hk).wk
    (le_add_right _ _) (le_add_left _ _)
    (by simpa only [sh,Syn.shift,subst_unit,subst_outerSideRadius,PTm.subst_add,PTm.subst_mul,PTm.subst_num,
      pw,subst_ap2] using (Order.shift_le pay).wk (ψ := I))
    hleft.andE₁ hright.andE₁ hleft.andE₂
  simp only [Syn.shift,subst_cutoff,subst_refinement,subst_turnSample,subst_cutoffSideBudget,
    subst_cutoffUniformBudget,subst_refinedBudgetDenominator,PTm.subst_mul,subst_dyadic,subst_shell]
  simpa only [B,N,F,t,sh,X,Δ,I,i,Syn.shift,refinement,turnSample,cutoffSideBudget,cutoffUniformBudget,
    refinedBudgetDenominator,rowNumerator,rowDenominator] using point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronComputedCutoffRows
