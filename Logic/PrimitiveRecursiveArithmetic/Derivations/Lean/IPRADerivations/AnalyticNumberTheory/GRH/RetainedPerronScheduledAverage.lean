import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronComputedCutoffRows
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronMixedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronMixedPayments

/-! The original finite Euler window on the computed common Perron
mesh is close to the sampled smoothed prime-power average. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronScheduledAverage

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GeneratedExponentTables (count)
open RetainedPerronCommonCutoffClocks (cutoff)
open RetainedPerronComputedCutoffRows (refinement turnSample refined_window_geometry computed_cutoff_rows)
open RetainedPerronMixedGeometry (closingPrecision closing_geometry_guards closing_precision_guards)
open RetainedPerronMixedPayments (closingHeight closingWindingIndex observationFloor observation_covers_cutoff
  scheduled_tolerance_paid two_cutoff_average_paid cutoffSideBudget cutoffUniformBudget refinedBudgetDenominator)
open RetainedPrimePowerEulerName (shell)
open RetainedRightContourEulerRows (signedEulerWindow)
open RetainedRightPerronSmoothedAverage (sampledAverage cutoffMixedRowErrors)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- After the computed observation floor, the original sampled Perron
window on one common mesh attains the requested dyadic tolerance. -/
theorem scheduled_perron_average (s y h q o J S₀ H v z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hs : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (observationFloor b y h v) s)
    (hH : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (closingHeight b s v) H) :
    let b := pw (y+h) (num 3)+pw y (num 3)
    let M := closingHeight b s v
    let T := closingWindingIndex s v
    let p := closingPrecision b s v H
    let G := two*shell s
    let A := refinement s p y h G J M S₀ H T
    let Z := turnSample s p y h G J M S₀ H T z
    Γ ⊢[PRAAx] distanceBounded (signedEulerWindow p s y h q o (A*S₀) H (A*(S₀*M)))
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v) := by
  let b := pw (y+h) (num 3)+pw y (num 3)
  let M := closingHeight b s v
  let T := closingWindingIndex s v
  let p := closingPrecision b s v H
  let G := two*shell s
  let A := refinement s p y h G J M S₀ H T
  let Z := turnSample s p y h G J M S₀ H T z
  have hX := observation_covers_cutoff b y h v s hs
  have shape := closing_geometry_guards (Γ := Γ) b s v
  have clocks := closing_precision_guards (Γ := Γ) b s v H
  have geometry := refined_window_geometry s p y h G J M S₀ H T hS₀ hH
  have paid := scheduled_tolerance_paid s p b y h v hh hs clocks.andE₂.andE₁
  have rows (upper : Bool) :
      let B := cutoff y h upper
      Γ ⊢[PRAAx] cutoffMixedRowErrors p s B h (A*S₀) H (A*(S₀*M)) Z (cutoffSideBudget B) (h*M)
        (cutoffUniformBudget B (dyadic (shell s)) M T s p h) (refinedBudgetDenominator s p h T) :=
    computed_cutoff_rows p s p y h G J M S₀ H T z upper
      clocks.andE₁ hy hX (le_refl (unit G)) shape.andE₁ hS₀ hh hH shape.andE₂
      (le_refl p) clocks.andE₂.andE₂.andE₂
  exact two_cutoff_average_paid p s y h q o (A*S₀) H (A*(S₀*M)) Z p M T v
    hq ho hh (le_trans Common.one_le_two shape.andE₁) shape.andE₂ geometry.andE₂ hX paid (rows true) (rows false)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronScheduledAverage
