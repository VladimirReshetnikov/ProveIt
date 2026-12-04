import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronCommonClosureMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronComputedCutoffRows
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronMixedPayments

/-! The original finite Euler window on the computed common Perron
mesh is close to the sampled smoothed prime-power average. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronScheduledAverage

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterMachinFullTurnName (fullTurnName)
open ComplexQuarticDyadicTail (dyadic)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GeneratedExponentTables (count)
open RetainedPerronCommonClosureMesh (commonClosureRefinement)
open RetainedPerronCommonCutoffClocks (cutoff commonRefinementBudgetAtHeight commonTurnPrecision)
open RetainedPerronComputedCutoffRows (refinement turnSample refined_window_geometry computed_cutoff_rows
  refinementAtHeight refined_window_geometry_at_height_with_refinement
  computed_cutoff_rows_at_height_with_clocks)
open RetainedPerronMixedGeometry (closingPrecision closing_geometry_guards closing_precision_guards
  closingPrecisionAtHeight closing_precision_at_height_guards)
open RetainedPerronMixedPayments (closingHeight closingWindingIndex observationFloor observation_covers_cutoff
  scheduled_tolerance_paid two_cutoff_average_paid cutoffSideBudget cutoffUniformBudget refinedBudgetDenominator
  scheduled_tolerance_at_marked_height_paid two_cutoff_average_at_height_paid)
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

/-- The original Euler window at the marked rational height has the same
sampled average target and requested dyadic tolerance. -/
theorem scheduled_perron_average_at_height_with_clocks (s y h q o J S₀ U H v z k F t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hs : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (observationFloor b y h v) s)
    (below : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (S₀*closingHeight b s v) U)
    (above : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le U (S₀*succ (closingHeight b s v)))
    (height : Γ ⊢[PRAAx] le U (S₀*H)) :
    let b := pw (y+h) (num 3)+pw y (num 3)
    let M := closingHeight b s v
    let T := closingWindingIndex s v
    let p := closingPrecisionAtHeight b s v H (succ M)
    let G := two*shell s
    let A := commonClosureRefinement J M S₀ U F
    let Z := ap2 fullTurnName t z
    (Γ ⊢[PRAAx] le p k) →
    (Γ ⊢[PRAAx] le (commonRefinementBudgetAtHeight p y h G J M S₀ U H T (dyadic (shell s))) F) →
    (Γ ⊢[PRAAx] le (commonTurnPrecision p y h G J M S₀ H T (dyadic (shell s))) t) →
    (Γ ⊢[PRAAx] distanceBounded (signedEulerWindow k s y h q o (A*S₀) H (A*U))
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v)) := by
  intro b M T p G A Z hK hF ht
  have hX := observation_covers_cutoff b y h v s hs
  have shape := closing_geometry_guards (Γ := Γ) b s v
  have hM := le_trans Common.one_le_two shape.andE₁
  have clocks := closing_precision_at_height_guards (Γ := Γ) b s v H (succ M)
  have geometry := refined_window_geometry_at_height_with_refinement s p y h G J M S₀ U H T F hS₀ height hF
  have paid := scheduled_tolerance_at_marked_height_paid s p b y h v hM hh hs clocks.andE₂.andE₁
  have rows (upper : Bool) :
      let B := cutoff y h upper
      Γ ⊢[PRAAx] cutoffMixedRowErrors k s B h (A*S₀) H (A*U) Z (cutoffSideBudget B) (h*M)
        (cutoffUniformBudget B (dyadic (shell s)) (succ M) T s p h) (refinedBudgetDenominator s p h T) :=
    computed_cutoff_rows_at_height_with_clocks k s p y h G J M S₀ U H (succ M) T z F t upper
      clocks.andE₁ hy hX (le_refl (unit G)) shape.andE₁ hS₀ hh below above height above shape.andE₂
      hK clocks.andE₂.andE₂.andE₂ hF ht
  exact two_cutoff_average_at_height_paid k s y h q o (A*S₀) H (A*U) Z p M (succ M) T v
    hq ho hh hM shape.andE₂ geometry.andE₂ hX paid (rows true) (rows false)

theorem scheduled_perron_average_at_height_with_refinement (s y h q o J S₀ U H v z k F : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hs : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (observationFloor b y h v) s)
    (below : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (S₀*closingHeight b s v) U)
    (above : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le U (S₀*succ (closingHeight b s v)))
    (height : Γ ⊢[PRAAx] le U (S₀*H))
    (hK : let b := pw (y+h) (num 3)+pw y (num 3)
      let M := closingHeight b s v
      Γ ⊢[PRAAx] le (closingPrecisionAtHeight b s v H (succ M)) k)
    (hF : let b := pw (y+h) (num 3)+pw y (num 3)
      let M := closingHeight b s v
      let p := closingPrecisionAtHeight b s v H (succ M)
      Γ ⊢[PRAAx] le
        (commonRefinementBudgetAtHeight p y h (two*shell s) J M S₀ U H (closingWindingIndex s v)
          (dyadic (shell s))) F) :
    let b := pw (y+h) (num 3)+pw y (num 3)
    let M := closingHeight b s v
    let T := closingWindingIndex s v
    let p := closingPrecisionAtHeight b s v H (succ M)
    let G := two*shell s
    let A := commonClosureRefinement J M S₀ U F
    let Z := turnSample s p y h G J M S₀ H T z
    Γ ⊢[PRAAx] distanceBounded (signedEulerWindow k s y h q o (A*S₀) H (A*U))
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v) :=
  scheduled_perron_average_at_height_with_clocks s y h q o J S₀ U H v z k F _
    hq ho hy hh hS₀ hs below above height hK hF (le_refl _)

/-- Use the earliest computed numerator clock and refinement. -/
theorem scheduled_perron_average_at_height (s y h q o J S₀ U H v z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hs : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (observationFloor b y h v) s)
    (below : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le (S₀*closingHeight b s v) U)
    (above : let b := pw (y+h) (num 3)+pw y (num 3)
      Γ ⊢[PRAAx] le U (S₀*succ (closingHeight b s v)))
    (height : Γ ⊢[PRAAx] le U (S₀*H)) :
    let b := pw (y+h) (num 3)+pw y (num 3)
    let M := closingHeight b s v
    let T := closingWindingIndex s v
    let p := closingPrecisionAtHeight b s v H (succ M)
    let G := two*shell s
    let A := refinementAtHeight s p y h G J M S₀ U H T
    let Z := turnSample s p y h G J M S₀ H T z
    Γ ⊢[PRAAx] distanceBounded (signedEulerWindow p s y h q o (A*S₀) H (A*U))
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v) :=
  scheduled_perron_average_at_height_with_refinement s y h q o J S₀ U H v z _ _
    hq ho hy hh hS₀ hs below above height (le_refl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronScheduledAverage
