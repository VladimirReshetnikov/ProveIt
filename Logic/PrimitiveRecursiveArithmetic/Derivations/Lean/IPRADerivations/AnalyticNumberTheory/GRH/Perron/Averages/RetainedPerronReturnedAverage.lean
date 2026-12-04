import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronTurnNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronCommonCutoffClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronReturnedClock
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronScheduledAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerFold

/-! Compare the actual returned-root window to the smoothed prime-power average. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronReturnedAverage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (qmul canonical qadd_canonical)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalSumSegments (segment)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open ComplexQuarticDyadicTail (dyadic)
open RetainedPerronCommonCutoffClocks (commonTurnPrecision)
open RetainedPerronTurnNormalization (normalizeContour normalize_contour_distance)
open RetainedPerronComputedCutoffRows (refined_window_geometry refinement turnSample)
open RetainedPerronMixedGeometry (closingPrecision)
open RetainedPerronMixedPayments (closingHeight closingWindingIndex)
open RetainedPerronReturnedClock (returnedObservation returned_observation_paid)
open RetainedPerronScheduledAverage (scheduled_perron_average)
open RetainedPrimePowerEulerName (shell)
open RetainedRightContourRootSum (perRootFold queryRows weightRows)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedRightReturnedEulerFold (returned_root_window_euler_error_at)
open RetainedRightReturnedEulerQuotient (comparisonStage)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A paid successful Taylor split at the chosen height has its actual
root fold within the requested tolerance of the original smoothed average. -/
theorem scheduled_returned_root_average (v y h q o S₀ k z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (successful : let b := pw (y+h) (num 3)+pw y (num 3)
      let S := entry (block q) o
      let s := returnedObservation b y h (succ v)
      let H := closingHeight b s (succ v)
      Γ ⊢[PRAAx] status (sndT S) q (fstT S) H k ≐ one)
    (ready : let b := pw (y+h) (num 3)+pw y (num 3)
      let s := returnedObservation b y h (succ v)
      let H := closingHeight b s (succ v)
      Γ ⊢[PRAAx] le (comparisonStage (succ (succ (valueClock (succ v) y h H))) q H) (succ k)) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let C := entry (block q) o
    let s := returnedObservation b y h v'
    let H := closingHeight b s v'
    let T := closingWindingIndex s v'
    let p := closingPrecision b s v' H
    let G := two*shell s
    let A := refinement s p y h G H H S₀ H T
    let S := A*S₀
    let U := A*(S₀*H)
    let a := monus (S*H) U
    let M := two*U
    let Z := turnSample s p y h G H H S₀ H T z
    Γ ⊢[PRAAx] distanceBounded
      (perRootFold (roots (sndT C) q (fstT C) H k) (segment (queryRows H S H) a M)
        (segment (weightRows p y h S H) a M) M)
      (qmul (qnegative Z) (sampledAverage s y h q o)) one (unit v) := by
  let v' := succ v
  let b := pw (y+h) (num 3)+pw y (num 3)
  let s := returnedObservation b y h v'
  let H := closingHeight b s v'
  let T := closingWindingIndex s v'
  let p := closingPrecision b s v' H
  let G := two*shell s
  let A := refinement s p y h G H H S₀ H T
  let S := A*S₀
  let U := A*(S₀*H)
  have time := returned_observation_paid (Γ := Γ) b y h v'
  have geometry := refined_window_geometry s p y h G H H S₀ H T hS₀ (le_refl H)
  have hH : Γ ⊢[PRAAx] le H (H+num 8) := le_add_right H _
  have root := returned_root_window_euler_error_at v' s p y h q o H k S H U hy hh hq ho
    geometry.andE₁ hH geometry.andE₂ successful time.andE₂ ready
  have euler := scheduled_perron_average s y h q o H S₀ H v' z hq ho hy hh hS₀ time.andE₁ (le_refl H)
  have extra := unit_positive (Γ := Γ) v'
  have joined := distance_triangle_same _ _ _ _ _ _ extra root euler
  have twice : Γ ⊢[PRAAx] unit v' ≐ unit v*two := pw_succ two v
  exact distance_radius_mono _ _ _ _ one (unit v) extra (unit_positive v)
    (le_of_eq_add (d := zero)
      ((congrMul (.eqRefl one) twice).eqTrans (by ipra_ring))) joined

/-- Divide the actual returned-root fold by its signed Machin turn
without changing the dyadic tolerance or the sampled average. -/
theorem scheduled_normalized_returned_root_average (v y h q o S₀ k z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (successful : let b := pw (y+h) (num 3)+pw y (num 3)
      let S := entry (block q) o
      let s := returnedObservation b y h (succ v)
      let H := closingHeight b s (succ v)
      Γ ⊢[PRAAx] status (sndT S) q (fstT S) H k ≐ one)
    (ready : let b := pw (y+h) (num 3)+pw y (num 3)
      let s := returnedObservation b y h (succ v)
      let H := closingHeight b s (succ v)
      Γ ⊢[PRAAx] le (comparisonStage (succ (succ (valueClock (succ v) y h H))) q H) (succ k)) :
    let v' := succ v
    let b := pw (y+h) (num 3)+pw y (num 3)
    let C := entry (block q) o
    let s := returnedObservation b y h v'
    let H := closingHeight b s v'
    let T := closingWindingIndex s v'
    let p := closingPrecision b s v' H
    let G := two*shell s
    let A := refinement s p y h G H H S₀ H T
    let S := A*S₀
    let U := A*(S₀*H)
    let a := monus (S*H) U
    let M := two*U
    let t := commonTurnPrecision p y h G H H S₀ H T (dyadic (shell s))
    let R := perRootFold (roots (sndT C) q (fstT C) H k) (segment (queryRows H S H) a M)
      (segment (weightRows p y h S H) a M) M
    Γ ⊢[PRAAx] distanceBounded (normalizeContour t z R) (sampledAverage s y h q o) one (unit v) := by
  let b := pw (y+h) (num 3)+pw y (num 3)
  let s := returnedObservation b y h (succ v)
  have canon : Γ ⊢[PRAAx] canonical (sampledAverage s y h q o) := by
    unfold sampledAverage RetainedPrimeAverageUnsmoothing.smoothed
    exact qadd_canonical _ _
  have near := scheduled_returned_root_average v y h q o S₀ k z hq ho hy hh hS₀ successful ready
  exact normalize_contour_distance _ z _ _ one (unit v) (unit_positive v) canon near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronReturnedAverage
