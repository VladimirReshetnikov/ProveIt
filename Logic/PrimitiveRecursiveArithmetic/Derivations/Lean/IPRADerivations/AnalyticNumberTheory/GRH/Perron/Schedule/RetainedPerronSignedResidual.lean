import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedScheduledContourResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerFold

/-! The selected nonprincipal contour residual with its finite Perron right side. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronSignedResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CharacterMachinPhaseAlgebra (twiceImaginary)
open CharacterPiObservation (piSample)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (sum_distance)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product qadd qmul qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightPerronSeparation (euler_window_prime_power_fold primePowerPerronFold)
open RetainedRightReturnedEulerFold (returned_euler_window_error)
open RetainedRightReturnedEulerQuotient (comparisonStage original_split_floor)
open RetainedRightScheduledEulerQuotient (observationPrecision)
open RetainedRootPhaseSchedule (clock)
open RetainedScheduledContourResidual (precisionDenominator scheduled_residual_of_three_guards)
open RetainedScheduledOccurrenceContour (kernelPrecision sampleClock scaleFactor scale_factor_positive)
open RetainedSelectedSignedContour (horizontalSample)
open RetainedSignedGaussianResidual (residues)
open RetainedUniformRootPhaseCaps (capOfRoots)
open RetainedVerticalContourClearance (realGuard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original signed residual with the right side evaluated as a finite Perron fold. -/
def value (r p s y h q o J k H S L U : PTm n) : PTm n :=
  let bottom := horizontalSample p y h q o J k S L zero U
  let top := horizontalSample p y h q o J k S L U zero
  let right := primePowerPerronFold p s y h q o S H U
  let left := RetainedLeftContourFold.quotientSample p y h q o J k S L U
  qsub (qsub (qadd (qsub bottom top) right) left)
    (qmul (residues p y h q o J k S L U) (qmul twiceImaginary (piSample r)))

private theorem replace_right_side (r v p y h q o J k H S L U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let O := entry (block q) o
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one)
    (hk : Γ ⊢[PRAAx] le (comparisonStage (valueClock v y h H) q J) (succ k)) :
    let s := observationPrecision (succ (valueClock v y h H)) q J
    Γ ⊢[PRAAx] distanceBounded (RetainedSignedGaussianResidual.value r p y h q o J k H S L U)
      (value r p s y h q o J k H S L U) one (unit v) := by
  intro s
  let D := unit v
  let start := qsub (horizontalSample p y h q o J k S L zero U) (horizontalSample p y h q o J k S L U zero)
  let left := RetainedLeftContourFold.quotientSample p y h q o J k S L U
  let corrected := qmul (residues p y h q o J k S L U) (qmul twiceImaginary (piSample r))
  have hD := unit_positive (Γ := Γ) v
  have right := distance_congr (.eqRefl _) (euler_window_prime_power_fold p s y h q o S H U hU)
    (.eqRefl _) (.eqRefl _) (returned_euler_window_error v p y h q o J k S H U hy hh hq ho hS hH hU hs hk)
  have join := sum_distance _ _ _ _ _ _ _ hD (distance_refl_zero start D hD) right
  have dropLeft := difference_distance _ _ _ _ _ _ _ hD join (distance_refl_zero left D hD)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ hD dropLeft (distance_refl_zero corrected D hD))

/-- Put the finite Perron right side into the actual scheduled residual at its
original refined mesh and phase clock. The split stage only pays the desired
right-side error and the coefficient budget. -/
theorem scheduled_perron_residual_of_three_guards (y h q o J k H S L U E D z : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hs : let O := entry (block q) o
      Γ ⊢[PRAAx] status (sndT O) q (fstT O) J k ≐ one)
    (hk : Γ ⊢[PRAAx] le (comparisonStage (valueClock (binaryLength (two*D)) y h H) q J) (succ k)) :
    let O := entry (block q) o
    let R := roots (sndT O) q (fstT O) J k
    let B := binaryLength (y+h)
    let C := capOfRoots y h J S U R
    let V := precisionDenominator R (two*D)
    let W := E+commonDenominator R
    let p := kernelPrecision C y h W H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    let s := observationPrecision (succ (valueClock (binaryLength (two*D)) y h H)) q J
    (Γ ⊢[PRAAx] heightGuard R S zero U one E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero one E) →
    (Γ ⊢[PRAAx] realGuard R J L S one E) →
    (Γ ⊢[PRAAx] distanceBounded (value (clock C V+num 3) K s y h q o J k H (A*S) (A*L) (A*U))
      qzero one D) := by
  intro O R B C V W p A K s hb ht hl
  let D₂ := two*D
  let v := binaryLength D₂
  have hD₂ := positive_product two D Common.one_le_two hD
  have stage := original_split_floor (valueClock v y h H) q J k hk
  have actual := scheduled_residual_of_three_guards y h q o J k H S L U E D₂ z
    hy hh hq ho hJ stage hS hL hlo hU hE hD₂ hs hb ht hl
  have hA : Γ ⊢[PRAAx] le one A := scale_factor_positive C p B H J y h V R
  have refinedHeight : Γ ⊢[PRAAx] le (A*U) ((A*S)*H) :=
    le_congr (.eqRefl _) (mul_assoc A S H).eqSymm (mul_le_mul_left A hU)
  have near := replace_right_side (clock C V+num 3) v K y h q o J k H (A*S) (A*L) (A*U)
    hy hh hq ho (positive_product A S hA hS) hJ refinedHeight hs hk
  have pay := (binary_length_correct (Γ := Γ) D₂).andE₁
  have reversed := distance_radius_mono_den hD₂ pay
    (distance_symmetric _ _ _ _ (unit_positive v) near)
  exact distance_radius_mono _ _ _ _ _ _ hD₂ hD (le_of_eq_add (d := zero) (by ipra_ring))
    (distance_triangle_same _ _ _ _ _ _ hD₂ reversed actual)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronSignedResidual
