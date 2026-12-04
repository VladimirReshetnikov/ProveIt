import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Kernel.RetainedPerronRightNumeratorWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronRamp

/-! The phase approximation on the selected right edge contributes a
uniform row error in addition to the inverse-square contour contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMixedRowError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFactorBudget (power_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronNumeratorPolynomial (numeratorBuffer)
open RetainedPerronRightNumeratorWindow (rightNumeratorWindow cutoff_window_against_numerator)
open RetainedPrimePowerEulerName (clock)
open RetainedRightContourValueTransfer (weightDenominator)
open RetainedRightPerronRamp (cutoffWindow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseErrorNumerator (s p B M : PTm n) : PTm n :=
  (two*M)*pw B (num 3)*(num 12*unit p+num 352*unit (clock s))

def phaseErrorDenominator (s p h : PTm n) : PTm n :=
  unit (clock s)*unit p*(num 6*h)

theorem phase_error_denominator_positive (s p h : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] le one (phaseErrorDenominator s p h) :=
  positive_product _ _ (positive_product _ _ (unit_positive _) (unit_positive _))
    (positive_product _ _ (Common.one_le_succ (num 5)) hh)

/-- The original three clocks pay for the uniform phase error, with the
same selected height and no factor depending on the mesh refinement. -/
theorem cutoff_window_equal_height_error (s p kB kN B N h S H U G V M : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hUH : Γ ⊢[PRAAx] le U (S*H)) (hUM : Γ ⊢[PRAAx] le U (S*M))
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN)
    (ht : Γ ⊢[PRAAx] le (clock s) kN) (hV : Γ ⊢[PRAAx] le (H+two) V) :
    let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow kB s B h S H U N) (rightNumeratorWindow C h S H U)
      (phaseErrorNumerator s p B M) (phaseErrorDenominator s p h) := by
  let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
  let x := cutoffWindow kB s B h S H U N
  let y := rightNumeratorWindow C h S H U
  let P := pw N two
  let B₃ := pw B (num 3)
  let v := unit (clock s)
  let w := unit p
  let J := (num 9*P+num 3)*w+num 352*v
  let K := num 12*w+num 352*v
  let A := (two*U)*B₃*J
  let E := phaseErrorNumerator s p B M
  let D := phaseErrorDenominator s p h
  let R := S*P
  have hP : Γ ⊢[PRAAx] le one P := power_positive N two hN
  have hD := phase_error_denominator_positive s p h hh
  have hR := positive_product _ _ hS hP
  have first : Γ ⊢[PRAAx] le (num 9*P+num 3) (num 12*P) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (add_le_add_left (num 9*P)
        (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 3) hP)))
  have second : Γ ⊢[PRAAx] le (num 352*v) ((num 352*v)*P) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 352*v) hP)
  have cap : Γ ⊢[PRAAx] le J (K*P) :=
    le_congr (.eqRefl _) (by dsimp only [K]; ipra_ring)
      (add_le_add₂ (mul_le_mul_right w first) second)
  have capA : Γ ⊢[PRAAx] le A (E*R) :=
    le_trans (mul_le_mul_left ((two*U)*B₃) cap)
      (le_congr (by ipra_ring) (by dsimp only [E,R,phaseErrorNumerator,K]; ipra_ring)
        (mul_le_mul_right (two*B₃*(K*P)) hUM))
  have raw := cutoff_window_against_numerator s p kB kN B N h S H U G V
    hB hN hh hS hUH hBG hNG hpB hpN ht hV
  have same : Γ ⊢[PRAAx] distanceBounded x y A (D*R) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (by dsimp only [D,R,phaseErrorDenominator,weightDenominator]; ipra_ring) raw
  exact distance_radius_mono x y A (D*R) E D (positive_product _ _ hD hR) hD
    (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right D capA)) same

/-- Combine the selected right-edge phase error with the already split
closure errors. Only the outer-side term retains the inverse square. -/
theorem cutoff_window_from_split_numerator
    (s p kB kN B N h S H U G V M Y A D E F : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hUH : Γ ⊢[PRAAx] le U (S*H)) (hUM : Γ ⊢[PRAAx] le U (S*M))
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hpB : Γ ⊢[PRAAx] le p kB) (hpN : Γ ⊢[PRAAx] le p kN)
    (ht : Γ ⊢[PRAAx] le (clock s) kN) (hV : Γ ⊢[PRAAx] le (H+two) V)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (wind : let R := D*(N*N)
      let C := numeratorBuffer (mesh p G V) (degreeCount p G V) B N
      Γ ⊢[PRAAx] distanceBounded (rightNumeratorWindow C h S H U) Y (A*F+E*R) (R*F)) :
    let R := D*(N*N)
    let L := phaseErrorDenominator s p h
    let Q := phaseErrorNumerator s p B M
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow kB s B h S H U N) Y
      (A*(F*L)+(E*L+Q*F)*R) (R*(F*L)) := by
  have phase := cutoff_window_equal_height_error s p kB kN B N h S H U G V M
    hB hN hh hS hUH hUM hBG hNG hpB hpN ht hV
  have hL := phase_error_denominator_positive s p h hh
  have hR := positive_product _ _ hD (positive_product _ _ hN hN)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (distance_triangle _ _ _ _ _ _ _ hL (positive_product _ _ hR hF) phase wind)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronMixedRowError
