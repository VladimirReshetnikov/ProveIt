import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightShortCutoffAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedRawPrefixEulerComparison

/-! The actual strided right-edge ordinate quotient compared to the
signed Euler product at the same short cutoff and generated clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightStridedEulerComparison

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open RawCharacterPrunedSampling (shortCutoff inputPrecision stridedComparisonCost)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)
open RetainedEulerRectangularComparison (originalProduct)
open RetainedEulerSummedConvolution (rowBudget)
open RetainedRawPrefixEulerComparison (raw_prefix_against_euler_product)
open RetainedRightOrdinateDifference (inverseOrdinateStep)
open RetainedRightShortCutoffAlignment (shortSide short_square_bound)
open RetainedRightStridedPrefixDifference (rawVertex prefixVertex raw_difference_at_short_prefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem prefix_index_congr (q o c K p S H j X Y : PTm n)
    (e : Γ ⊢[PRAAx] X ≐ Y) :
    Γ ⊢[PRAAx] prefixVertex X q o c K p S H j ≐ prefixVertex Y q o c K p S H j :=
  GaussianRationalFiniteSum.sum_index_congr CorrectedCharacterWeightedTail.body e (.eqRefl _)

/-- At the original adjacent right vertices, compare the raw strided
quotient with the negative ordinary Euler product. The input guard
uses the original short cutoff; its positive successor representation
is used by the finite derivative comparison. -/
theorem raw_strided_against_euler_product (u t q o c p S H j : PTm n)
    (src : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q o c p S)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hut : Γ ⊢[PRAAx] le u t) (hStart : Γ ⊢[PRAAx] le H (shortCutoff q (num 16*t)))
    (hp : Γ ⊢[PRAAx] le (inputPrecision u (shortCutoff q (num 16*t))) p)
    (hBD : Γ ⊢[PRAAx] le (binaryLength (shortCutoff q (num 16*t))) S) :
    let M := shortCutoff q (num 16*t)
    let X := succ (pred M)
    let K := cutoffClock X (inputPrecision u M) p j (S*H) S
    let Y := shortSide t
    let B := binaryLength X
    let U := unit p
    let E := S*U
    let W := num 256*Y*(U*U)
    let A := num 32*(B*B)*U+(num 32*S+num 4*(B+num 6))*S
    let C := num 867*B*(U*U)+(X*rowBudget X B p p)*(num 256*Y)
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep S)
        (qsub (rawVertex u q o S H (succ j)) (rawVertex u q o S H j)))
      (qnegative (originalProduct q o c p K p j (S*H) S X))
      (((two*S)*stridedComparisonCost q H (num 16))*(E*W)+(A*W+C*E)*unit u) (unit u*(E*W)) := by
  let M := shortCutoff q (num 16*t)
  let r := pred M
  let X := succ r
  let K := cutoffClock X (inputPrecision u M) p j (S*H) S
  let Y := shortSide t
  let U := unit p
  let E := S*U
  let W := num 256*Y*(U*U)
  have hS := src.andE₂.andE₂.andE₂.andE₂
  have hY := unit_positive (Γ := Γ) (num 16*t)
  have yy := short_square_bound q t src.andE₁
  have hM := le_trans (positive_product Y Y hY hY) yy
  have len : Γ ⊢[PRAAx] M ≐ X := Common.pos_of_one_le hM
  have bins : Γ ⊢[PRAAx] binaryLength M ≐ binaryLength X := by
    ipra_congr (binaryLength (var 0) : PTm 1) with [len] using [subst_binaryLength]
  have lower : Γ ⊢[PRAAx] le (binaryLength X) S := le_congr bins (.eqRefl _) hBD
  have hYX : Γ ⊢[PRAAx] le (Y*Y) X := le_congr (.eqRefl _) len yy
  have approx := raw_difference_at_short_prefix u t q o c K p S H j src.andE₁ src.andE₂.andE₁ hS hj
    hut hStart (le_trans (add_le_add_right (num 526) hp) hc)
    (clock_accepts_floor X (inputPrecision u M) p j (S*H) S) hp
  have before := distance_congr (.eqRefl _)
    (qmul_congr (.eqRefl _) (qsub_congr
      (prefix_index_congr q o c K p S H (succ j) M X len)
      (prefix_index_congr q o c K p S H j M X len))) (.eqRefl _) (.eqRefl _) approx
  have after := raw_prefix_against_euler_product q o c p (inputPrecision u M) S j (S*H) S r Y
    src hc hS lower hY hYX
  have hU := unit_positive (Γ := Γ) p
  have hEW : Γ ⊢[PRAAx] le one (E*W) :=
    positive_product _ _ (positive_product _ _ hS hU)
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 255)) hY) (positive_product _ _ hU hU))
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ (unit_positive u) hEW before after

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightStridedEulerComparison
