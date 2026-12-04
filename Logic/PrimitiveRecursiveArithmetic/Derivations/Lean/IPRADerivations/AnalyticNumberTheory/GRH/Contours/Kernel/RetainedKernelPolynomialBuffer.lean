import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelGeometricBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelPolynomialComparison

/-! # One exact coefficient buffer for the whole retained kernel -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelPolynomialBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qadd qmul qzero canonical qmul_canonical ofGaussian_canonical)
open GaussianRationalMetric (qsub qnegative qsub_canonical qnegative_canonical)
open GaussianRationalReciprocal (qone reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qone_canonical qzero_add reverse_difference)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalLinearProduct (qadd_zero_right)
open GaussianRationalCoefficientScaling (qmul_add scaled scaled_length evaluation_linearity)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianNameArithmetic (sum_difference)
open GaussianMomentReflection (negative_right_product)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalFiniteGeometric (geometricSum subst_geometricSum)
open GaussianRationalGridCoefficientEquality (difference difference_length difference_evaluation)
open GaussianRationalPolynomialProduct (product product_length product_evaluation)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianCoefficientNameBounds (unit)
open LeanProofs.IPRA.Probability.Variance (ad)
open RetainedHalfPlanePoleDisk (inverseScale scale_positive chart chart_value derivativeSample)
open RetainedKernelDividedDifference (point_plus_one)
open RetainedKernelDenominatorPolynomial (polynomialInverse)
open RetainedKernelNumeratorBuffer (affine affine_length affine_at negative_move)
open RetainedKernelNumeratorPolynomial (mesh degreeCount requiredClock)
open RetainedKernelPolynomialComparison (reciprocalDepth kernelPolynomial kernel_against_polynomial)
open RetainedHorizontalContourKernel (kernel)
open RetainedHorizontalContourGeometry (point)
open RetainedRightContourKernelError (phaseBudget)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def capScale (H : PTm n) : PTm n := inverseScale H (num 4)

private def affineFirst (H : PTm n) : PTm n := affine (qnegative (capScale H)) qone
private def affineSecond (H : PTm n) : PTm n := affine (qnegative (capScale H)) (qsub qone (capScale H))

def reciprocalBuffer (H N h : PTm n) : PTm n :=
  let A := RetainedKernelGeometricBuffer.buffer (affineFirst H) N
  let B := RetainedKernelGeometricBuffer.buffer (affineSecond H) N
  scaled (difference A B N) (qmul (reciprocal (point h one zero zero)) (capScale H))

theorem reciprocal_length (H N h : PTm n) : Γ ⊢[PRAAx] length (reciprocalBuffer H N h) ≐ succ N :=
  (scaled_length _ _).eqTrans (difference_length _ _ _)

private theorem negative_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qnegative a ≐ qnegative b := by
  ipra_congr (qnegative (var 0) : PTm 1) with [h]

private theorem affine_at_chart (H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le (x+S) (H*S)) :
    let z := point x S a b
    Γ ⊢[PRAAx] (evaluate (affineFirst H) z ≐ chart H (num 4) x S a b) ⋏
      (evaluate (affineSecond H) z ≐ chart H (num 4) (x+S) S a b) := by
  let z := point x S a b
  let L := capScale H
  let v := qmul L z
  have hQ : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have he : Γ ⊢[PRAAx] qmul (qnegative L) z ≐ qsub qzero v := by
    have neg : Γ ⊢[PRAAx] qnegative v ≐ qsub qzero v :=
      ((reverse_difference v qzero).eqTrans (negative_congr (qsub_zero_right v (qmul_canonical _ _)))).eqSymm
    exact (negative_move L z).eqTrans ((negative_right_product L z).eqTrans neg)
  have expand (t : PTm n) : Γ ⊢[PRAAx] qadd (qsub qzero v) (qsub qone t) ≐ qsub qone (qadd v t) :=
    (sum_difference qzero v qone t).eqSymm.eqTrans (qsub_congr (qzero_add _ qone_canonical) (.eqRefl _))
  have first := (affine_at (qnegative L) qone z (qnegative_canonical L) qone_canonical).eqTrans
    ((qadd_congr he (qsub_zero_right qone qone_canonical).eqSymm).eqTrans
      ((expand qzero).eqTrans ((qsub_congr (.eqRefl _) (qadd_zero_right _ (qmul_canonical _ _))).eqTrans
        (chart_value H (num 4) x S a b hQ hS (le_trans (le_add_right x S) hx)))))
  have hL : Γ ⊢[PRAAx] canonical L := ofGaussian_canonical _ _ (scale_positive H (num 4) hQ)
  have u : Γ ⊢[PRAAx] qadd v L ≐ qmul L (point (x+S) S a b) :=
    (qadd_congr (.eqRefl _) (qmul_one_right L hL).eqSymm).eqTrans
      ((qmul_add L z qone).eqSymm.eqTrans (qmul_congr (.eqRefl _) (point_plus_one x S a b hS).eqSymm))
  have second := (affine_at (qnegative L) (qsub qone L) z (qnegative_canonical L) (qsub_canonical _ _)).eqTrans
    ((qadd_congr he (.eqRefl _)).eqTrans
      ((expand L).eqTrans ((qsub_congr (.eqRefl _) u).eqTrans (chart_value H (num 4) (x+S) S a b hQ hS hx))))
  exact .andI first second

theorem reciprocal_at (H N h x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le (x+S) (H*S)) :
    Γ ⊢[PRAAx] evaluate (reciprocalBuffer H N h) (point x S a b) ≐ polynomialInverse H N h x S a b := by
  let z := point x S a b
  let A := affineFirst H
  let B := affineSecond H
  let P := RetainedKernelGeometricBuffer.buffer A N
  let Q := RetainedKernelGeometricBuffer.buffer B N
  let s := reciprocal (point h one zero zero)
  let L := capScale H
  let g := geometricSum (chart H (num 4) x S a b) N
  let t := geometricSum (chart H (num 4) (x+S) S a b) N
  have charts := affine_at_chart H x S a b hS hx
  have replace {u v : PTm n} (e : Γ ⊢[PRAAx] u ≐ v) :
      Γ ⊢[PRAAx] geometricSum u N ≐ geometricSum v N := by
    ipra_congr (geometricSum (var 0) (var 1) : PTm 2) with [e,.eqRefl N]
  have E₀ := (RetainedKernelGeometricBuffer.buffer_at A z N (affine_length _ _)).eqTrans (replace charts.andE₁)
  have E₁ := (RetainedKernelGeometricBuffer.buffer_at B z N (affine_length _ _)).eqTrans (replace charts.andE₂)
  have D := (difference_evaluation P Q N z (RetainedKernelGeometricBuffer.buffer_length A N)
    (RetainedKernelGeometricBuffer.buffer_length B N)).eqTrans (qsub_congr E₀ E₁)
  exact (evaluation_linearity (difference P Q N) (qmul s L) z).eqTrans
    ((qmul_congr (.eqRefl _) D).eqTrans
      ((qmul_associative s L (qsub g t)).eqTrans (qmul_congr (.eqRefl _) (multiplication_difference L g t).eqSymm)))

def degree (p B V H : PTm n) : PTm n := pred (degreeCount p B V)+reciprocalDepth p H

def buffer (p B V H y h : PTm n) : PTm n :=
  product (RetainedKernelNumeratorBuffer.buffer (mesh p B V) (degreeCount p B V) y h)
    (reciprocalBuffer H (reciprocalDepth p H) h) (pred (degreeCount p B V)) (reciprocalDepth p H)

theorem buffer_length (p B V H y h : PTm n) :
    Γ ⊢[PRAAx] length (buffer p B V H y h) ≐ succ (degree p B V H) := product_length _ _ _ _

/-- The fixed buffer evaluates to the previously verified shared kernel
polynomial at the physical coordinate of every original query. -/
theorem buffer_at (p B V H y h x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hcap : Γ ⊢[PRAAx] le (x+S) (H*S)) :
    Γ ⊢[PRAAx] evaluate (buffer p B V H y h) (point x S a b) ≐ kernelPolynomial p B V H y h x S a b := by
  let j := mesh p B V
  let M := degreeCount p B V
  let N := reciprocalDepth p H
  let z := point x S a b
  have hM : Γ ⊢[PRAAx] le one M :=
    le_trans (Common.one_le_succ p) (le_add_right (succ p) (num 4*(B*V)))
  exact (product_evaluation _ _ _ _ z (RetainedKernelNumeratorBuffer.buffer_length j M y h)
    (reciprocal_length H N h)).eqTrans
      (qmul_congr (RetainedKernelNumeratorBuffer.buffer_at j M y h z hM) (reciprocal_at H N h x S a b hS hcap))

theorem kernel_against_buffer (p K B V H y h x S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le S (num 4*x))
    (hhi : Γ ⊢[PRAAx] le x (two*S)) (hcap : Γ ⊢[PRAAx] le (x+S) (H*S))
    (him : Γ ⊢[PRAAx] le (ad b a) (H*S)) (hz : Γ ⊢[PRAAx] bounded (point x S a b) V one)
    (hK : Γ ⊢[PRAAx] le (requiredClock p B V S) K) :
    Γ ⊢[PRAAx] distanceBounded (kernel K y h x S a b) (evaluate (buffer p B V H y h) (point x S a b))
      (num 83*phaseBudget y h) (unit p) :=
  distance_congr (.eqRefl _) (buffer_at p B V H y h x S a b hS hcap).eqSymm (.eqRefl _) (.eqRefl _)
    (kernel_against_polynomial p K B V H y h x S a b hy hh hB hS hx hhi hcap him hz hK)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelPolynomialBuffer
