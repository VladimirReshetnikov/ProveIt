import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelDenominatorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPowerMesh

/-! # Uniform finite polynomial approximation of the original kernel -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelPolynomialComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qmul qzero qmul_canonical)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal reciprocal_canonical bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianNameArithmetic (product_distance)
open RetainedHalfPlanePoleDisk (contractionNumerator contraction_num_positive)
open RetainedHorizontalContourGeometry (point kernelDenominator)
open RetainedHorizontalContourKernel (kernel)
open RetainedRealKernelPrecision (kernel_inverse_bound)
open RetainedRightContourKernelError (phaseBudget)
open RetainedLeftContourPowerMesh (kernel_numerator_bound)
open RetainedKernelDividedDifference (numerator)
open RetainedKernelDenominatorPolynomial (polynomialInverse inverse_against_polynomial)
open RetainedKernelNumeratorPolynomial
  (polynomialNumerator numerator_against_polynomial mesh degreeCount requiredClock)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reciprocalDepth (p H : PTm n) : PTm n :=
  num 8*contractionNumerator H (num 4)*unit p

def kernelPolynomial (p B V H y h x S a b : PTm n) : PTm n :=
  qmul (polynomialNumerator (mesh p B V) (degreeCount p B V) y h (point x S a b))
    (polynomialInverse H (reciprocalDepth p H) h x S a b)

theorem inverse_error_paid (p H h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (num 4*x)) (hcap : Γ ⊢[PRAAx] le (x+S) (H*S))
    (him : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal (kernelDenominator h x S a b))
      (polynomialInverse H (reciprocalDepth p H) h x S a b) one (unit p) := by
  let T := contractionNumerator H (num 4)
  let N := reciprocalDepth p H
  have ht : Γ ⊢[PRAAx] le one T := contraction_num_positive H (num 4) (Common.one_le_succ (num 3))
  have hd : Γ ⊢[PRAAx] le one (T+N) := le_trans ht (le_add_right _ _)
  exact distance_radius_mono _ _ _ _ _ _ hd (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (le_add_left N T))
    (inverse_against_polynomial H N h x S a b hh hS hx hcap him)

private theorem polynomial_inverse_bounded (p H h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hx : Γ ⊢[PRAAx] le S (num 4*x)) (hcap : Γ ⊢[PRAAx] le (x+S) (H*S))
    (him : Γ ⊢[PRAAx] le (ad b a) (H*S)) :
    Γ ⊢[PRAAx] bounded (polynomialInverse H (reciprocalDepth p H) h x S a b) (num 5) one := by
  let u := reciprocal (kernelDenominator h x S a b)
  let v := polynomialInverse H (reciprocalDepth p H) h x S a b
  let D := unit p
  have hD : Γ ⊢[PRAAx] le one D := unit_positive p
  have native := kernel_inverse_bound h x S a b hh hS hx
  have low : Γ ⊢[PRAAx] distanceBounded u qzero (num 4*D) D :=
    bound_congr (qsub_zero_right u (reciprocal_canonical _)).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (le_refl one) hD
        (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl _)) native)
  have diff := distance_symmetric _ _ _ _ hD (inverse_error_paid p H h x S a b hh hS hx hcap him)
  have sum := distance_triangle_same v u qzero one (num 4*D) D hD diff low
  have paid : Γ ⊢[PRAAx] le ((one+num 4*D)*one) (num 5*D) :=
    le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right (num 4*D) hD)
  exact bound_congr (qsub_zero_right v (qmul_canonical _ _)) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hD (le_refl _) paid sum)

/-- A fixed finite polynomial agrees with the actual retained kernel
samples on the selected strip, with a mesh-independent uniform error. -/
theorem kernel_against_polynomial (p K B V H y h x S a b : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le S (num 4*x))
    (hhi : Γ ⊢[PRAAx] le x (two*S)) (hcap : Γ ⊢[PRAAx] le (x+S) (H*S))
    (him : Γ ⊢[PRAAx] le (ad b a) (H*S)) (hz : Γ ⊢[PRAAx] bounded (point x S a b) V one)
    (hK : Γ ⊢[PRAAx] le (requiredClock p B V S) K) :
    Γ ⊢[PRAAx] distanceBounded (kernel K y h x S a b) (kernelPolynomial p B V H y h x S a b)
      (num 83*phaseBudget y h) (unit p) := by
  let u := reciprocal (kernelDenominator h x S a b)
  let v := polynomialInverse H (reciprocalDepth p H) h x S a b
  let A := numerator K y h x S a b
  let F := polynomialNumerator (mesh p B V) (degreeCount p B V) y h (point x S a b)
  have inv := inverse_error_paid p H h x S a b hh hS hx hcap him
  have pInv := polynomial_inverse_bounded p H h x S a b hh hS hx hcap him
  have pNum := numerator_against_polynomial p K y h x S a b B V hy hB hS hhi hz hK
  have orig : Γ ⊢[PRAAx] bounded A (num 3*phaseBudget y h) one :=
    kernel_numerator_bound K y h x S a b hy hS
  exact distance_congr (qmul_commutative u A) (qmul_commutative v F)
    (by ipra_ring) (.eqRefl _)
    (product_distance u v A F one (num 16*phaseBudget y h) (unit p)
      (num 3*phaseBudget y h) (num 5) (unit_positive p) inv pNum orig pInv)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelPolynomialComparison
