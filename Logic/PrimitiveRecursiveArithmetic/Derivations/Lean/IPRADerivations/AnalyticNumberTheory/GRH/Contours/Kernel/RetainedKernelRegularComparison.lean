import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedGaussianResidual

/-! # Quantitative comparison of the actual kernel's regular quotient -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelRegularComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal normNumerator)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalLowerBounds (lower lower_congr norm_positive inverse_bound)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale)
open GaussianNameArithmetic (sum_distance)
open RetainedHorizontalContourGeometry (point)
open RetainedHorizontalContourKernel (kernel)
open RetainedRealKernelPrecision (kernel_denominator_real_lower)
open RetainedKernelDividedDifference (numerator denominator slope denominator_at sampled_divided_difference)
open RetainedKernelNumeratorExponential (pairClock numeratorCost numeratorTarget
  numerator_against_factored numerator_division_error)
open RetainedSignedGaussianResidual (integerCap integer_cap_bounded)
open RawCharacterRealWeightAgreement (rawClock)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (h z w : PTm n) : PTm n :=
  qnegative (qmul (qmul (reciprocal (denominator h z)) (slope h z w)) (reciprocal (denominator h w)))

/-- The term to approximate by a finite polynomial. Its denominator
slope contribution has no reciprocal query-to-root distance. -/
def regularTarget (p y h x S a b X T A B : PTm n) : PTm n :=
  let z := point x S a b
  let w := point X T A B
  let u := numeratorTarget p y h x S a b
  let v := numeratorTarget p y h X T A B
  qadd (qmul (qmul (qsub u v) (reciprocal (qsub z w))) (reciprocal (denominator h z)))
    (qmul v (correction h z w))

def regularCost (y h x S a b X T A B M E : PTm n) : PTm n :=
  let z := point x S a b
  let w := point X T A B
  let cz := numeratorCost y h x S a b
  let cw := numeratorCost y h X T A B
  num 4*(E*(cz+cw))+(integerCap (correction h z w)*cw)*M

theorem denominator_lower (h x S a b : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le S (num 4*x)) :
    Γ ⊢[PRAAx] lower (denominator h (point x S a b)) one (num 4) :=
  lower_congr (denominator_at h x S a b hS) (.eqRefl _) (.eqRefl _)
    (kernel_denominator_real_lower h x S a b hh hS hx)

/-- Compare the two original kernel samples at one actual clock with the
regular expression in the named exponential samples. The second term
has an explicit budget independent of the reciprocal root gap. -/
theorem regular_comparison (p y h x S a b X T A B M E : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hx : Γ ⊢[PRAAx] le S (num 4*x)) (hX : Γ ⊢[PRAAx] le T (num 4*X))
    (hM : Γ ⊢[PRAAx] le one M) (hE : Γ ⊢[PRAAx] le one E)
    (gap : Γ ⊢[PRAAx] lower (qsub (point x S a b) (point X T A B)) M E) :
    let K := pairClock p S T
    let g := reciprocal (qsub (point x S a b) (point X T A B))
    Γ ⊢[PRAAx] distanceBounded (qmul (qsub (kernel K y h x S a b) (kernel K y h X T A B)) g)
      (regularTarget p y h x S a b X T A B) (regularCost y h x S a b X T A B M E) (M*unit p) := by
  let K := pairClock p S T
  let z := point x S a b
  let w := point X T A B
  let g := reciprocal (qsub z w)
  let D := denominator h z
  let I := reciprocal D
  let C := correction h z w
  let v := numerator K y h X T A B
  let v' := numeratorTarget p y h X T A B
  let cz := numeratorCost y h x S a b
  let cw := numeratorCost y h X T A B
  let e := E*(cz+cw)
  have four : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have ld := denominator_lower h x S a b hh hS hx
  have lw := denominator_lower h X T A B hh hT hX
  have hI := inverse_bound D one (num 4) (le_refl _) four ld
  have nd := norm_positive D one (num 4) (le_refl _) four ld
  have nw := norm_positive (denominator h w) one (num 4) (le_refl _) four lw
  have hR := positive_product _ _ hM (unit_positive p)
  have nerr := numerator_division_error p y h x S a b X T A B M E hy hS hT hM hE gap
  let a₀ := qmul (qsub (numerator K y h x S a b) v) g
  let a₁ := qmul (qsub (numeratorTarget p y h x S a b) v') g
  have da : Γ ⊢[PRAAx] distanceBounded (qmul a₀ I) (qmul a₁ I) (num 4*e) (M*unit p) :=
    distance_congr (qmul_commutative I a₀) (qmul_commutative I a₁) (.eqRefl _) (.eqRefl _)
      (distance_mul_left_one hR hI nerr)
  have retime : Γ ⊢[PRAAx] le (rawClock p T) K :=
    le_trans (le_add_left _ _) (le_add_left _ _)
  have nv := numerator_against_factored p K y h X T A B hy hT (le_add_right _ _) retime
  have db : Γ ⊢[PRAAx] distanceBounded (qmul v C) (qmul v' C) ((integerCap C*cw)*M) (M*unit p) :=
    distance_congr (qmul_commutative C v) (qmul_commutative C v') (.eqRefl _) (mul_comm _ _)
      (distance_radius_scale (unit_positive p) hM (distance_mul_left_one (unit_positive p) (integer_cap_bounded C) nv))
  have total := sum_distance _ _ _ _ _ _ _ hR da db
  exact distance_congr (sampled_divided_difference K y h x S a b X T A B M E hS hT hM hE nd nw gap).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelRegularComparison
