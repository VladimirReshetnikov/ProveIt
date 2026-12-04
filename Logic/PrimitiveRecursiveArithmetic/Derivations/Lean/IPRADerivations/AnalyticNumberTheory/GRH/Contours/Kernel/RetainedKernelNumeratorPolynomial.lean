import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCommonTaylorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterTaylorLinearFactorialBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound

/-! # One finite polynomial for the literal smoothing-kernel numerator -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelNumeratorPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianNamedDifference (difference_distance)
open ComplexQuarticVariation (weightedPhase weight weight_bound)
open RawCharacterCommonTaylorRow (commonRow meshPrecisionAtRadius observationClockAtRadius
  weighted_phase_against_common_row_at_radius)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterTaylorMeshRetiming (actualRowMesh)
open RawCharacterWeightedPhaseAgreement (displacement)
open RawCharacterTaylorLinearFactorialBudget (factorial_guards_of_linear_cutoff)
open NonprincipalHarmonicLogDyadicBound (negative_log_bounded)
open QuarticTaylorCoefficientProgram (negativeLog)
open RetainedHorizontalContourGeometry (point)
open RetainedHorizontalContourKernel (powerSample)
open RetainedKernelDividedDifference (numerator)
open RetainedKernelNumeratorExponential (affine_displacement)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def degreeCount (p B V : PTm n) : PTm n := succ p+num 4*(B*V)

def mesh (p B V : PTm n) : PTm n := meshPrecisionAtRadius p B V

def phaseClock (p B V : PTm n) : PTm n :=
  observationClockAtRadius p B V (degreeCount p B V)

def requiredClock (p B V S : PTm n) : PTm n := p+rawClock (phaseClock p B V) S

def polynomialPower (j M N z : PTm n) : PTm n :=
  natScale (pw N (num 3)) (commonRow j M N two (qnegative z))

def polynomialNumerator (j M y h z : PTm n) : PTm n :=
  qsub (polynomialPower j M (y+h) z) (polynomialPower j M y z)

/-- The chosen finite exponential polynomial uses the same harmonic
mesh and degree for every query in a prescribed radius. Only the
required clock for the original kernel sample depends on its denominator. -/
theorem power_against_polynomial (p K N x S a b B V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le N (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hz : Γ ⊢[PRAAx] bounded (point x S a b) V one)
    (hK : Γ ⊢[PRAAx] le (requiredClock p B V S) K) :
    Γ ⊢[PRAAx] distanceBounded (powerSample K N x S a b)
      (polynomialPower (mesh p B V) (degreeCount p B V) N (point x S a b))
      (pw N (num 3)*num 16) (unit p) := by
  let A := pw N (num 3)
  let j := mesh p B V
  let M := degreeCount p B V
  let t := phaseClock p B V
  let u := monus (two*S) x
  let z := point x S a b
  let W := weight K u S N
  let exp := commonRow j M N two (qnegative z)
  have hp : Γ ⊢[PRAAx] le p K := le_trans (le_add_right _ _) hK
  have ht : Γ ⊢[PRAAx] le (rawClock t S) K := le_trans (le_add_left _ _) hK
  have hW : Γ ⊢[PRAAx] bounded W one one :=
    bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K u S N))
      (weight_bound K u S N)
  have delay : Γ ⊢[PRAAx] distanceBounded (weightedPhase K K u S b a S N) (weightedPhase K p u S b a S N)
      one (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul one) (.eqRefl _)
      (distance_mul_left_one (unit_positive p) hW (ComplexPhase.later_error p K N b a S hN hp))
  have eq := affine_displacement x S a b hS hx
  have neg := bounded_negative z V one (le_refl one) hz
  have displace := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) neg
  have guard := factorial_guards_of_linear_cutoff p (B*V) M (le_refl (Γ := Γ) M)
  have l (k : PTm n) : Γ ⊢[PRAAx] bounded (negativeLog k N) B one :=
    negative_log_bounded k N B hN hB
  have D := weighted_phase_against_common_row_at_radius p j M K N two u S b a S B V hN hS hS
    ht displace (le_refl _) (l (actualRowMesh t N two (displacement two u S b a S))) (l j) guard.andE₁ guard.andE₂
  have target : Γ ⊢[PRAAx] commonRow j M N two (displacement two u S b a S) ≐ exp := by
    exact GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _)
      (GaussianRationalFiniteSum.sum_index_congr GaussianRationalPolynomialExponential.scalarBody (.eqRefl M)
        (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl (negativeLog j N)) eq))
  have both := distance_triangle_same _ _ _ _ _ _ (unit_positive p) delay
    (distance_congr (.eqRefl _) target (.eqRefl _) (.eqRefl _) D)
  exact distance_congr (natScale_as_product A _).eqSymm (natScale_as_product A _).eqSymm (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) (natural_point_bound A) both)

theorem numerator_against_polynomial (p K y h x S a b B V : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hx : Γ ⊢[PRAAx] le x (two*S))
    (hz : Γ ⊢[PRAAx] bounded (point x S a b) V one)
    (hK : Γ ⊢[PRAAx] le (requiredClock p B V S) K) :
    Γ ⊢[PRAAx] distanceBounded (numerator K y h x S a b)
      (polynomialNumerator (mesh p B V) (degreeCount p B V) y h (point x S a b))
      (num 16*(pw (y+h) (num 3)+pw y (num 3))) (unit p) := by
  let j := mesh p B V
  let M := degreeCount p B V
  let z := point x S a b
  have a₀ := power_against_polynomial p K (y+h) x S a b B V (le_trans hy (le_add_right y h)) hB hS hx hz hK
  have b₀ := power_against_polynomial p K y x S a b B V hy (le_trans (le_add_right y h) hB) hS hx hz hK
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (difference_distance (powerSample K (y+h) x S a b) (polynomialPower j M (y+h) z)
      (powerSample K y x S a b) (polynomialPower j M y z) _ _ _ (unit_positive p) a₀ b₀)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedKernelNumeratorPolynomial
