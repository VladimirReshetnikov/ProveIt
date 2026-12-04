import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterIntegralAnchor

/-! Approximate the original phase by one common finite row at any integral anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonPhase

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode)
open ComplexQuarticVariation (weight weightedPhase)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical ofGaussian_represents represents_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone_represents_scaled)
open GaussianRationalSyntheticDivision (qmul_congr qone qone_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRootAlgebra (equal_of_code)
open NonprincipalHarmonicLogDyadicBound (negative_log_bounded)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterCommonTaylorRow (commonRow weighted_phase_against_common_row_at_radius)
open RawCharacterIntegralAnchor (integral_root_weight)
open RawCharacterRealWeightAgreement (rawClock)
open RawCharacterTaylorLinearFactorialBudget (factorial_guards_of_linear_cutoff)
open RawCharacterWeightedPhaseAgreement (displacement)
open RetainedKernelNumeratorPolynomial (degreeCount mesh phaseClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_exponent_weight (K N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] weight K zero one N ≐ qone := by
  let D := unit K
  let W := rootWeight K zero one N
  have hD := unit_positive (Γ := Γ) K
  have value : Γ ⊢[PRAAx] W ≐ D :=
    (integral_root_weight K zero N hN).eqTrans
      ((congrAp2 quoF (.eqRefl D) (pw_zero N)).eqTrans (LogRefinement.quo_one D))
  have e : Γ ⊢[PRAAx] scale W oneCode ≐ scale D oneCode := by
    ipra_congr (scale (var 0) oneCode : PTm 1) with [value]
  exact canonical_unique _ _ _ D (ofGaussian_canonical _ _ hD) qone_canonical hD
    (represents_congr (.eqRefl _) (equal_of_code e) (.eqRefl _) (ofGaussian_represents _ _ hD))
    (qone_represents_scaled D)

/-- An actual imaginary phase sample uses the common harmonic mesh and
degree on a prescribed bounded disk. The auxiliary real-weight clock
disappears because the exponent of that weight is zero. -/
theorem phase_against_common_anchor (p k N A a b S B V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hB : Γ ⊢[PRAAx] le N (unit B))
    (hk : Γ ⊢[PRAAx] le p k)
    (hz : Γ ⊢[PRAAx] bounded (displacement A zero one a b S) V one) :
    Γ ⊢[PRAAx] distanceBounded (ComplexPhase.sample k N a b S)
      (commonRow (mesh p B V) (degreeCount p B V) N A (displacement A zero one a b S))
      (num 16) (unit p) := by
  let M := degreeCount p B V
  let j := mesh p B V
  let K := rawClock (phaseClock p B V) one
  have fact := factorial_guards_of_linear_cutoff p (B*V) M (le_refl (Γ := Γ) M)
  have logBound (i : PTm n) : Γ ⊢[PRAAx] bounded (negativeLog i N) B one :=
    negative_log_bounded i N B hN hB
  have raw := weighted_phase_against_common_row_at_radius p j M K N A zero one a b S B V hN
    (le_refl one) hS (le_refl K) hz (le_refl j) (logBound _) (logBound j) fact.andE₁ fact.andE₂
  have sample : Γ ⊢[PRAAx] weightedPhase K p zero one a b S N ≐ ComplexPhase.sample p N a b S :=
    (qmul_congr (zero_exponent_weight K N hN) (.eqRefl _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (ComplexPhase.sample_canonical p N a b S)))
  have first := ComplexPhase.later_error p k N a b S hN hk
  have last := distance_congr sample (.eqRefl _) (.eqRefl _) (.eqRefl _) raw
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) first last)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonPhase
