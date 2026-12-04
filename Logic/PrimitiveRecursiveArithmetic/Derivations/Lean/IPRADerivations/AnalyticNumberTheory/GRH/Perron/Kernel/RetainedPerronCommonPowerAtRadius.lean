import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedKernelNumeratorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterCommonTaylorRow
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterHarmonicExponentialReading

/-! Compare a common finite power with the exact value of its original name. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonPowerAtRadius

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_diagonal_at point_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono_den
  distance_two_errors)
open GaussianRationalFiniteSum (sum_canonical sum_index_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalPolynomialExponential (scalarBody)
open GaussianDominantPairAlgebra (radius_congr radius_one)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalHorner (canonical qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero)
open NonprincipalHarmonicLogDyadicBound (negative_log_bounded)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterCommonTaylorRow (commonRow actual_row_against_common_at_radius)
open RawCharacterHarmonicExponentialReading (anchor_sample_at)
open RawCharacterNamedAnchorExponential (nameF data inversePower name_regular anchor_factorization)
open RawCharacterTaylorLinearFactorialBudget (factorial_guards_of_linear_cutoff)
open RetainedKernelNumeratorPolynomial (mesh degreeCount phaseClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem common_row_argument_congr (j M N A : PTm n) {z w : PTm n} (e : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] commonRow j M N A z ≐ commonRow j M N A w :=
  qmul_congr (.eqRefl _) (sum_index_congr scalarBody (.eqRefl M) (qmul_congr (.eqRefl _) e))

/-- Separate the exact anchor value from the common finite exponential. -/
theorem common_row_factored (j M N A z : PTm n) :
    Γ ⊢[PRAAx] commonRow j M N A z ≐ qmul (inversePower A N) (commonRow j M N zero z) := by
  let f := scalarPrefix (RawCharacterTaylorMeshRetiming.rowInput j N z) M
  have i : Γ ⊢[PRAAx] inversePower zero N ≐ qone :=
    (radius_congr (.eqRefl one) (pw_zero N)).eqTrans radius_one
  have can : Γ ⊢[PRAAx] canonical f := sum_canonical _ _ _
  exact qmul_congr (.eqRefl _) ((qmul_congr i (.eqRefl f)).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_one_right f can))).eqSymm

private theorem phase_clock_later (p G V : PTm n) : Γ ⊢[PRAAx] le p (phaseClock p G V) :=
  le_trans (le_add_right p _) (le_add_right (mesh p G V) (degreeCount p G V))

private theorem common_power_against_matching_sample (p N A z G V : PTm n) (f : PR 2) (x : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (unit G))
    (cz : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded (qsub z (naturalPoint A)) V one)
    (hc : Γ ⊢[PRAAx] crossEquivalent nameF f (data N z) x) :
    Γ ⊢[PRAAx] distanceBounded (commonRow (mesh p G V) (degreeCount p G V) N A
      (qsub z (naturalPoint A))) (ap2 f (phaseClock p G V) x) (num 4) (unit p) := by
  let s := phaseClock p G V
  let j := mesh p G V
  let M := degreeCount p G V
  let d := qsub z (naturalPoint A)
  have logBound (k : PTm n) : Γ ⊢[PRAAx] bounded (negativeLog k N) G one :=
    negative_log_bounded k N G hN hG
  have guards := factorial_guards_of_linear_cutoff p (G*V) M (le_refl (Γ := Γ) M)
  have tail := actual_row_against_common_at_radius p j M N A d G V
    hN hz (le_refl j) (logBound _) (logBound j) guards.andE₁ guards.andE₂
  have factor := anchor_factorization N A z hN cz
  have paired : Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF nameF) f
      (multiplyData constantF nameF (inversePower A N) (data N d)) x :=
    cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ factor) hc
  have near := distance_congr (anchor_sample_at s N A d) (.eqRefl _)
    (.eqRefl _) (.eqRefl _) (cross_diagonal_at s paired)
  have scaled := distance_radius_mono_den (unit_positive p)
    (GaussianExponentialReference.unit_monotone (phase_clock_later p G V)) near
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p)
      (distance_symmetric _ _ _ _ (unit_positive p) tail) scaled)

/-- The original named power's exact value also approximates the finite
row at the same disk radius, harmonic mesh and degree as the Perron numerator. -/
theorem common_power_against_constant (p N A z G V v : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (unit G))
    (cz : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded (qsub z (naturalPoint A)) V one)
    (hc : Γ ⊢[PRAAx] crossEquivalent nameF constantF (data N z) v) :
    Γ ⊢[PRAAx] distanceBounded (commonRow (mesh p G V) (degreeCount p G V) N A
      (qsub z (naturalPoint A))) v (num 4) (unit p) :=
  distance_congr (.eqRefl _) (constant_at (phaseClock p G V) v) (.eqRefl _) (.eqRefl _)
    (common_power_against_matching_sample p N A z G V constantF v hN hG cz hz hc)

/-- Compare with the original observation at an independently supplied
clock, before normalizing a product of the two power names. -/
theorem common_power_against_sample (p N A z G V k : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (unit G))
    (cz : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded (qsub z (naturalPoint A)) V one)
    (hk : Γ ⊢[PRAAx] le p k) :
    Γ ⊢[PRAAx] distanceBounded (commonRow (mesh p G V) (degreeCount p G V) N A
      (qsub z (naturalPoint A))) (ap2 nameF k (data N z)) (num 6) (unit p) := by
  let s := phaseClock p G V
  have reg := name_regular N z hN
  have first := common_power_against_matching_sample p N A z G V nameF (data N z) hN hG cz hz
    (cross_refl _ _ reg)
  have near := distance_two_errors _ _ (unit s) (unit k) (unit p) (unit_positive s)
    (unit_positive k) (unit_positive p)
    (GaussianExponentialReference.unit_monotone (phase_clock_later p G V))
    (GaussianExponentialReference.unit_monotone hk) (point_at nameF (data N z) s k reg)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) first near)

theorem common_unit_power_against_sample (p N z G V k : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (unit G))
    (cz : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z V one)
    (hk : Γ ⊢[PRAAx] le p k) :
    Γ ⊢[PRAAx] distanceBounded (commonRow (mesh p G V) (degreeCount p G V) N zero z)
      (ap2 nameF k (data N z)) (num 6) (unit p) := by
  have e : Γ ⊢[PRAAx] qsub z (naturalPoint zero) ≐ z :=
    (qsub_congr (.eqRefl z) natural_point_zero).eqTrans (qsub_zero_right z cz)
  exact distance_congr (common_row_argument_congr _ _ N zero e) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (common_power_against_sample p N zero z G V k hN hG cz
      (bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) hz) hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonPowerAtRadius
