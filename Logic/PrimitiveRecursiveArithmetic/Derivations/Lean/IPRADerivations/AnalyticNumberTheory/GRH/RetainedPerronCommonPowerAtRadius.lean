import IPRADerivations.AnalyticNumberTheory.GRH.RetainedKernelNumeratorPolynomial

/-! Compare a common finite power with the exact value of its original name. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonPowerAtRadius

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono_den)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint)
open NonprincipalHarmonicLogDyadicBound (negative_log_bounded)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterCommonTaylorRow (commonRow actual_row_against_common_at_radius)
open RawCharacterHarmonicExponentialReading (anchor_sample_at)
open RawCharacterNamedAnchorExponential (nameF data inversePower anchor_factorization)
open RawCharacterTaylorLinearFactorialBudget (factorial_guards_of_linear_cutoff)
open RetainedKernelNumeratorPolynomial (mesh degreeCount phaseClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original named power's exact value also approximates the finite
row at the same disk radius, harmonic mesh and degree as the Perron numerator. -/
theorem common_power_against_constant (p N A z G V v : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (unit G))
    (cz : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded (qsub z (naturalPoint A)) V one)
    (hc : Γ ⊢[PRAAx] crossEquivalent nameF constantF (data N z) v) :
    Γ ⊢[PRAAx] distanceBounded (commonRow (mesh p G V) (degreeCount p G V) N A
      (qsub z (naturalPoint A))) v (num 4) (unit p) := by
  let s := phaseClock p G V
  let j := mesh p G V
  let M := degreeCount p G V
  let d := qsub z (naturalPoint A)
  have later : Γ ⊢[PRAAx] le p s :=
    le_trans (le_add_right p _) (le_add_right j M)
  have logBound (k : PTm n) : Γ ⊢[PRAAx] bounded (negativeLog k N) G one :=
    negative_log_bounded k N G hN hG
  have guards := factorial_guards_of_linear_cutoff p (G*V) M (le_refl (Γ := Γ) M)
  have tail := actual_row_against_common_at_radius p j M N A d G V
    hN hz (le_refl j) (logBound _) (logBound j) guards.andE₁ guards.andE₂
  have factor := anchor_factorization N A z hN cz
  have constant : Γ ⊢[PRAAx] crossEquivalent (multiplyF constantF nameF) constantF
      (multiplyData constantF nameF (inversePower A N) (data N d)) v :=
    cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ factor) hc
  have near := distance_congr (anchor_sample_at s N A d) (constant_at s v)
    (.eqRefl _) (.eqRefl _) (cross_diagonal_at s constant)
  have scaled := distance_radius_mono_den (unit_positive p)
    (GaussianExponentialReference.unit_monotone later) near
  have both := distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (distance_symmetric _ _ _ _ (unit_positive p) tail) scaled
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) both

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronCommonPowerAtRadius
