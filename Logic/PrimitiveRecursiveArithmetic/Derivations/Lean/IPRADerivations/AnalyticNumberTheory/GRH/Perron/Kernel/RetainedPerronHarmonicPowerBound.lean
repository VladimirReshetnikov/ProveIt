import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterHarmonicExponentialReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicLogDyadicBound
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz

/-! Uniform bounds for the original harmonic exponential observations.
Only the dyadic size of the base and the magnitude of the literal
displacement enter the bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronHarmonicPowerBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianExponentialDiskMajorant (disk_majorant)
open GaussianRationalUniformExponentialLipschitz (numerator_upper)
open NonprincipalHarmonicLogDyadicBound (negative_log_bounded)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterHarmonicExponentialReading (exponent_at logClock exponential_at meshClock cutoff)
open RawCharacterNamedAnchorExponential (exponentF exponentData nameF data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem argument_bound (p N z G V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (pw two G))
    (hz : Γ ⊢[PRAAx] bounded z V one) :
    Γ ⊢[PRAAx] bounded (qmul (negativeLog p N) z) (G*V) one :=
  bounded_product_one (negative_log_bounded p N G hN hG) hz

theorem exponent_sample_bound (p N z G V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (pw two G))
    (hz : Γ ⊢[PRAAx] bounded z V one) :
    Γ ⊢[PRAAx] bounded (ap2 exponentF p (exponentData N z)) (G*V) one :=
  bound_congr (exponent_at p N z).eqSymm (.eqRefl _) (.eqRefl _)
    (argument_bound (logClock p N z) N z G V hN hG hz)

/-- The original default-radius harmonic power sample is bounded
uniformly in the observation stage and in the displacement code. -/
theorem harmonic_power_sample_bound (p N z G V : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hG : Γ ⊢[PRAAx] le N (pw two G))
    (hz : Γ ⊢[PRAAx] bounded z V one) :
    Γ ⊢[PRAAx] bounded (ap2 nameF p (data N z)) (pw (num 3) (G*V)) one := by
  let K := cutoff p N z
  let q := qmul (negativeLog (meshClock p N z) N) z
  let R := G*V
  have qBound := argument_bound (meshClock p N z) N z G V hN hG hz
  have upper := numerator_upper (Γ := Γ) R K
  exact bound_congr (exponential_at p N z).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (factorial_positive (succ K)) (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) upper) (disk_majorant q R K qBound))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronHarmonicPowerBound
