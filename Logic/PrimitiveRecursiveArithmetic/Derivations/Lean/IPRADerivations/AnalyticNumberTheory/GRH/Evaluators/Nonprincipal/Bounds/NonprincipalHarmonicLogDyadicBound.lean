import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterHarmonicExponentialReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorWeightBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra

/-! # A dyadic radius for the literal harmonic log sample -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalHarmonicLogDyadicBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open GaussianRationalHorner (qmul scalar_congr)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one)
open GaussianRationalPolynomialExponential (factorial_positive)
open RationalGaussianEmbedding (embed embed_from_representation)
open RationalIntegerNormalization (normalize_preserves_value)
open QuarticTaylorCoefficientProgram (negativeLog)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The exact normalized harmonic difference is at most t if its argument
is at most 2^t. The bound is uniform in every positive mesh Q. -/
theorem harmonic_log_bounded (N Q t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) (hNt : Γ ⊢[PRAAx] le N (pw two t)) :
    Γ ⊢[PRAAx] bounded (embed (harmonicLog N Q)) t one := by
  let U := Q*N
  let F := fact U
  let d := monus (S U F) (S Q F)
  have hU : Γ ⊢[PRAAx] le Q U :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have sn : Γ ⊢[PRAAx] S U F ≐ S Q F+d := eq_add_of_le (S_mono F hU)
  have full := RationalHarmonicDyadicUpper.offset_upper Q N t F hQ hNt
  have cap : Γ ⊢[PRAAx] le d (t*F) := by
    have e := natEq sn
    ipra_le sl full with e
  have signed : Γ ⊢[PRAAx] ZT.eq (harmonicNumerator N Q) (ZT.ofNat d) := by
    have e := natEq sn
    apply ZT.derive
    change 𝔞(S U F)-𝔞(S Q F) = ZT.toZ Γ (ZT.ofNat d)
    simp only [ZT.toZ_ofNat,LeanProofs.IPRA.Q.mk_add,map_add] at e ⊢
    linear_combination e
  have hF := factorial_positive (Γ := Γ) U
  have rep := embed_from_representation (harmonicLog N Q) (ZT.ofNat d) F
    (scalar_congr (.eqRefl _) signed (.eqRefl _) (normalize_preserves_value _ _ hF))
  have near := bounded_of_same_denominator hF rep
    (le_congr (GaussianDominantPairAlgebra.radius_numerator_norm d).eqSymm (.eqRefl _) (le_refl (d*d)))
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hF (le_refl one)
    (le_congr (Common.mul_one_right d).eqSymm (.eqRefl _) cap) near

/-- A logarithm cap for the original literal mesh sampler at every clock. -/
theorem log_sample_bounded (p N t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) : Γ ⊢[PRAAx]
    bounded (ComplexPhase.logSample p N) t one :=
  harmonic_log_bounded N (GammaEulerConstantName.mesh p) t hN (GammaEulerConstantName.mesh_positive p) hNt

theorem negative_log_bounded (p N t : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) : Γ ⊢[PRAAx] bounded (negativeLog p N) t one :=
  bound_congr (.eqRefl _) (one_mul t) (.eqRefl _)
    (bounded_product_one NonprincipalTaylorWeightBounds.negative_unit_bounded (log_sample_bounded p N t hN hNt))

/-- The actual displaced logarithmic argument is bounded uniformly in the
mesh clock, including the clock used by the shortened Taylor row. -/
theorem displaced_argument_bounded (z p N t A B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx]
    bounded (qmul (negativeLog p N) z) (t*A) B :=
  bound_congr (.eqRefl _) (.eqRefl _) (one_mul B)
    (bounded_product _ _ _ _ _ _ (le_refl one) hB (negative_log_bounded p N t hN hNt) hz)

/-- The same radius on the actual named exponent, with its exact mesh clock. -/
theorem named_exponent_sample_bounded (z p N t A B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNt : Γ ⊢[PRAAx] le N (pw two t)) (hB : Γ ⊢[PRAAx] le one B)
    (hz : Γ ⊢[PRAAx] bounded z A B) : Γ ⊢[PRAAx]
    bounded (ap2 RawCharacterNamedAnchorExponential.exponentF p
      (RawCharacterNamedAnchorExponential.exponentData N z)) (t*A) B :=
  bound_congr (RawCharacterHarmonicExponentialReading.exponent_at p N z).eqSymm (.eqRefl _) (.eqRefl _)
    (displaced_argument_bounded z _ N t A B hN hNt hB hz)

/-- A row within the geometric cutoff q·2^(2j) has this explicit
logarithm radius. It avoids a bit-length search at the full cutoff. -/
theorem geometric_row_bounded (z p q j i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (q*ComplexQuarticDyadicTail.dyadic j))
    (hz : Γ ⊢[PRAAx] bounded z one one) : Γ ⊢[PRAAx]
    bounded (qmul (negativeLog p (succ i)) z) (GaussianRootSchedule.binaryLength q+two*j) one := by
  let b := GaussianRootSchedule.binaryLength q
  have upper : Γ ⊢[PRAAx] le (succ i) (pw two (b+two*j)) :=
    le_trans hi (le_congr (.eqRefl _) (pw_add two b (two*j)).eqSymm
      (mul_le_mul_right (ComplexQuarticDyadicTail.dyadic j) (GaussianRootSchedule.binary_length_correct q).andE₁))
  exact bound_congr (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (displaced_argument_bounded z p (succ i) (b+two*j) one one (Common.one_le_succ i) upper (le_refl one) hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalHarmonicLogDyadicBound
