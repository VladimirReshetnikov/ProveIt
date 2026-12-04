import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorCoefficientProgram
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalVariation

import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalDivisionByNatural

/-!
# Finite bounds for the actual nonprincipal Taylor weights

The logarithm program embeds a single factorial-cleared harmonic
difference. Its finite rectangle comparison bounds that very
observation by the positive integer time. This supplies the radius
of each original coefficient weight independently of the character
row that it multiplies.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorWeightBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ComplexLogarithmRemainder (code oneCode normSq normSq_code)
open GammaMeshRobinLogBridge (harmonicLog harmonicNumerator)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den bounded_radius_mono_one)
open GaussianFactorBudget (power_positive)
open GaussianRationalHorner (ofGaussian qmul ofGaussian_represents scalar_congr positive_product)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalPolynomialExponential (factorial_positive)
open GaussianRationalReciprocal (power bounded_power bounded_product_one bound_congr)
open NonprincipalTaylorCoefficientProgram (summand)
open QuarticTaylorCoefficientProgram (negativeLog)
open RationalGaussianEmbedding (embed native embed_from_representation)
open RationalHarmonicIntervalVariation (harmonic_increment)
open RationalIntegerNormalization (normalize_preserves_value)
open Products (fact)

variable {k : ℕ} {Γ : List (Fm PTm k)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The exact harmonic sample has radius at most its positive integer argument. -/
theorem harmonic_log_bounded (n Q : PTm k)
    (hn : Γ ⊢[PRAAx] le one n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (embed (harmonicLog n Q)) n one := by
  let u := Q*n
  let F := fact u
  let d := monus (S u F) (S Q F)
  have vu : Γ ⊢[PRAAx] le Q u :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hn)
  have sn : Γ ⊢[PRAAx] S u F ≐ S Q F+d := eq_add_of_le (S_mono F vu)
  have weak : Γ ⊢[PRAAx] le (Q*S u F) (Q*S Q F+u*F) :=
    le_trans (harmonic_increment u Q F vu)
      (add_le_add₂ (le_refl _) (mul_le_mul_right F (Common.monus_le_self u Q)))
  have delta : Γ ⊢[PRAAx] le (Q*d) (u*F) := by
    have e := natEq sn
    ipra_le sl weak with 𝔞 Q*e
  have cap : Γ ⊢[PRAAx] le d (n*F) := RationalValueBounds.positive_cancel hQ
    (le_congr (.eqRefl _) (by dsimp only [u]; ipra_ring) delta)
  have hF := factorial_positive (Γ := Γ) u
  have signed : Γ ⊢[PRAAx] ZT.eq (harmonicNumerator n Q) (ZT.ofNat d) := by
    have e := natEq sn
    apply ZT.derive
    change 𝔞(S u F)-𝔞(S Q F) = ZT.toZ Γ (ZT.ofNat d)
    simp only [ZT.toZ_ofNat]
    simp only [LeanProofs.IPRA.Q.mk_add,map_add] at e
    linear_combination e
  have rep := embed_from_representation (harmonicLog n Q) (ZT.ofNat d) F
    (scalar_congr (.eqRefl _) signed (.eqRefl _) (normalize_preserves_value _ _ hF))
  have norm : Γ ⊢[PRAAx] normSq (native (ZT.ofNat d)) ≐ d*d := by
    apply deriveNat
    simp only [native,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have near := bounded_of_same_denominator hF rep
    (le_congr norm.eqSymm (.eqRefl _) (le_refl (d*d)))
  exact bounded_radius_mono _ _ _ _ _ hF (le_refl one)
    (le_congr (Common.mul_one_right d).eqSymm (.eqRefl _) cap) near

theorem negative_unit_bounded : Γ ⊢[PRAAx]
    bounded (ofGaussian (code (-(ZT.ofNat (one : PTm k))) (ZT.ofNat zero)) one) one one := by
  have h : Γ ⊢[PRAAx] normSq (code (-(ZT.ofNat (one : PTm k))) (ZT.ofNat zero)) ≐ one*one := by
    apply deriveNat
    simp only [normSq_code,ZT.toZ_neg,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
    (le_congr h.eqSymm (.eqRefl _) (le_refl _))

theorem negative_log_bounded (p n : PTm k) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] bounded (negativeLog p n) n one := by
  have h := harmonic_log_bounded n (GammaEulerConstantName.mesh p) hn
    (GammaEulerConstantName.mesh_positive p)
  exact bound_congr (.eqRefl _) (one_mul n) (.eqRefl _) (bounded_product_one negative_unit_bounded h)

/-- The literal scalar factor multiplying a sampled character row. -/
def weight (p a j n : PTm k) : PTm k :=
  qmul (ofGaussian oneCode (pw n a*fact j)) (power (negativeLog p n) j)

ipra_subst weight [ComplexLogarithmRemainder.subst_oneCode,Products.fact,QuarticTaylorCoefficientProgram.subst_negativeLog]

theorem summand_factor (C p q a j n : PTm k) : Γ ⊢[PRAAx]
    summand C p q a j n ≐ qmul (entry C (rem n q)) (weight p a j n) :=
  .eqRefl _

theorem reciprocal_bounded_one (D : PTm k) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (ofGaussian oneCode D) one one :=
  bounded_radius_mono_den (le_refl one) hD
    (GaussianRationalDivisionByNatural.inverse_bound D hD)

theorem weight_bounded (p a j n : PTm k) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] bounded (weight p a j n) (pw n j) one := by
  let D := pw n a*fact j
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ (power_positive n a hn) (factorial_positive j)
  have logPower : Γ ⊢[PRAAx] bounded (power (negativeLog p n) j) (pw n j) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (pw_base_one j)
      (bounded_power _ _ _ _ (le_refl one) (negative_log_bounded p n hn))
  exact bound_congr (.eqRefl _) (one_mul (pw n j)) (.eqRefl _)
    (bounded_product_one (reciprocal_bounded_one D hD) logPower)

theorem weight_bounded_of_le (p a j n N : PTm k)
    (hn : Γ ⊢[PRAAx] le one n) (hN : Γ ⊢[PRAAx] le n N) :
    Γ ⊢[PRAAx] bounded (weight p a j n) (pw N j) one :=
  bounded_radius_mono_one (pw_le_pw j hN) (weight_bounded p a j n hn)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorWeightBounds
