import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalHarmonicExponentialBound
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalTaylorWeightBounds
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianIntegerFractionPowers

/-!
# Uniform bound for the original nonprincipal Taylor weights

The magnitude of `H^j/j!` is at most the finite exponential at the
scheduled harmonic logarithm `H`, which is bounded by the integer
argument. At every positive anchor the original power denominator
absorbs that argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorUnitWeight

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code oneCode mul normSq normSq_code normSq_one)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianFactorBudget (power_positive)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner
  (canonical_unique ofGaussian ofGaussian_canonical ofGaussian_represents positive_product qmul represents_congr)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalPolynomialExponential (factorial_positive inverseFactorial)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_power bounded_product bounded_product_one_right power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal equal_of_values re_mul im_mul re_one im_one)
open GaussianScalarExponentialDiagonal (coefficient coefficient_canonical)
open NonprincipalHarmonicExponentialBound (mesh_log_positive mesh_log_scalar_sum_order)
open NonprincipalTaylorWeightBounds (weight)
open Products (fact)

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def minusOne : PTm k := ofGaussian (code ⟨zero,one⟩ (ZT.ofNat zero)) one

private theorem sign_power_bound (j : PTm k) :
    Γ ⊢[PRAAx] bounded (power minusOne j) one one := by
  have norm : Γ ⊢[PRAAx] normSq (code (⟨zero,one⟩ : ZT k) (ZT.ofNat zero)) ≐ one*one := by
    apply deriveNat
    simp only [normSq_code,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  have base : Γ ⊢[PRAAx] bounded (minusOne : PTm k) one one :=
    bounded_of_same_denominator (le_refl one) (ofGaussian_represents _ _ (le_refl one))
      (le_congr norm.eqSymm (.eqRefl _) (le_refl _))
  exact bound_congr (.eqRefl _) (pw_base_one j) (pw_base_one j)
    (bounded_power _ _ _ _ (le_refl one) base)

private theorem positive_coefficient_bound (p j N : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (coefficient (ComplexPhase.logSample p N) j) N one := by
  let H := ComplexPhase.logSample p N
  let Q := GammaEulerConstantName.mesh p
  have hp : Γ ⊢[PRAAx] positive H := mesh_log_positive N Q hN
  have h := RationalArgmin.transitive
    (GaussianPositiveExponentialTermBound.original_term_le H j j hp (le_refl _))
    (mesh_log_scalar_sum_order N Q j hN (GammaEulerConstantName.mesh_positive p))
  exact (GaussianPositiveAxisBound.bounded_iff_scalar_le _ _ _ (coefficient_canonical H j)
    (GaussianPositiveExponentialProduct.positive_coefficient H j hp) (le_refl one)).iffMpr h

private theorem reciprocal_bound (d : PTm k) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] bounded (ofGaussian oneCode d) one d :=
  bounded_of_same_denominator hd (ofGaussian_represents _ _ hd)
    (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))

private theorem split_denominator (d j : PTm k) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] ofGaussian oneCode (d*fact j) ≐ qmul (ofGaussian oneCode d) (inverseFactorial j) := by
  have hD := positive_product _ _ hd (factorial_positive j)
  have e : Γ ⊢[PRAAx] equal (mul (oneCode : PTm k) oneCode) oneCode := by
    apply equal_of_values
    · simp only [re_mul,re_one,im_one]
      ring
    · simp only [im_mul,re_one,im_one]
      ring
  have split := GaussianIntegerFractionPowers.fraction_multiply oneCode oneCode d (fact j) hd
    (factorial_positive j)
  have rep := represents_congr (.eqRefl _) e (.eqRefl _)
    (ofGaussian_represents (mul oneCode oneCode) (d*fact j) hD)
  have normalized := canonical_unique (ofGaussian oneCode (d*fact j))
    (ofGaussian (mul oneCode oneCode) (d*fact j)) oneCode (d*fact j)
    (ofGaussian_canonical _ _ hD) (ofGaussian_canonical _ _ hD) hD
    (ofGaussian_represents oneCode (d*fact j) hD) rep
  exact normalized.eqTrans split.eqSymm

private theorem weight_exact (p a j N : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] weight p a j N ≐
      qmul (qmul (ofGaussian oneCode (pw N a)) (coefficient (ComplexPhase.logSample p N) j))
        (power minusOne j) := by
  let A := ofGaussian oneCode (pw N a)
  let B := inverseFactorial j
  let C := power minusOne j
  let D := power (ComplexPhase.logSample p N) j
  have first : Γ ⊢[PRAAx] weight p a j N ≐ qmul (qmul A B) (qmul C D) :=
    qmul_congr (split_denominator (pw N a) j (power_positive N a hN))
      (power_product minusOne (ComplexPhase.logSample p N) j)
  exact first.eqTrans ((qmul_associative A B (qmul C D)).eqTrans
    ((qmul_congr (.eqRefl A)
        ((qmul_congr (.eqRefl B) (qmul_commutative C D)).eqTrans
          (qmul_associative B D C).eqSymm)).eqTrans
      (qmul_associative A (qmul B D) C).eqSymm))

/-- The original finite coefficient weight is bounded by the integer
index divided by the literal anchor power. -/
theorem weight_bounded_by_power (p a j N : PTm k) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (weight p a j N) N (pw N a) := by
  let d := pw N a
  have hd := power_positive N a hN
  have term := bounded_product _ _ _ _ _ _ hd (le_refl one)
    (reciprocal_bound d hd) (positive_coefficient_bound p j N hN)
  have base := bound_congr (.eqRefl _) (one_mul N) (Common.mul_one_right d) term
  have signed := bounded_product_one_right hd base (sign_power_bound j)
  exact bound_congr (weight_exact p a j N hN).eqSymm (Common.mul_one_right N) (.eqRefl _) signed

/-- A literal weight in the original nonprincipal coefficient computation
has radius at most one at every positive integral anchor and index. -/
theorem weight_bounded_one (p a j N : PTm k)
    (ha : Γ ⊢[PRAAx] le one a) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (weight p a j N) one one := by
  let d := pw N a
  have hd := power_positive N a hN
  have hNd : Γ ⊢[PRAAx] le N d :=
    le_congr (pw_one N) (.eqRefl _) (pw_le_pw_exp hN ha)
  exact bounded_radius_mono _ _ _ _ _ hd (le_refl one)
    (le_congr (Common.mul_one_right N).eqSymm (one_mul d).eqSymm hNd)
    (weight_bounded_by_power p a j N hN)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorUnitWeight
