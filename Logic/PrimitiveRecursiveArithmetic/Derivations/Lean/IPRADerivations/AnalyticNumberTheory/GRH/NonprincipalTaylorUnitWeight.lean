import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalHarmonicExponentialBound
import IPRADerivations.AnalyticNumberTheory.GRH.NonprincipalTaylorWeightBounds
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialTermBound
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianIntegerFractionPowers
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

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
open GaussianRationalMetric (bounded bounded_of_same_denominator distanceBounded)
open GaussianRationalPolynomialExponential (factorial_positive inverseFactorial)
open GaussianRationalPowerAlgebra (power_product qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_power bounded_product bounded_product_one_left bounded_product_one_right power)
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

/-- The original denominator and unsigned logarithm, with an arbitrary
radial scaling inside the factorial coefficient. -/
def unsignedScaledWeight (p a j N z : PTm k) : PTm k :=
  qmul (ofGaussian oneCode (pw N a)) (coefficient (qmul z (ComplexPhase.logSample p N)) j)

private theorem move_scale (u v w : PTm k) : Γ ⊢[PRAAx]
    qmul u (qmul v w) ≐ qmul v (qmul u w) :=
  (qmul_associative u v w).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative u v) (.eqRefl _)).eqTrans (qmul_associative v u w))

private theorem signed_scaled_weight_exact (p a j N z : PTm k)
    (hN : Γ ⊢[PRAAx] le one N) : Γ ⊢[PRAAx]
    qmul (power z j) (weight p a j N) ≐ qmul (power minusOne j) (unsignedScaledWeight p a j N z) := by
  let R := ofGaussian oneCode (pw N a)
  let H := ComplexPhase.logSample p N
  let I := inverseFactorial j
  let U := power H j
  let B := power minusOne j
  let S := power z j
  have c : Γ ⊢[PRAAx] qmul S (coefficient H j) ≐ coefficient (qmul z H) j :=
    (move_scale S I U).eqTrans (qmul_congr (.eqRefl _) (power_product z H j).eqSymm)
  have inner : Γ ⊢[PRAAx] qmul S (qmul R (coefficient H j)) ≐ unsignedScaledWeight p a j N z :=
    (move_scale S R (coefficient H j)).eqTrans (qmul_congr (.eqRefl _) c)
  exact (qmul_congr (.eqRefl S) (weight_exact p a j N hN)).eqTrans
    ((qmul_associative S (qmul R (coefficient H j)) B).eqSymm.eqTrans
      ((qmul_congr inner (.eqRefl _)).eqTrans (qmul_commutative _ _)))

/-- A bound for the unsigned scaled coefficient also bounds the
radially scaled literal signed weight. -/
theorem scaled_weight_bounded (p a j N z A D : PTm k)
    (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] bounded (unsignedScaledWeight p a j N z) A D) :
    Γ ⊢[PRAAx] bounded (qmul (power z j) (weight p a j N)) A D :=
  bound_congr (signed_scaled_weight_exact p a j N z hN).eqSymm (one_mul A) (.eqRefl _)
    (bounded_product_one_left hD (sign_power_bound j) h)

/-- At fixed degree both signed weights have the same unit sign factor,
so a bound for the unsigned difference transfers at the same radius. -/
theorem scaled_weight_distance (p a j N M z A D : PTm k)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] distanceBounded (unsignedScaledWeight p a j N z) (unsignedScaledWeight p a j M z) A D) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (power z j) (weight p a j N)) (qmul (power z j) (weight p a j M)) A D :=
  GaussianRationalDistanceOrder.distance_congr (signed_scaled_weight_exact p a j N z hN).eqSymm
    (signed_scaled_weight_exact p a j M z hM).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalRoundedPower.multiply_distance_bound _ _ _ _ _ hD (sign_power_bound j) h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalTaylorUnitWeight
