import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianBoundedIntegerExponential
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianRobinMeshExponential

/-!
# Exact integral-anchor factorization of the harmonic log exponential

The common negative harmonic logarithm name gives a Gaussian exponential
at any rational complex coordinate. Moving by a rational displacement
from the integral anchor factors off the very same reciprocal power that
occurs in the raw Dirichlet evaluation at the anchor. All comparisons are
between object names.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedAnchorExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (input)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaEulerShift (negativeLogData negative_log_regular)
open GaussianGammaEulerShiftLimit (reciprocalPoint)
open GaussianGammaFiniteApproximantName
  (logF logExponentF logExponentData log_regular log_exponent_regular exponential_input exponentialInputData)
open GaussianNameArithmetic (addF addData multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalHorner (canonical ofGaussian qadd)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianDominantPairAlgebra (radiusPoint)
open LeanProofs.IPRA (pw_base_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponentF : PR 2 := multiplyF logExponentF constantF
def exponentData (N z : PTm n) : PTm n := multiplyData logExponentF constantF (negativeLogData N) z
def nameF : PR 2 := GaussianRadiusExponentialName.nameF exponentF
def data (N z : PTm n) : PTm n := exponentialInputData exponentF (exponentData N z)
def inversePower (A N : PTm n) : PTm n := reciprocalPoint (pw N A)

ipra_subst exponentData [negativeLogData]
ipra_subst data [exponentialInputData]

theorem exponent_regular (N z : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN exponentF (exponentData N z) :=
  multiply_fast _ _ _ _ (negative_log_regular N hN) (constant_regular z)

theorem name_regular (N z : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN nameF (data N z) :=
  GaussianRadiusExponentialName.name_regular _ _ _ (exponential_input _ _ (exponent_regular N z hN))

private theorem reciprocal_bounded (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (reciprocalPoint N) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl one) hN
    (GaussianDominantPairAlgebra.radius_bounded one N hN)

theorem anchor_exponential (N A : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent nameF constantF (data N (naturalPoint A)) (inversePower A N) := by
  let f := logExponentF
  let x := negativeLogData N
  let c := reciprocalPoint N
  let R := GaussianNameBounds.U f x
  let h := negative_log_regular N hN
  have base : Γ ⊢[PRAAx] input f R x c one :=
    .andI (exponential_input _ _ h)
      (.andI (GaussianRobinMeshExponential.mesh_exponential_inverse N hN) (reciprocal_bounded N hN))
  have power := GaussianBoundedIntegerExponential.integer_power_cross f A R x c one base
  have scaled := GaussianNaturalScaleProductName.scale_product_cross f A A R x base.andE₁ (le_refl A)
  have comm := GaussianNameRingLaws.multiply_commutative constantF f (naturalPoint A) x
    (constant_regular (Γ := Γ) (naturalPoint A)) h
  have exponent := cross_trans _ _ _ _ _ _ scaled comm
  have scaledInput := GaussianNamedNaturalScale.exponential_input f A A R x base.andE₁ (le_refl A)
  have targetInput := exponential_input exponentF (exponentData N (naturalPoint A)) (exponent_regular N _ hN)
  have aligned := GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    scaledInput targetInput exponent
  have exactPower : Γ ⊢[PRAAx] GaussianRationalReciprocal.power c A ≐ inversePower A N :=
    (GaussianDominantPairAlgebra.radius_power one N A hN).eqTrans
      (GaussianDominantPairAlgebra.radius_congr (pw_base_one A) (.eqRefl _))
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ aligned)
    (cross_trans _ _ _ _ _ _ power (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ exactPower))

private theorem exponent_add (N u v : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent (addF exponentF exponentF) exponentF
      (addData (exponentData N u) (exponentData N v)) (exponentData N (qadd u v)) := by
  let f := logExponentF
  let x := negativeLogData N
  have hx := negative_log_regular N hN
  have hu := constant_regular (Γ := Γ) u
  have hv := constant_regular (Γ := Γ) v
  have distribution := GaussianNameRingLaws.distributive f constantF constantF x u v hx hu hv
  have sum := GaussianGammaEulerShift.constant_sum_cross (Γ := Γ) u v
  have replace := GaussianGammaAdjacentCutoff.multiply_cross f f (addF constantF constantF) constantF
    x x (addData u v) (qadd u v) hx hx
    (GaussianNameArithmetic.add_fast _ _ _ _ hu hv) (constant_regular _)
    (cross_refl _ _ hx) sum
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ distribution) replace

theorem exponential_add (N u v : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF nameF) nameF
      (multiplyData nameF nameF (data N u) (data N v)) (data N (qadd u v)) :=
  GaussianGammaFoldedApproximantBalance.exponential_product_equivalent exponentF exponentF exponentF
    _ _ _ _ _ _
    (exponential_input _ _ (exponent_regular N u hN))
    (exponential_input _ _ (exponent_regular N v hN))
    (exponential_input _ _ (exponent_regular N (qadd u v) hN))
    (exponent_add N u v hN)

theorem anchor_factorization (N A z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] crossEquivalent nameF (multiplyF constantF nameF)
      (data N z) (multiplyData constantF nameF (inversePower A N) (data N (qsub z (naturalPoint A)))) := by
  let a := naturalPoint A
  let d := qsub z a
  have hd := name_regular N d hN
  have factor := GaussianGammaAdjacentCutoff.multiply_cross nameF constantF nameF nameF
    (data N a) (inversePower A N) (data N d) (data N d)
    (name_regular N a hN) (constant_regular _) hd hd (anchor_exponential N A hN) (cross_refl _ _ hd)
  have hzData : Γ ⊢[PRAAx] data N (qadd a d) ≐ data N z := by
    ipra_congr (data (var 0) (var 1) : PTm 2) with
      [.eqRefl _, GaussianRationalLinearProduct.add_sub_right a z hz]
  have product := GaussianNameEquivalence.cross_data_congr _ _ _ _ _ _ (.eqRefl _) hzData
    (exponential_add N a d hN)
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ product) factor

private theorem exponent_literal_cross (N z B : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent exponentF logExponentF
      (exponentData N (ofGaussian z B)) (logExponentData z B N) := by
  let u := ofGaussian z B
  let v := qnegative u
  let b : PTm n := minusOne
  have hL := log_regular N hN
  have hb := constant_regular (Γ := Γ) b
  have hu := constant_regular (Γ := Γ) u
  have assoc := GaussianNameRingLaws.multiply_associative logF constantF constantF N b u hL hb hu
  have coef := cross_trans (Γ := Γ) _ _ _ _ _ _
    (GaussianGammaWeierstrassApproximant.constant_product_cross b u)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (negative_as_minusOne u).eqSymm)
  have replace := GaussianGammaAdjacentCutoff.multiply_cross logF logF (multiplyF constantF constantF) constantF
    N N (multiplyData constantF constantF b u) v hL hL
    (multiply_fast _ _ _ _ hb hu) (constant_regular v) (cross_refl _ _ hL) coef
  exact cross_trans _ _ _ _ _ _ assoc replace

/-- The factorization uses the original harmonic-log exponential program
also used by the raw complex phase. -/
theorem exponential_literal_cross (N z B : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent nameF ComplexPhase.nameF (data N (ofGaussian z B))
      (exponentialInputData logExponentF (logExponentData z B N)) :=
  GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    (exponential_input _ _ (exponent_regular N (ofGaussian z B) hN))
    (exponential_input _ _ (log_exponent_regular z B N hN))
    (exponent_literal_cross N z B hN)

theorem actual_phase_cross (N tpos tneg B : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent nameF ComplexPhase.nameF
      (data N (ofGaussian (ComplexPhase.numerator tpos tneg) B)) (ComplexPhase.data N tpos tneg B) :=
  exponential_literal_cross N (ComplexPhase.numerator tpos tneg) B hN

theorem actual_exponential_anchor_factorization (N A z B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent ComplexPhase.nameF (multiplyF constantF nameF)
      (exponentialInputData logExponentF (logExponentData z B N))
      (multiplyData constantF nameF (inversePower A N) (data N (qsub (ofGaussian z B) (naturalPoint A)))) :=
  cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (exponential_literal_cross N z B hN))
    (anchor_factorization N A (ofGaussian z B) hN (GaussianRationalHorner.ofGaussian_canonical _ _ hB))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedAnchorExponential
