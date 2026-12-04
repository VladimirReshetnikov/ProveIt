import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterHarmonicExponentialReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalTaylorLogStage
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz

/-!
# Retiming the literal displaced Taylor row

Two harmonic mesh observations give nearby finite exponential rows with
an error independent of the degree. The exact integral-anchor weight is
retained on both sides of the comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterTaylorMeshRetiming

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_radius_mono_den distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalPowerAlgebra (qmul_commutative)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterNamedAnchorExponential (inversePower)
open RawCharacterHarmonicExponentialReading
  (anchorClock meshClock cutoff anchorTaylorRow weighted_phase_against_taylor_row_uniform)
open RawCharacterWeightedPhaseAgreement (displacement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowInput (j N z : PTm n) : PTm n := qmul (negativeLog j N) z

def rowAt (j K N A z : PTm n) : PTm n :=
  qmul (inversePower A N) (scalarSum (rowInput j N z) K)

def meshPrecision (p B : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (pw (num 3) B*two) p

def actualRowMesh (p N A z : PTm n) : PTm n := meshClock (anchorClock p N A z) N z

def actualRowDegree (p N A z : PTm n) : PTm n := cutoff (anchorClock p N A z) N z

theorem row_input_bound_at_radius (j N z B L : PTm n) (hz : Γ ⊢[PRAAx] bounded z L one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one) :
    Γ ⊢[PRAAx] bounded (rowInput j N z) (B*L) one :=
  bounded_product_one hj hz

theorem row_input_bound (j N z B : PTm n) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one) :
    Γ ⊢[PRAAx] bounded (rowInput j N z) B one :=
  bound_congr (.eqRefl _) (Common.mul_one_right B) (.eqRefl _) (row_input_bound_at_radius j N z B one hz hj)

theorem ordered_row_input_distance_at_radius (v j N z L : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z L one) (hvj : Γ ⊢[PRAAx] le v j) :
    Γ ⊢[PRAAx] distanceBounded (rowInput j N z) (rowInput v N z) (L*two) (unit v) :=
  distance_congr (qmul_commutative z (negativeLog j N)) (qmul_commutative z (negativeLog v N))
    (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive v) hz
      (NonprincipalTaylorLogStage.negative_log_distance N v j hN hvj))

theorem ordered_row_input_distance (v j N z : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hvj : Γ ⊢[PRAAx] le v j) :
    Γ ⊢[PRAAx] distanceBounded (rowInput j N z) (rowInput v N z) two (unit v) :=
  distance_congr (.eqRefl _) (.eqRefl _) (one_mul two) (.eqRefl _)
    (ordered_row_input_distance_at_radius v j N z one hN hz hvj)

theorem row_input_distance_at_radius (v j k N z L : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z L one)
    (hvj : Γ ⊢[PRAAx] le v j) (hvk : Γ ⊢[PRAAx] le v k) :
    Γ ⊢[PRAAx] distanceBounded (rowInput j N z) (rowInput k N z) (L*two) (unit v) := by
  refine .orE (lt_or_le j k) ?_ ?_
  · exact distance_radius_mono_den (unit_positive v) (GaussianExponentialReference.unit_monotone hvj.wk)
      (distance_symmetric _ _ _ _ (unit_positive j)
        (ordered_row_input_distance_at_radius j k N z L hN.wk hz.wk (le_of_lt Prf.hyp0)))
  · exact distance_radius_mono_den (unit_positive v) (GaussianExponentialReference.unit_monotone hvk.wk)
      (ordered_row_input_distance_at_radius k j N z L hN.wk hz.wk Prf.hyp0)

theorem row_input_distance (v j k N z : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (hvj : Γ ⊢[PRAAx] le v j) (hvk : Γ ⊢[PRAAx] le v k) :
    Γ ⊢[PRAAx] distanceBounded (rowInput j N z) (rowInput k N z) two (unit v) :=
  distance_congr (.eqRefl _) (.eqRefl _) (one_mul two) (.eqRefl _)
    (row_input_distance_at_radius v j k N z one hN hz hvj hvk)

theorem inverse_power_bound (A N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (inversePower A N) one one :=
  GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl one) (pw_one_le hN A)
    (GaussianDominantPairAlgebra.radius_bounded one (pw N A) (pw_one_le hN A))

/-- Two finite exponential rows on a disk of integral radius have the
same degree-independent modulus after multiplying both harmonic inputs. -/
theorem row_mesh_distance_at_radius (v j k K N A z B L : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z L one) (hvj : Γ ⊢[PRAAx] le v j) (hvk : Γ ⊢[PRAAx] le v k)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one) (hk : Γ ⊢[PRAAx] bounded (negativeLog k N) B one) :
    Γ ⊢[PRAAx] distanceBounded (rowAt j K N A z) (rowAt k K N A z)
      (pw (num 3) (B*L)*(L*two)) (unit v) :=
  multiply_distance_bound _ _ _ _ _ (unit_positive v) (inverse_power_bound A N hN)
    (GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz (rowInput j N z) (rowInput k N z)
      (B*L) (L*two) (unit v) K (unit_positive v)
      (row_input_bound_at_radius j N z B L hz hj) (row_input_bound_at_radius k N z B L hz hk)
      (row_input_distance_at_radius v j k N z L hN hz hvj hvk))

theorem row_mesh_distance (v j k K N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hz : Γ ⊢[PRAAx] bounded z one one) (hvj : Γ ⊢[PRAAx] le v j) (hvk : Γ ⊢[PRAAx] le v k)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one) (hk : Γ ⊢[PRAAx] bounded (negativeLog k N) B one) :
    Γ ⊢[PRAAx] distanceBounded (rowAt j K N A z) (rowAt k K N A z) (pw (num 3) B*two) (unit v) :=
  multiply_distance_bound _ _ _ _ _ (unit_positive v) (inverse_power_bound A N hN)
    (GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz (rowInput j N z) (rowInput k N z)
      B two (unit v) K (unit_positive v) (row_input_bound j N z B hz hj) (row_input_bound k N z B hz hk)
      (row_input_distance v j k N z hN hz hvj hvk))

/-- Move the actual row to any other sufficiently precise harmonic mesh,
keeping the degree fixed. -/
theorem retime_actual_row (p j N A z B : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hnative : Γ ⊢[PRAAx] le (meshPrecision p B) (actualRowMesh p N A z))
    (hnew : Γ ⊢[PRAAx] le (meshPrecision p B) j)
    (hold : Γ ⊢[PRAAx] bounded (negativeLog (actualRowMesh p N A z) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one) :
    Γ ⊢[PRAAx] distanceBounded (anchorTaylorRow p N A z) (rowAt j (actualRowDegree p N A z) N A z) one (unit p) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianFastValueCut.query_budget (pw (num 3) B*two) p))
    (row_mesh_distance (meshPrecision p B) (actualRowMesh p N A z) j (actualRowDegree p N A z) N A z B
      hN hz hnative hnew hold hj)

theorem weighted_phase_against_retimed_row (p j K N A a b tpos tneg den B : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock p b) K)
    (hz : Γ ⊢[PRAAx] bounded (displacement A a b tpos tneg den) one one)
    (hnative : Γ ⊢[PRAAx] le (meshPrecision p B) (actualRowMesh p N A (displacement A a b tpos tneg den)))
    (hnew : Γ ⊢[PRAAx] le (meshPrecision p B) j)
    (hold : Γ ⊢[PRAAx] bounded (negativeLog (actualRowMesh p N A (displacement A a b tpos tneg den)) N) B one)
    (hj : Γ ⊢[PRAAx] bounded (negativeLog j N) B one) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (rowAt j (actualRowDegree p N A (displacement A a b tpos tneg den)) N A (displacement A a b tpos tneg den))
      (num 13) (unit p) :=
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p)
      (weighted_phase_against_taylor_row_uniform p K N A a b tpos tneg den hN hb hd hK)
      (retime_actual_row p j N A (displacement A a b tpos tneg den) B hN hz hnative hnew hold hj))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterTaylorMeshRetiming
