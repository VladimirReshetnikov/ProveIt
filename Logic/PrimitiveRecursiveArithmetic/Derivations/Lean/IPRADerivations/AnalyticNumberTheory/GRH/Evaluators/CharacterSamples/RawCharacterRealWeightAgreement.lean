import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPositiveExponential
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawWeightPowerError
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianNonnegativePowerDistance

/-!
# The raw real weight agrees with the harmonic logarithm exponential

One computed clock for each observation pays the denominator-cleared
power error. Reflecting this bound through the b-th power compares the
original real weight to any sufficiently late sample of the harmonic
exponential.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterRealWeightAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianNameEquivalence (cross_diagonal_at cross_at)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (canonical_unique represents_congr ofGaussian_canonical ofGaussian_represents positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power)
open RawCharacterNamedAnchorExponential (nameF inversePower)
open RawCharacterNamedRationalPower (weightData weightCoordinate weightSample powerCost sample_power_error)
open RawCharacterPositiveExponential (positiveF positiveData positiveSample positive_cross positive_regular sample_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem raw_weight_positive (K a b N : PTm n) :
    Γ ⊢[PRAAx] positive (ComplexQuarticVariation.weight K a b N) := by
  let u := rootWeight K a b N
  let D := unit K
  let r := RationalIntegerNormalization.normalize (ZT.ofNat u) D
  let z := ComplexQuarticVariation.weight K a b N
  let e := RationalGaussianEmbedding.embed r
  have hD := unit_positive (Γ := Γ) K
  have rep := RationalIntegerNormalization.normalize_preserves_value (ZT.ofNat u) D hD
  have native : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (scale u oneCode)
      (RationalGaussianEmbedding.native (ZT.ofNat u)) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [RationalGaussianEmbedding.native,GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,
        GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,ComplexLogarithmRemainder.eval_re_code,
        ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat] <;> (try ipra_simps) <;> ring
  have eq : Γ ⊢[PRAAx] z ≐ e :=
    canonical_unique _ _ _ _ (ofGaussian_canonical _ _ hD) (RationalGaussianEmbedding.embed_canonical r) hD
      (represents_congr (.eqRefl _) native (.eqRefl _) (ofGaussian_represents _ _ hD))
      (RationalGaussianEmbedding.embed_from_representation r _ _ rep)
  exact GaussianPositiveRealArithmetic.positive_congr eq.eqSymm
    (GaussianPositiveRealArithmetic.positive_embed r (GaussianRationalL1.nonnegative_of_representation _ _ _ hD rep))

def commonRadius (N a b : PTm n) : PTm n :=
  GaussianNameBounds.U positiveF (positiveData N a b)+GaussianNameBounds.U nameF (weightData N a b)
def positivePowerCost (N a b : PTm n) : PTm n :=
  GaussianRationalPowerDifference.budget (commonRadius N a b) two b+powerCost N a b
def comparisonBit (p b : PTm n) : PTm n := succ (p*b)
def rawClock (p b : PTm n) : PTm n := GaussianFastValueCut.exponent b (comparisonBit p b)
def positiveClock (p N a b : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (positivePowerCost N a b) (comparisonBit p b)

theorem positive_power_error (p N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (power (positiveSample p N a b) b) (inversePower a N)
      (positivePowerCost N a b) (unit p) := by
  have hp := GaussianNameBounds.sample_bound positiveF (positiveData N a b) p (positive_regular N a b hN)
  have hn := GaussianNameBounds.sample_bound nameF (weightData N a b) p
    (RawCharacterNamedAnchorExponential.name_regular N (weightCoordinate a b) hN)
  let R := GaussianNameBounds.U positiveF (positiveData N a b)
  let S := GaussianNameBounds.U nameF (weightData N a b)
  have hrp := bounded_radius_mono_one (le_add_right R S) hp
  have hrn := bounded_radius_mono_one (le_congr (.eqRefl _) (add_comm S R) (le_add_right S R)) hn
  have close := GaussianRationalPowerDifference.power_distance_bound (positiveSample p N a b) (weightSample p N a b)
    (commonRadius N a b) two (unit p) b (unit_positive p) hrp hrn (cross_diagonal_at p (positive_cross N a b hN hb))
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p) close (sample_power_error p N a b hN hb)

theorem power_match (p K N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (power (ComplexQuarticVariation.weight K a b N) b)
      (power (positiveSample (positiveClock p N a b) N a b) b) one (pw (unit p) b) := by
  let k := comparisonBit p b
  let t := positiveClock p N a b
  have raw : Γ ⊢[PRAAx] distanceBounded (power (ComplexQuarticVariation.weight K a b N) b)
      (inversePower a N) one (unit k) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive K) (unit_positive k)
      (le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans (GaussianFastValueCut.query_budget b k)
        (GaussianBalancedRadiusArithmetic.unit_monotone _ _ hK)))
      (RawWeightPowerError.weight_power_error K a b N hb hN)
  have approx : Γ ⊢[PRAAx] distanceBounded (power (positiveSample t N a b) b) (inversePower a N) one (unit k) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive t) (unit_positive k)
      (le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianFastValueCut.query_budget (positivePowerCost N a b) k))
      (positive_power_error t N a b hN hb)
  have combined := distance_triangle_same _ _ _ _ _ _ (unit_positive k) raw
    (distance_symmetric _ _ _ _ (unit_positive k) approx)
  have units : Γ ⊢[PRAAx] unit k ≐ pw (unit p) b*two :=
    (pw_succ two (p*b)).eqTrans (congrMul (pw_pow two p b).eqSymm (.eqRefl _))
  have pay : Γ ⊢[PRAAx] le ((one+one)*pw (unit p) b) (one*unit k) :=
    le_congr (by ipra_ring) (units.eqSymm.eqTrans (one_mul _).eqSymm) (le_refl (pw (unit p) b*two))
  exact distance_radius_mono _ _ _ _ one _ (unit_positive k) (pw_one_le (unit_positive p) b) pay combined

theorem positive_clock_later (p N a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le p (positiveClock p N a b) := by
  have h : Γ ⊢[PRAAx] le p (p*b) :=
    le_congr (Common.mul_one_right p) (.eqRefl _) (mul_le_mul_left p hb)
  exact le_trans (le_trans h (le_succ_self (p*b))) (le_add_right _ _)

theorem root_match (p K N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weight K a b N)
      (positiveSample (positiveClock p N a b) N a b) one (unit p) := by
  let t := positiveClock p N a b
  have hcanonical := GaussianRationalHorner.canonical_congr (Γ := Γ)
    (GaussianExponentialRealPart.square_sample
      nameF t (weightData N a (b*two))) (RationalGaussianEmbedding.embed_canonical _)
  exact GaussianNonnegativePowerDistance.inverse_unit_power_distance _ _ b (unit p)
    (ofGaussian_canonical _ _ (unit_positive K)) hcanonical (raw_weight_positive K a b N)
    (sample_positive t N a b) hb (unit_positive p) (power_match p K N a b hN hb hK)

/-- The angle-independent weight in the original raw Dirichlet row
agrees quantitatively with the harmonic-mesh exponential at any later
named observation. -/
theorem raw_weight_against_later (p v K N a b : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hpv : Γ ⊢[PRAAx] le p v) (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weight K a b N) (weightSample v N a b)
      (num 3) (unit p) := by
  let t := positiveClock p N a b
  let P := unit p
  let S := unit t
  let T := unit v
  have hPS : Γ ⊢[PRAAx] le P S :=
    GaussianBalancedRadiusArithmetic.unit_monotone p t (positive_clock_later p N a b hb)
  have hPT : Γ ⊢[PRAAx] le P T := GaussianBalancedRadiusArithmetic.unit_monotone p v hpv
  have close := cross_at positiveF nameF (positiveData N a b) (weightData N a b) t v (positive_cross N a b hN hb)
  have budget : Γ ⊢[PRAAx] le ((S+T)*P) (two*(S*T)) :=
    le_congr (by ipra_ring) (by ipra_ring)
      (add_le_add₂ (mul_le_mul_left S hPT) (mul_le_mul_left T hPS))
  have later := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive t) (unit_positive v))
    (unit_positive p) budget close
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) (root_match p K N a b hN hb hK) later)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterRealWeightAgreement
