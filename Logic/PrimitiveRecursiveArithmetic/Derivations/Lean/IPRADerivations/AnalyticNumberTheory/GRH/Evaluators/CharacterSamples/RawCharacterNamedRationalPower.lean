import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedAnchorExponential
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianBoundedIntegerExponentialSample

/-!
# Denominator-cleared power of the rational harmonic exponential

At coordinate a/b with b positive, the b-th power of the actual harmonic
exponential sample approximates the exact reciprocal power N^(-a).
The computed observation clock pays the entire power error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedRationalPower

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (scale oneCode)
open GaussianBoundedIntegerExponentialSample (sampleBudget)
open GaussianBoundedIntegerExponentialStages (expF expData)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianGammaCanonicalExponent (constantF constant_regular constant_at)
open GaussianGammaEulerShift (negativeLogData negative_log_regular)
open GaussianGammaFiniteApproximantName (logExponentF exponential_input)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul represents_congr canonical_unique)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents)
open GaussianRationalReciprocal (power)
open RawCharacterNamedAnchorExponential (exponentF exponentData exponent_regular nameF data name_regular inversePower anchor_exponential)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightCoordinate (a b : PTm n) : PTm n := radiusPoint a b
def weightData (N a b : PTm n) : PTm n := data N (weightCoordinate a b)
def weightSample (p N a b : PTm n) : PTm n := ap2 nameF p (weightData N a b)
def exponentRadius (N a b : PTm n) : PTm n := GaussianNameBounds.U exponentF
  (exponentData N (weightCoordinate a b))
def powerCost (N a b : PTm n) : PTm n :=
  sampleBudget b b (exponentRadius N a b) (GaussianNameBounds.U nameF (weightData N a b)) two+two
def powerClock (p N a b : PTm n) : PTm n := GaussianFastValueCut.exponent (powerCost N a b) p

private theorem denominator_times_coordinate (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (weightCoordinate a b) (naturalPoint b) ≐ naturalPoint a := by
  let u := radiusNumerator a
  let v := scale b oneCode
  let w := scale a oneCode
  have product := GaussianRationalHorner.qmul_represents _ _ _ _ _ _ hb (le_refl one)
    (radius_represents a b hb) (natural_point_represents b)
  have target := GaussianRationalSyntheticDivision.rescale_to (Γ := Γ) (naturalPoint a) w one b (b*one)
    (natural_point_represents a) (by ipra_ring)
  have same : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (ComplexLogarithmRemainder.mul u v) (scale b w) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [u,v,w,radiusNumerator,GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,
        GaussianRootAlgebra.re_scale,GaussianRootAlgebra.im_scale,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,
        ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat] <;>
      ipra_simps <;> ring
  exact canonical_unique _ _ _ _ (GaussianRationalHorner.qmul_canonical _ _)
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))
    (GaussianRationalHorner.positive_product _ _ hb (le_refl one))
    (represents_congr (.eqRefl _) same (.eqRefl _) product) target

private theorem scaled_exponent (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNamedNaturalScale.nameF exponentF) exponentF
      (GaussianNamedNaturalScale.data b b (exponentData N (weightCoordinate a b))) (exponentData N (naturalPoint a)) := by
  let z := weightCoordinate a b
  let t := naturalPoint b
  let x := negativeLogData N
  let y := exponentData N z
  let L := logExponentF
  have hL := negative_log_regular N hN
  have hz := constant_regular (Γ := Γ) z
  have ht := constant_regular (Γ := Γ) t
  have hy := exponent_regular N z hN
  have scales := GaussianNaturalScaleProductName.scale_product_cross exponentF b b
    (exponentRadius N a b) y (exponential_input _ _ hy) (le_refl b)
  have comm := GaussianNameRingLaws.multiply_commutative constantF exponentF t y ht hy
  have assoc := GaussianNameRingLaws.multiply_associative L constantF constantF x z t hL hz ht
  have coef := cross_trans _ _ _ _ _ _
    (GaussianGammaWeierstrassApproximant.constant_product_cross z t)
    (GaussianGammaWeierstrassApproximant.constant_data_cross _ _ (denominator_times_coordinate a b hb))
  have last := GaussianGammaAdjacentCutoff.multiply_cross L L (multiplyF constantF constantF) constantF
    x x (multiplyData constantF constantF z t) (naturalPoint a) hL hL
    (multiply_fast _ _ _ _ hz ht) (constant_regular _) (cross_refl _ _ hL) coef
  exact cross_trans _ _ _ _ _ _ scales (cross_trans _ _ _ _ _ _ comm (cross_trans _ _ _ _ _ _ assoc last))

theorem scaled_exponential (N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent (expF exponentF) constantF
      (expData b b (exponentRadius N a b) (exponentData N (weightCoordinate a b))) (inversePower a N) := by
  let y := exponentData N (weightCoordinate a b)
  let h := exponential_input _ _ (exponent_regular N (weightCoordinate a b) hN)
  have scaledInput := GaussianNamedNaturalScale.exponential_input exponentF b b (exponentRadius N a b) y h (le_refl b)
  have anchorInput := exponential_input _ _ (exponent_regular N (naturalPoint a) hN)
  have relate := GaussianExponentialRadiusIndependence.independent_radii_proper _ _ _ _ _ _
    scaledInput anchorInput (scaled_exponent N a b hN hb)
  exact cross_trans _ _ _ _ _ _ relate (anchor_exponential N a hN)

theorem sample_power_error (p N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (power (weightSample p N a b) b) (inversePower a N) (powerCost N a b) (unit p) := by
  let R := exponentRadius N a b
  let y := exponentData N (weightCoordinate a b)
  let c := weightSample p N a b
  let A := GaussianNameBounds.U nameF (weightData N a b)
  have h := exponential_input _ _ (exponent_regular N (weightCoordinate a b) hN)
  have hc := GaussianNameBounds.sample_bound nameF (weightData N a b) p (name_regular N (weightCoordinate a b) hN)
  have step := GaussianBoundedIntegerExponentialSample.one_cross exponentF b R y h hb
  have error := GaussianBoundedIntegerExponentialSample.prefix_error exponentF p b b R y c A two h hc
    (cross_diagonal_at p step) (le_refl b)
  have exactAt := distance_congr (.eqRefl _) (constant_at p (inversePower a N)) (.eqRefl _) (.eqRefl _)
    (cross_diagonal_at p (scaled_exponential N a b hN hb))
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (distance_symmetric _ _ _ _ (unit_positive p) error) exactAt

theorem scheduled_sample_power_error (p N a b : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] distanceBounded (power (weightSample (powerClock p N a b) N a b) b)
      (inversePower a N) one (unit p) :=
  distance_radius_mono _ _ _ _ _ _ (unit_positive _) (unit_positive p)
    (le_congr (.eqRefl _) (one_mul _).eqSymm (GaussianFastValueCut.query_budget (powerCost N a b) p))
    (sample_power_error (powerClock p N a b) N a b hN hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedRationalPower
