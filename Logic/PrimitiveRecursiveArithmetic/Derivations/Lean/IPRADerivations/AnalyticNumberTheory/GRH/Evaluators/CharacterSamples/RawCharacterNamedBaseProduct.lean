import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterHarmonicExponentialReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrecision
import IPRADerivations.Analysis.Beta.Endpoints.Upper.GaussianBetaUpperPowerCancellation
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmProduct

/-!
# Multiplication of the original Dirichlet row weights

Transport the positive-rational harmonic logarithm product through the
original denominator-one clock. The resulting integer logarithm product
applies to the literal complex exponential name used by every raw
Dirichlet row, with each input retaining its own exponential radius.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedBaseProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaEulerShift (negativeLogData negative_log_regular)
open GaussianGammaFiniteApproximantName (logF logExponentF log_regular exponential_input)
open GaussianNameArithmetic (addF addData add_fast add_equivalent multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans cross_data_congr cross_diagonal_at cross_to_diagonal)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianNameRingLaws (right_distributive)
open GaussianRationalHorner (qadd_canonical)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_triangle_same distance_congr)
open RawCharacterNamedAnchorExponential (exponentF exponentData data nameF name_regular exponent_regular)
open RawCharacterWeightedPhaseAgreement (coordinate)
open RawCharacterRealWeightAgreement (rawClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal integer harmonic logarithm obeys the multiplication law. -/
theorem integer_log_product (N M : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] crossEquivalent logF (addF logF logF) (N*M) (addData N M) := by
  let f := GaussianHarmonicLogarithmName.nameF
  let D : PTm n → PTm n → PTm n := GaussianHarmonicLogarithmName.data
  have hsN : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source N one := .andI hN (le_refl one)
  have hsM : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source M one := .andI hM (le_refl one)
  have hP := GaussianRationalHorner.positive_product N M hN hM
  have hSource : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source (N*M) one := .andI hP (le_refl one)
  have bridge (a : PTm n) (ha : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a one) :=
    cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (GaussianHarmonicLogarithmName.cross_original a one ha))
      (GaussianBetaUpperPowerCancellation.rational_log_integer a ha.andE₁)
  have product := GaussianHarmonicLogarithmProduct.logarithm_product N one M one (.andI hsN hsM)
  have atOne : Γ ⊢[PRAAx] D (N*M) (one*one) ≐ D (N*M) one := congrPairT (.eqRefl _) (one_mul one)
  have fromProduct := cross_data_congr f (addF f f) _ _ _ _ atOne (.eqRefl _) product
  have across := add_equivalent f logF f logF (D N one) N (D M one) M
    (GaussianHarmonicLogarithmName.name_regular N one hsN) (log_regular N hN)
    (GaussianHarmonicLogarithmName.name_regular M one hsM) (log_regular M hM)
    (cross_to_diagonal _ _ _ _ (bridge N hsN)) (cross_to_diagonal _ _ _ _ (bridge M hsM))
  exact cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (bridge (N*M) hSource))
    (cross_trans _ _ _ _ _ _ fromProduct across)

private theorem negative_log_product (N M : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] crossEquivalent logExponentF (addF logExponentF logExponentF)
      (negativeLogData (N*M)) (addData (negativeLogData N) (negativeLogData M)) := by
  let a : PTm n := minusOne
  have hc := constant_regular (Γ := Γ) a
  have hn := log_regular N hN
  have hm := log_regular M hM
  have hnm := add_fast logF logF N M hn hm
  have first := multiply_cross logF (addF logF logF) constantF constantF (N*M) (addData N M) a a
    (log_regular _ (GaussianRationalHorner.positive_product N M hN hM)) hnm hc hc
    (integer_log_product N M hN hM) (cross_refl _ _ hc)
  exact cross_trans _ _ _ _ _ _ first (right_distributive logF logF constantF N M a hn hm hc)

private theorem exponent_product (N M z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] crossEquivalent exponentF (addF exponentF exponentF)
      (exponentData (N*M) z) (addData (exponentData N z) (exponentData M z)) := by
  let x := negativeLogData N
  let y := negativeLogData M
  have hc := constant_regular (Γ := Γ) z
  have hn := negative_log_regular N hN
  have hm := negative_log_regular M hM
  have first := multiply_cross logExponentF (addF logExponentF logExponentF) constantF constantF
    (negativeLogData (N*M)) (addData x y) z z
    (negative_log_regular _ (GaussianRationalHorner.positive_product N M hN hM))
    (add_fast logExponentF logExponentF x y hn hm) hc hc
    (negative_log_product N M hN hM) (cross_refl _ _ hc)
  exact cross_trans _ _ _ _ _ _ first (right_distributive logExponentF logExponentF constantF x y z hn hm hc)

def productF : PR 2 := multiplyF nameF nameF
def productData (N M z : PTm n) : PTm n := multiplyData nameF nameF (data N z) (data M z)

ipra_subst productData [RawCharacterNamedAnchorExponential.subst_data]

/-- The original exponential names at independently sampled positive
integer bases satisfy the exact multiplication law in the object theory. -/
theorem named_product (N M z : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] crossEquivalent nameF productF (data (N*M) z) (productData N M z) := by
  have hP := GaussianRationalHorner.positive_product N M hN hM
  exact cross_symm _ _ _ _
    (GaussianGammaFoldedApproximantBalance.exponential_product_equivalent exponentF exponentF exponentF
      _ _ _ _ _ _
      (exponential_input _ _ (exponent_regular N z hN)) (exponential_input _ _ (exponent_regular M z hM))
      (exponential_input _ _ (exponent_regular (N*M) z hP))
      (cross_symm _ _ _ _ (exponent_product N M z hN hM)))

/-- The literal rounded-root and phase product reads back to the
unfactored name with an error independent of the row index. -/
theorem raw_against_named (p K N a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (ap2 nameF p (data N (coordinate a b tpos tneg den))) (num 14) (unit p) := by
  let z := coordinate a b tpos tneg den
  let f := RawCharacterWeightedPhaseAgreement.factoredF
  let x := RawCharacterWeightedPhaseAgreement.factoredData N zero a b tpos tneg den
  have row := RawCharacterHarmonicExponentialReading.weighted_phase_against_taylor_row_uniform
    p K N zero a b tpos tneg den hN hb hd hK
  have readback := RawCharacterHarmonicExponentialReading.factored_sample_at (Γ := Γ) p N zero a b tpos tneg den
  have grouped : Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (ap2 f p x) (num 12) (unit p) :=
    distance_congr (.eqRefl _) readback.eqSymm (.eqRefl _) (.eqRefl _) row
  have base := RawCharacterNamedAnchorExponential.anchor_factorization N zero z hN (qadd_canonical _ _)
  have aligned := cross_diagonal_at p (cross_symm _ _ _ _ base)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) grouped aligned)

open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (bounded)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono_den norm_from_distance_same)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianNameArithmetic (multiply_at multiplyModulus product_distance)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)

def productClock (p N M z : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus nameF nameF (data N z) (data M z)) p

ipra_subst productClock [RawCharacterNamedAnchorExponential.subst_data]

theorem product_readback (p N M z : PTm n) : Γ ⊢[PRAAx]
    ap2 productF p (productData N M z) ≐
      qmul (ap2 nameF (productClock p N M z) (data N z)) (ap2 nameF (productClock p N M z) (data M z)) :=
  (multiply_at nameF nameF (data N z) (data M z) p).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))

private theorem raw_bound (p K N a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (weightedPhase K p a b tpos tneg den N) (num 3) one :=
  bounded_radius_mono _ _ _ _ _ (unit_positive K) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
      (mul_le_mul_left (num 3) (rw_le K a b N))) (weighted_phase_bound K p a b tpos tneg den N (.andI hN hden))

private theorem raw_clock_mono {p t b : PTm n} (h : Γ ⊢[PRAAx] le p t) :
    Γ ⊢[PRAAx] le (rawClock p b) (rawClock t b) := by
  unfold rawClock RawCharacterRealWeightAgreement.comparisonBit GaussianFastValueCut.exponent
  have hp := mul_le_mul_right b h
  have hs := le_congr (succ_eq_add_one (p*b)).eqSymm (succ_eq_add_one (t*b)).eqSymm
    (add_le_add₂ hp (le_refl one))
  exact add_le_add₂ hs (le_refl _)

/-- The original weighted phases themselves multiply up to one universal
dyadic error. The weight precision covers the product name's computed
input clock. All three reported raw phases use the requested precision. -/
theorem raw_product (p K N M a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (rawClock (productClock p N M (coordinate a b tpos tneg den)) b) K) :
    Γ ⊢[PRAAx] distanceBounded (weightedPhase K p a b tpos tneg den (N*M))
      (qmul (weightedPhase K p a b tpos tneg den N) (weightedPhase K p a b tpos tneg den M))
      (num 316) (unit p) := by
  let z := coordinate a b tpos tneg den
  let t := productClock p N M z
  let R (s X : PTm n) := weightedPhase K s a b tpos tneg den X
  let E (s X : PTm n) := ap2 nameF s (data X z)
  have ht : Γ ⊢[PRAAx] le p t := le_add_right p _
  have hu := GaussianExponentialReference.unit_monotone ht
  have ppos := unit_positive (Γ := Γ) p
  have hP := GaussianRationalHorner.positive_product N M hN hM
  have raw := raw_against_named p K (N*M) a b tpos tneg den hP hb hd (le_trans (raw_clock_mono ht) hK)
  have prod := cross_diagonal_at p (named_product N M z hN hM)
  have composed := distance_congr (.eqRefl _) (product_readback p N M z) (.eqRefl _) (.eqRefl _) prod
  have later (X : PTm n) (hX : Γ ⊢[PRAAx] le one X) :
      Γ ⊢[PRAAx] distanceBounded (R p X) (E t X) (num 15) (unit p) := by
    have rise := distance_symmetric _ _ _ _ ppos
      (RawCharacterPrecision.weighted_phase_later K p t a b tpos tneg den X hX ht)
    have close := distance_radius_mono_den ppos hu (raw_against_named t K X a b tpos tneg den hX hb hd hK)
    exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ ppos rise close)
  have hR := raw_bound p K M a b tpos tneg den hM hd
  have hE : Γ ⊢[PRAAx] bounded (E t N) (num 17) one := by
    have close := distance_radius_mono_den (le_refl one) (unit_positive t)
      (distance_symmetric _ _ _ _ (unit_positive t) (raw_against_named t K N a b tpos tneg den hN hb hd hK))
    exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (norm_from_distance_same (le_refl one) close (raw_bound t K N a b tpos tneg den hN hd))
  have mul := product_distance (R p N) (E t N) (R p M) (E t M) (num 15) (num 15) (unit p)
    (num 3) (num 17) ppos (later N hN) (later M hM) hR hE
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ ppos raw
      (distance_triangle_same _ _ _ _ _ _ ppos composed (distance_symmetric _ _ _ _ ppos mul)))

theorem named_product_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    ((le one (var 0) ⋏ le one (var 1)) ⟶
      crossEquivalent nameF productF (data ((var 0)*(var 1)) (var 2)) (productData (var 0) (var 1) (var 2))) :=
  closeUniv 3 (.impI (named_product _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterNamedBaseProduct
