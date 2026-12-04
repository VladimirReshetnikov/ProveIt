import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronSynchronousLogRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedPerronRatioExponential
import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedNonpositiveExponentialBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOppositeSignProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! Bound the original product of harmonic power names on the selected half-plane. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRatioSampleBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialRadiusIndependence (independent_radii_proper)
open GaussianExponentialReference (recode_fixed)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_fast multiply_at)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_refl cross_symm cross_diagonal_at)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalHorner (canonical qmul_canonical)
open GaussianRationalMetric (bounded qnegative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (canonical_axis_roundtrip)
open RationalGaussianRealPart (real_product)
open RationalOppositeSignProduct (multiply_nonpos_of_nonpos_of_nonneg multiply_nonpos_of_nonneg_of_nonpos)
open RawCharacterNamedAnchorExponential (nameF data)
open RetainedPerronRatioExponential
  (ratioF ratioData ratioExponentF ratioExponentData ratio_exponent_regular ratio_exponential_cross)
open RetainedPerronSynchronousLogRatio (coefficientF coefficientData coefficient_regular coefficient_cross
  coefficient_sign_at coefficient_axis_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def synchronizedExponentF : PR 2 := multiplyF coefficientF constantF
private def synchronizedExponentData (B N w : PTm n) : PTm n := multiplyData coefficientF constantF (coefficientData B N) w

private theorem exponent_regular (B N w : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN synchronizedExponentF (synchronizedExponentData B N w) :=
  multiply_fast _ _ _ _ (coefficient_regular B N hB hN) (constant_regular w)

private theorem exponent_cross (B N w : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent ratioExponentF synchronizedExponentF
      (ratioExponentData B N w) (synchronizedExponentData B N w) := by
  have actual := GaussianNamedDifference.name_regular _ _ B N
    (GaussianGammaFiniteApproximantName.log_regular _ hB) (GaussianGammaFiniteApproximantName.log_regular _ hN)
  have sync := coefficient_regular B N hB hN
  have cw := constant_regular (Γ := Γ) w
  exact GaussianGammaAdjacentCutoff.multiply_cross ratioF coefficientF constantF constantF (ratioData B N)
    (coefficientData B N) w w actual sync cw cw (cross_symm _ _ _ _ (coefficient_cross B N hB hN))
    (cross_refl _ _ cw)

private theorem exponent_real_at (B N w p : PTm n) :
    let t := exponent (multiplyModulus coefficientF constantF (coefficientData B N) w) p
    Γ ⊢[PRAAx] fstT (ap2 synchronizedExponentF p (synchronizedExponentData B N w)) ≐
      RationalArithmetic.multiply (fstT w) (fstT (ap2 coefficientF t (coefficientData B N))) := by
  intro t
  let d := ap2 coefficientF t (coefficientData B N)
  have exactPair := (multiply_at (Γ := Γ) coefficientF constantF (coefficientData B N) w p).eqTrans
    ((GaussianNameArithmetic.recode_congr (qmul_congr (.eqRefl d) (constant_at t w))).eqTrans
      (recode_fixed _ (qmul_canonical d w)))
  have ca := coefficient_axis_at (Γ := Γ) t B N
  have rd := qmul_congr (.eqRefl w) (canonical_axis_roundtrip d ca.andE₁ ca.andE₂).eqSymm
  exact (congrFst (exactPair.eqTrans ((qmul_commutative d w).eqTrans rd))).eqTrans (real_product w (fstT d))

private theorem exponent_nonpositive_at (B N w p : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (hw : Γ ⊢[PRAAx] if left then rationalLE (fstT w) (natCode zero) else rationalLE (natCode zero) (fstT w)) :
    Γ ⊢[PRAAx] rationalLE (fstT (ap2 synchronizedExponentF p (synchronizedExponentData B N w))) (natCode zero) := by
  let t := exponent (multiplyModulus coefficientF constantF (coefficientData B N) w) p
  have sign := coefficient_sign_at t B N hB hN
  apply rationalLE_congr (exponent_real_at B N w p).eqSymm (.eqRefl _)
  cases left
  · exact multiply_nonpos_of_nonneg_of_nonpos _ _ hw (sign.2 order)
  · exact multiply_nonpos_of_nonpos_of_nonneg _ _ hw (sign.1 order)

/-- The two actual named factors are bounded as one product. The sign of
the real coordinate selects the closure opposite to the sign of the
harmonic log ratio. The bound is independent of the physical vertex. -/
theorem ratio_product_sample_bound (p B N w : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (cw : Γ ⊢[PRAAx] canonical w)
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (hw : Γ ⊢[PRAAx] if left then rationalLE (fstT w) (natCode zero) else rationalLE (natCode zero) (fstT w)) :
    Γ ⊢[PRAAx] bounded (ap2 (multiplyF nameF nameF) p
      (multiplyData nameF nameF (data B (qnegative w)) (data N w))) (unit p+num 10) (unit p) := by
  let x := synchronizedExponentData B N w
  let R := GaussianNameBounds.U synchronizedExponentF x
  let y := ratioExponentData B N w
  let Q := GaussianNameBounds.U ratioExponentF y
  have input := exponential_input synchronizedExponentF x (exponent_regular B N w hB hN)
  have transport := independent_radii_proper ratioExponentF synchronizedExponentF Q R y x
    (exponential_input _ _ (ratio_exponent_regular B N w hB hN)) input (exponent_cross B N w hB hN)
  have cross := cross_trans _ _ _ _ _ _ (ratio_exponential_cross B N w hB hN cw) transport
  have sign := exponent_nonpositive_at B N w (exponent (GaussianRadiusExponentialLipschitzRate.factor R) p)
    left hB hN order hw
  have cap := GaussianNamedNonpositiveExponentialBound.named_bound_at synchronizedExponentF R x p input sign
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same (unit_positive p) (cross_diagonal_at p cross) cap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRatioSampleBound
