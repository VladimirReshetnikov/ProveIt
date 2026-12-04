import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterWeightedPhaseAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorCoefficientProgram

/-!
# Literal Taylor logarithm in the displaced harmonic exponential

The harmonic exponential at the displaced coordinate uses exactly the
negative logarithm observation of the original Taylor coefficient
program. The terms specify its actual mesh and Taylor truncation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterHarmonicExponentialReading

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_at)
open GaussianGammaEulerShift (negativeLogData)
open GaussianGammaFiniteApproximantName (logF logExponentF log_sample_at)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalHorner (ofGaussian qmul qmul_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialExponential (scalarSum)
open GaussianRationalSyntheticDivision (qmul_congr)
open QuarticTaylorCoefficientProgram (negativeLog)
open RawCharacterNamedAnchorExponential (exponentF exponentData nameF data inversePower)
open RawCharacterWeightedPhaseAgreement (factoredSample displacement rowCost weighted_phase_against_anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def taylorMinusOne : PTm n := ofGaussian (code ⟨zero,one⟩ (ZT.ofNat zero)) one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem minus_one_equal : Γ ⊢[PRAAx] (minusOne : PTm n) ≐ taylorMinusOne := by
  have eval : ConciseIPRA.PTm.ev Fin.elim0 (minusOne : PTm 0) =
      ConciseIPRA.PTm.ev Fin.elim0 (taylorMinusOne : PTm 0) := by decide
  have lhs := LeanProofs.IPRA.eval_ground (Γ := Γ) (minusOne : PTm 0) _ eval
  have rhs := LeanProofs.IPRA.eval_ground (Γ := Γ) (taylorMinusOne : PTm 0) _ rfl
  simpa only [GaussianRationalMatrixFiniteSums.subst_minusOne, taylorMinusOne,
    GaussianRationalHorner.subst_ofGaussian, ComplexLogarithmRemainder.subst_code,
    ZT.subst_ofNat, ZT.subst, ZT.ofNat, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using lhs.eqTrans rhs.eqSymm

def exponentClock (p N z : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus logExponentF constantF (negativeLogData N) z) p

def logClock (p N z : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus logF constantF N minusOne) (exponentClock p N z)

def radius (N z : PTm n) : PTm n := GaussianNameBounds.U exponentF (exponentData N z)
def meshClock (p N z : PTm n) : PTm n :=
  logClock (GaussianRadiusExponentialName.inputPrecision (radius N z) p) N z
def cutoff (p N z : PTm n) : PTm n := GaussianRadiusExponentialName.index (radius N z) p

private theorem negative_log_at (p N : PTm n) : Γ ⊢[PRAAx]
    ap2 logExponentF p (negativeLogData N) ≐
      negativeLog (GaussianFastValueCut.exponent (multiplyModulus logF constantF N minusOne) p) N := by
  let q := GaussianFastValueCut.exponent (multiplyModulus logF constantF N minusOne) p
  have e := GaussianNameArithmetic.multiply_at (Γ := Γ) logF constantF N minusOne p
  have exactInputs := qmul_congr (log_sample_at (Γ := Γ) q N)
    ((constant_at q minusOne).eqTrans minus_one_equal)
  have exactProduct := exactInputs.eqTrans (GaussianRationalPowerAlgebra.qmul_commutative _ _)
  exact e.eqTrans ((GaussianNameArithmetic.recode_congr exactProduct).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))

theorem exponent_at (p N z : PTm n) : Γ ⊢[PRAAx]
    ap2 exponentF p (exponentData N z) ≐ qmul (negativeLog (logClock p N z) N) z := by
  have e := GaussianNameArithmetic.multiply_at (Γ := Γ) logExponentF constantF (negativeLogData N) z p
  have same := qmul_congr (negative_log_at (Γ := Γ) (exponentClock p N z) N)
    (constant_at (exponentClock p N z) z)
  exact e.eqTrans ((GaussianNameArithmetic.recode_congr same).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))

theorem exponential_at (p N z : PTm n) : Γ ⊢[PRAAx]
    ap2 nameF p (data N z) ≐ scalarSum (qmul (negativeLog (meshClock p N z) N) z) (cutoff p N z) :=
  (GaussianRadiusExponentialName.sample_at exponentF (radius N z) p (exponentData N z)).eqTrans
    (GaussianRationalFiniteSum.sum_index_congr _ (.eqRefl _)
      (exponent_at (GaussianRadiusExponentialName.inputPrecision (radius N z) p) N z))

def anchorClock (p N A z : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus constantF nameF (inversePower A N) (data N z)) p

def anchorTaylorRow (p N A z : PTm n) : PTm n :=
  let t := anchorClock p N A z
  qmul (inversePower A N) (scalarSum (qmul (negativeLog (meshClock t N z) N) z) (cutoff t N z))

theorem anchor_sample_at (p N A z : PTm n) :
    Γ ⊢[PRAAx] ap2 (GaussianNameArithmetic.multiplyF constantF nameF) p
      (GaussianNameArithmetic.multiplyData constantF nameF (inversePower A N) (data N z)) ≐
      anchorTaylorRow p N A z := by
  let t := anchorClock p N A z
  let c := inversePower A N
  have read := GaussianNameArithmetic.multiply_at (Γ := Γ) constantF nameF c (data N z) p
  have values := qmul_congr (constant_at (Γ := Γ) t c) (exponential_at t N z)
  exact read.eqTrans ((GaussianNameArithmetic.recode_congr values).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _)))

theorem factored_sample_at (p N A a b tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] factoredSample p N A a b tpos tneg den ≐
      anchorTaylorRow p N A (displacement A a b tpos tneg den) :=
  anchor_sample_at p N A (displacement A a b tpos tneg den)

/-- An original weighted raw row compared directly with a finite
Taylor row at its computed mesh and degree. -/
theorem weighted_phase_against_taylor_row (p K N A a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (anchorTaylorRow p N A (displacement A a b tpos tneg den)) (rowCost N a b tpos tneg den) (unit p) :=
  GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (factored_sample_at p N A a b tpos tneg den)
    (.eqRefl _) (.eqRefl _) (weighted_phase_against_anchor p K N A a b tpos tneg den hN hb hK)

/-- Uniform 12/2^p error for the original raw weighted phase, with no
bound on the row number or the sizes of the ordinate numerators. -/
theorem weighted_phase_against_taylor_row_uniform (p K N A a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] le (RawCharacterRealWeightAgreement.rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (anchorTaylorRow p N A (displacement A a b tpos tneg den)) (num 12) (unit p) := by
  let x := RawCharacterNamedRationalPower.weightData N a b
  let y := ComplexPhase.data N tpos tneg den
  let t := GaussianFastValueCut.exponent (multiplyModulus nameF ComplexPhase.nameF x y) p
  let w := ComplexQuarticVariation.weight K a b N
  let v := RawCharacterNamedRationalPower.weightSample t N a b
  let φ := ComplexPhase.sample t N tpos tneg den
  let ψ := ComplexPhase.sample p N tpos tneg den
  have hp : Γ ⊢[PRAAx] le p t := le_add_right _ _
  have scalar := RawCharacterRealWeightAgreement.raw_weight_against_later p t K N a b hN hb hp hK
  have phase := ComplexPhase.later_error p t N tpos tneg den hN hp
  have cap : Γ ⊢[PRAAx] bounded w one one := by
    apply GaussianCoefficientNameBounds.bounded_radius_mono w _ (unit K) one one
      (unit_positive K) (le_refl one) _ (ComplexQuarticVariation.weight_bound K a b N)
    exact le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (rw_le K a b N)
  have cmp := GaussianNameArithmetic.product_distance v w φ ψ (num 3) one (unit p) (num 3) one (unit_positive p)
    (distance_symmetric _ _ _ _ (unit_positive p) scalar) phase
    (ComplexPhaseMagnitude.sample_bound_three t N tpos tneg den (.andI hN hd)) cap
  have read := (GaussianNameArithmetic.multiply_at (Γ := Γ) nameF ComplexPhase.nameF x y p).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))
  have direct : Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (ap2 (GaussianNameArithmetic.multiplyF nameF ComplexPhase.nameF) p
        (GaussianNameArithmetic.multiplyData nameF ComplexPhase.nameF x y)) (num 10) (unit p) :=
    distance_congr (.eqRefl _) read.eqSymm (by ipra_ring) (.eqRefl _)
      (distance_symmetric _ _ _ _ (unit_positive p) cmp)
  have factorized := GaussianNameEquivalence.cross_diagonal_at p
    (RawCharacterWeightedPhaseAgreement.factorization N A a b tpos tneg den hN)
  exact distance_congr (.eqRefl _) (factored_sample_at p N A a b tpos tneg den) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) direct factorized)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterHarmonicExponentialReading
