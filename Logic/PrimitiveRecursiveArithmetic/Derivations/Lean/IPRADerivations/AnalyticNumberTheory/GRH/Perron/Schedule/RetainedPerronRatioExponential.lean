import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterNamedAnchorExponential
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-! Combine the two actual Perron factors into the exponential of the
difference of their original harmonic logarithms. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRatioExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaFiniteApproximantName
  (logF logExponentF log_regular exponential_input exponentialInputData)
open GaussianGammaEulerShift (negativeLogData negative_log_regular)
open GaussianNameArithmetic (addF addData add_equivalent multiplyF multiplyData multiply_fast)
open GaussianNameRingLaws (negativeF negativeData negative_fast multiply_associative right_distributive)
open GaussianNameEquivalence (crossEquivalent cross_trans cross_symm cross_refl cross_to_diagonal)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalHorner (canonical)
open GaussianRationalMetric (qnegative)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianGammaWeierstrassApproximant (constant_product_cross constant_data_cross)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianMeshLogSign (original_log_negation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev ratioF : PR 2 := GaussianNamedDifference.nameF logF logF
abbrev ratioData (B N : PTm n) : PTm n := GaussianNamedDifference.data B N

def ratioExponentF : PR 2 := multiplyF ratioF constantF
def ratioExponentData (B N w : PTm n) : PTm n := multiplyData ratioF constantF (ratioData B N) w

def ratioExponentialF : PR 2 := GaussianRadiusExponentialName.nameF ratioExponentF
def ratioExponentialData (B N w : PTm n) : PTm n :=
  exponentialInputData ratioExponentF (ratioExponentData B N w)

theorem ratio_exponent_regular (B N w : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] pointCN ratioExponentF (ratioExponentData B N w) :=
  multiply_fast ratioF constantF (ratioData B N) w
    (GaussianNamedDifference.name_regular logF logF B N (log_regular B hB) (log_regular N hN))
    (constant_regular w)

private theorem reversed_coordinate (B w : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] crossEquivalent RawCharacterNamedAnchorExponential.exponentF (multiplyF logF constantF)
      (RawCharacterNamedAnchorExponential.exponentData B (qnegative w)) (multiplyData logF constantF B w) := by
  let u := qnegative w
  let c : PTm n := minusOne
  let F := multiplyF constantF constantF
  let d := multiplyData constantF constantF c u
  have log := log_regular B hB
  have cReg := constant_regular (Γ := Γ) c
  have uReg := constant_regular (Γ := Γ) u
  have assoc := multiply_associative logF constantF constantF B c u log cReg uReg
  have pullSign := (negative_as_minusOne u).eqSymm.eqTrans (negative_involution w hw)
  have regroup : Γ ⊢[PRAAx] crossEquivalent F constantF d w :=
    cross_trans _ _ _ _ _ _ (constant_product_cross c u) (constant_data_cross _ _ pullSign)
  exact cross_trans _ _ _ _ _ _ assoc
    (multiply_cross logF logF F constantF B B d w log log (multiply_fast _ _ _ _ cReg uReg)
      (constant_regular w) (cross_refl _ _ log) regroup)

private theorem unchanged_coordinate (N w : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent RawCharacterNamedAnchorExponential.exponentF
      (multiplyF (negativeF logF) constantF)
      (RawCharacterNamedAnchorExponential.exponentData N w)
      (multiplyData (negativeF logF) constantF (negativeData N) w) := by
  have wReg := constant_regular (Γ := Γ) w
  exact multiply_cross logExponentF (negativeF logF) constantF constantF
    (negativeLogData N) (negativeData N) w w (negative_log_regular N hN)
    (negative_fast logF N (log_regular N hN)) wReg wReg
    (original_log_negation N hN) (cross_refl _ _ wReg)

/-- The sum of the two actual source exponents is the common log
difference times the unchanged complex coordinate. -/
theorem ratio_exponent_cross (B N w : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) (hw : Γ ⊢[PRAAx] canonical w) :
    Γ ⊢[PRAAx] crossEquivalent
      (addF RawCharacterNamedAnchorExponential.exponentF RawCharacterNamedAnchorExponential.exponentF)
      ratioExponentF
      (addData (RawCharacterNamedAnchorExponential.exponentData B (qnegative w))
        (RawCharacterNamedAnchorExponential.exponentData N w)) (ratioExponentData B N w) := by
  let f := RawCharacterNamedAnchorExponential.exponentF
  let l := multiplyF logF constantF
  let r := multiplyF (negativeF logF) constantF
  let x := RawCharacterNamedAnchorExponential.exponentData B (qnegative w)
  let y := RawCharacterNamedAnchorExponential.exponentData N w
  let u := multiplyData logF constantF B w
  let v := multiplyData (negativeF logF) constantF (negativeData N) w
  have BReg := log_regular B hB
  have NReg := negative_fast logF N (log_regular N hN)
  have wReg := constant_regular (Γ := Γ) w
  have joined := add_equivalent f l f r x u y v
    (RawCharacterNamedAnchorExponential.exponent_regular B (qnegative w) hB)
    (multiply_fast _ _ _ _ BReg wReg)
    (RawCharacterNamedAnchorExponential.exponent_regular N w hN)
    (multiply_fast _ _ _ _ NReg wReg)
    (cross_to_diagonal _ _ _ _ (reversed_coordinate B w hB hw))
    (cross_to_diagonal _ _ _ _ (unchanged_coordinate N w hN))
  have factored := right_distributive logF (negativeF logF) constantF B (negativeData N) w BReg NReg wReg
  exact cross_trans _ _ _ _ _ _ joined (cross_symm _ _ _ _ factored)

/-- The original two exponential values agree with the common ratio
exponential at its own computed radius. -/
theorem ratio_exponential_cross (B N w : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N) (hw : Γ ⊢[PRAAx] canonical w) :
    let f := RawCharacterNamedAnchorExponential.nameF
    Γ ⊢[PRAAx] crossEquivalent (multiplyF f f) ratioExponentialF
      (multiplyData f f (RawCharacterNamedAnchorExponential.data B (qnegative w))
        (RawCharacterNamedAnchorExponential.data N w)) (ratioExponentialData B N w) :=
  GaussianGammaFoldedApproximantBalance.exponential_product_equivalent
    RawCharacterNamedAnchorExponential.exponentF RawCharacterNamedAnchorExponential.exponentF ratioExponentF
    _ _ _ _ _ _
    (exponential_input _ _ (RawCharacterNamedAnchorExponential.exponent_regular B (qnegative w) hB))
    (exponential_input _ _ (RawCharacterNamedAnchorExponential.exponent_regular N w hN))
    (exponential_input _ _ (ratio_exponent_regular B N w hB hN))
    (ratio_exponent_cross B N w hB hN hw)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronRatioExponential
