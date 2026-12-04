import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRightRegularCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorHorizontalRegularCells
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularColumnTolerance

/-! # Substitution for the exact mesh and regular polynomial programs -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRegularSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open RetainedHalfPlanePoleDisk (scaleDenominator contractionDenominator contractionNumerator inverseScale)
open RetainedKernelNumeratorPolynomial (degreeCount mesh phaseClock requiredClock)
open RawCharacterRealWeightAgreement (comparisonBit rawClock)
open RetainedKernelPolynomialComparison (reciprocalDepth)
open RetainedKernelNumeratorBuffer (affine powerBuffer)
open RetainedKernelPolynomialBuffer (reciprocalBuffer degree buffer)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedInteriorKernelCoordinates (rootAbscissa)
open RetainedInteriorRegularCells (rootPoint storedRegular)
open RetainedRightContourPrecision (windowQueries)
open RetainedRegularContourColumns (windowWeights)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalMetric (qsub qnegative)
open RetainedHorizontalContourGeometry (point)
open GaussianRationalCoefficientScaling (scaled)
open GaussianRationalGridCoefficientEquality (difference)
open GaussianRationalSumSegments (subst_segment)
open GaussianRationalL1 (rawDen rawGaussian)
open scoped Fm

variable {n : ℕ}

ipra_subst scaleDenominator [two]
ipra_subst contractionDenominator [two]
ipra_subst contractionNumerator
ipra_subst inverseScale [ComplexLogarithmRemainder.oneCode,ComplexLogarithmRemainder.subst_code,ZT.ofNat,ZT.subst]
ipra_subst comparisonBit
ipra_subst rawClock
ipra_subst degreeCount
ipra_subst mesh
ipra_subst phaseClock
ipra_subst requiredClock
ipra_subst reciprocalDepth
ipra_subst affine [GaussianRationalMonicReduction.subst_singleton,GaussianRationalHorner.subst_qzero,two]
ipra_subst powerBuffer [GaussianRationalPolynomialExponential.subst_polynomial,RawCharacterNamedAnchorExponential.inversePower,
  GaussianGammaEulerShiftLimit.reciprocalPoint]
namespace Numerator
ipra_subst RetainedKernelNumeratorBuffer.buffer [GaussianRationalGridCoefficientEquality.difference,
  GaussianRationalGridCoefficientEquality.negativePolynomial,GaussianRationalMatrixFiniteSums.minusOne]
end Numerator
ipra_subst windowQueries [subst_segment]
ipra_subst windowWeights [subst_segment]

@[simp] theorem subst_reciprocalBuffer {m : ℕ} (σ : Fin n → PTm m) (H N h : PTm n) :
    Syn.subst σ (reciprocalBuffer H N h) = reciprocalBuffer (Syn.subst σ H) (Syn.subst σ N) (Syn.subst σ h) := by
  let value {k : ℕ} (H N h : PTm k) :=
    let L := inverseScale H (num 4)
    let A := RetainedKernelGeometricBuffer.buffer (affine (qnegative L) qone) N
    let B := RetainedKernelGeometricBuffer.buffer (affine (qnegative L) (qsub qone L)) N
    scaled (difference A B N) (qmul (reciprocal (point h one zero zero)) L)
  change Syn.subst σ (value H N h) = value (Syn.subst σ H) (Syn.subst σ N) (Syn.subst σ h)
  simp [value,GaussianRationalGridCoefficientEquality.difference,
    GaussianRationalGridCoefficientEquality.negativePolynomial,GaussianRationalMatrixFiniteSums.minusOne]

ipra_subst degree
ipra_subst buffer

@[simp] theorem subst_strictInterior {m : ℕ} (σ : Fin n → PTm m) (J S L U r : PTm n) :
    (strictInterior J S L U r).subst σ =
      strictInterior (Syn.subst σ J) (Syn.subst σ S) (Syn.subst σ L) (Syn.subst σ U) (Syn.subst σ r) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [strictInterior,realPositive,realNegative,imagPositive,imagNegative,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im,two]

@[simp] theorem subst_rootPoint {m : ℕ} (σ : Fin n → PTm m) (J r : PTm n) :
    Syn.subst σ (rootPoint J r) = rootPoint (Syn.subst σ J) (Syn.subst σ r) := by
  have pos (u : ZT n) : Syn.subst σ u.pos = (u.subst σ).pos := rfl
  have neg (u : ZT n) : Syn.subst σ u.neg = (u.subst σ).neg := rfl
  simp [rootPoint,rootAbscissa,realPositive,realNegative,imagPositive,imagNegative,pos,neg,
    ComplexLogarithmRemainder.subst_re,ComplexLogarithmRemainder.subst_im]

ipra_subst storedRegular [two]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRegularSubstitution
