import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRootSignedResidual
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianPolynomialCoefficientDifferences

/-! The signed contour correction splits over the literal four edge folds and the residue sum. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCorrectedContourEdges

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianNameArithmetic (sum_difference)
open GaussianFastValueCut (difference_identity)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianPolynomialCoefficientDifferences (scalar_scaled_difference)
open GaussianDominantPairAlgebra (radiusPoint)
open RetainedRectangleAntiderivative (signed)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution)
open RetainedRectangleResidueSampling (residueFold residueRow)
open RetainedRootSignedAssembly (signed_table_edges)
open RetainedRootSignedResidual (correctedTableValue tableValue pointValue)
open CharacterPiObservation (piSample)
open CharacterMachinPhaseAlgebra (twiceImaginary)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scale_difference (m a b : PTm n) :
    Γ ⊢[PRAAx] qmul m (qsub a b) ≐ qsub (qmul m a) (qmul m b) :=
  (scalar_scaled_difference m a b).eqSymm

private theorem scale_signed (m b t r l : PTm n) :
    Γ ⊢[PRAAx] qmul m (signed b t r l) ≐
      signed (qmul m b) (qmul m t) (qmul m r) (qmul m l) := by
  exact (scale_difference m _ l).eqTrans
    (qsub_congr ((qmul_add m (qsub b t) r).eqTrans (qadd_congr (scale_difference m b t) (.eqRefl _))) (.eqRefl _))

private theorem signed_difference (b t r l b' t' r' l' : PTm n) :
    Γ ⊢[PRAAx] qsub (signed b t r l) (signed b' t' r' l') ≐
      signed (qsub b b') (qsub t t') (qsub r r') (qsub l l') :=
  (difference_identity (qadd (qsub b t) r) l (qadd (qsub b' t') r') l').eqTrans
    (qsub_congr ((sum_difference (qsub b t) (qsub b' t') r r').eqTrans
      (qadd_congr (difference_identity b t b' t') (.eqRefl _))) (.eqRefl _))

/-- Reversing one selected column acts on each of its four sampled edge
contributions and its masked residue, with the same multiplier and clock. -/
theorem corrected_table_edges (v K y h J S X U F H R i : PTm n) :
    let T := F*S
    let X' := F*X
    let U' := F*U
    let W := rowCount T X'
    let M := two*U'
    let BV := RetainedHorizontalContourFold.queryRows J T X' zero U'
    let BW := RetainedHorizontalContourFold.weightRows K y h T X' zero U'
    let TV := RetainedHorizontalContourFold.queryRows J T X' U' zero
    let TW := RetainedHorizontalContourFold.weightRows K y h T X' U' zero
    let RV := windowQueries J T H U'
    let RW := windowWeights K y h T H U'
    let LV := RetainedLeftContourFold.queryRows J T X' U'
    let LW := RetainedLeftContourFold.weightRows K y h T X' U'
    let m := radiusPoint two one
    let phase := qmul twiceImaginary (piSample v)
    let correction (V weights N : PTm n) := qsub (perRootFold R V weights N)
      (qmul m (rootContribution R V weights N i))
    let residue := qsub (qmul (residueFold K y h J T X' U' R) phase)
      (qmul m (qmul (residueRow K y h J S X U (entry R i)) phase))
    Γ ⊢[PRAAx] correctedTableValue v K y h J S X U F H R i ≐
      qsub (signed (correction BV BW W) (correction TV TW W) (correction RV RW M) (correction LV LW M)) residue := by
  intro T X' U' W M BV BW TV TW RV RW LV LW m phase correction residue
  let b := perRootFold R BV BW W
  let t := perRootFold R TV TW W
  let r := perRootFold R RV RW M
  let l := perRootFold R LV LW M
  let b' := rootContribution R BV BW W i
  let t' := rootContribution R TV TW W i
  let r' := rootContribution R RV RW M i
  let l' := rootContribution R LV LW M i
  let a := qmul (residueFold K y h J T X' U' R) phase
  let e := qmul (residueRow K y h J S X U (entry R i)) phase
  have table : Γ ⊢[PRAAx] tableValue v K y h J T X' U' H R ≐ qsub (signed b t r l) a :=
    qsub_congr (signed_table_edges K y h J T X' U' H R) (.eqRefl _)
  have column : Γ ⊢[PRAAx] qmul m (pointValue v K y h J S X U F H R i) ≐
      qsub (signed (qmul m b') (qmul m t') (qmul m r') (qmul m l')) (qmul m e) :=
    (scale_difference m (signed b' t' r' l') e).eqTrans (qsub_congr (scale_signed m b' t' r' l') (.eqRefl _))
  exact (qsub_congr table column).eqTrans
    ((difference_identity (signed b t r l) a (signed (qmul m b') (qmul m t') (qmul m r') (qmul m l')) (qmul m e)).eqTrans
      (qsub_congr (signed_difference b t r l (qmul m b') (qmul m t') (qmul m r') (qmul m l')) (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCorrectedContourEdges
