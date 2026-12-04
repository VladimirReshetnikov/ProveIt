import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRootSignedResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourAppendPoint
import IPRADerivations.Analysis.Names.Order.GaussianFastValueCut
import IPRADerivations.Analysis.Polynomials.Coefficients.Operations.GaussianPolynomialCoefficientDifferences

/-! The signed contour correction splits over the literal four edge folds and the residue sum. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCorrectedContourEdges

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length append_left)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalFubini (columnBody column_entry columnSumBody column_sum_at)
open GaussianRationalReciprocal (reciprocal)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianNameArithmetic (sum_difference)
open GaussianFastValueCut (difference_identity)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianPolynomialCoefficientDifferences (scalar_scaled_difference)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one)
open RetainedRectangleAntiderivative (signed)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (perRootFold rootContribution rootCell foldData subst_foldData cell_at)
open RetainedContourAppendPoint (appendPoint subst_appendPoint append_point_length)
open RetainedRectangleResidueSampling (residueFold residueRow)
open RetainedRootSignedAssembly (signed_table_edges)
open RetainedRootSignedResidual (correctedTableValue tableValue pointValue)
open CharacterPiObservation (piSample)
open CharacterMachinPhaseAlgebra (twiceImaginary)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem old_column_of_append (R P V W M i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] rootContribution (appendPoint R P) V W M i ≐ rootContribution R V W M i := by
  let Q := appendPoint R P
  let t := columnBody rootCell
  let d := pairT i (foldData Q V W)
  let e := pairT i (foldData R V W)
  refine GaussianRationalFiniteSum.sum_congr_bounded t t M d e (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh M) :: Γ.map Fm.shift
  let Q' := appendPoint (sh R) (sh P)
  have live : Δ ⊢[PRAAx] lt (sh i) (length (sh R)) := by
    simpa only [Δ,sh,Syn.shift,subst_length] using (Order.shift_lt hi).wk
  have same : Δ ⊢[PRAAx] entry Q' (sh i) ≐ entry (sh R) (sh i) := append_left live
  have recip : Δ ⊢[PRAAx] reciprocal (qsub (entry (sh V) j) (entry Q' (sh i))) ≐
      reciprocal (qsub (entry (sh V) j) (entry (sh R) (sh i))) := by
    ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [.eqRefl _,same]
  have l := (column_entry (Γ := Δ) rootCell j (sh i) (foldData Q' (sh V) (sh W))).eqTrans
    (cell_at Q' (sh V) (sh W) j (sh i))
  have r := (column_entry (Γ := Δ) rootCell j (sh i) (foldData (sh R) (sh V) (sh W))).eqTrans
    (cell_at (sh R) (sh V) (sh W) j (sh i))
  simpa only [Δ,sh,j,t,d,e,Q,Q',Syn.shift,subst_pairT,subst_foldData,subst_appendPoint] using
    l.eqTrans ((qmul_congr (.eqRefl _) recip).eqTrans r.eqSymm)

/-- Appending a selected point adds its one literal mesh column. -/
theorem per_root_fold_append (R P V W M : PTm n) :
    let Q := appendPoint R P
    Γ ⊢[PRAAx] perRootFold Q V W M ≐
      qadd (perRootFold R V W M) (rootContribution Q V W M (length R)) := by
  intro Q
  let t := columnSumBody rootCell
  let nR := length R
  let d := pairT M (foldData Q V W)
  let e := pairT M (foldData R V W)
  have initial : Γ ⊢[PRAAx] sum t nR d ≐ sum t nR e := by
    refine GaussianRationalFiniteSum.sum_congr_bounded t t nR d e (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (length (sh R)) :: Γ.map Fm.shift
    let Q' := appendPoint (sh R) (sh P)
    have l := column_sum_at (Γ := Δ) rootCell i (sh M) (foldData Q' (sh V) (sh W))
    have r := column_sum_at (Γ := Δ) rootCell i (sh M) (foldData (sh R) (sh V) (sh W))
    simpa only [Δ,sh,i,t,nR,d,e,Q,Q',Syn.shift,subst_length,subst_pairT,subst_foldData,subst_appendPoint] using
      l.eqTrans ((old_column_of_append (sh R) (sh P) (sh V) (sh W) (sh M) i Prf.hyp0).eqTrans r.eqSymm)
  exact (sum_index_congr t (append_point_length R P) (.eqRefl d)).eqTrans
    ((GaussianRationalFiniteSum.sum_succ t nR d).eqTrans (qadd_congr initial (column_sum_at rootCell nR M (foldData Q V W))))

/-- The actual sign correction subtracts the single appended column
from the sum on the unchanged original table. -/
theorem corrected_appended_edge (R P V W M : PTm n) :
    let Q := appendPoint R P
    let c := rootContribution Q V W M (length R)
    Γ ⊢[PRAAx] qsub (perRootFold Q V W M) (qmul (radiusPoint two one) c) ≐
      qsub (perRootFold R V W M) c := by
  intro Q c
  have twoRead : Γ ⊢[PRAAx] radiusPoint two one ≐ qadd (radiusPoint one one) (radiusPoint one one) :=
    (radius_congr (by ipra_ring) (.eqRefl one)).eqTrans (radius_add_same one one one (le_refl one)).eqSymm
  have single : Γ ⊢[PRAAx] qmul c (radiusPoint one one) ≐ c :=
    (qmul_congr (.eqRefl c) radius_one).eqTrans (qmul_one_right c (sum_canonical _ _ _))
  have double : Γ ⊢[PRAAx] qmul (radiusPoint two one) c ≐ qadd c c :=
    (qmul_commutative _ c).eqTrans ((qmul_congr (.eqRefl c) twoRead).eqTrans
      ((qmul_add c _ _).eqTrans (qadd_congr single single)))
  exact (qsub_congr (per_root_fold_append R P V W M) double).eqTrans
    (sum_difference_cancel_right (perRootFold R V W M) c c)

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
