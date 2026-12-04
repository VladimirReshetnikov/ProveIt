import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorWeightedCommonMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedGaussianResidual
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference

/-! # Exact signed contour assembly by returned root occurrence -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootSignedAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr reverse_difference)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFubini (columnSumBody column_sum_at)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (retained_fold_eq_of_guard)
open RetainedHorizontalContourClearance (heightGuard horizontal_fold_of_clearance)
open RetainedLeftContourClearance (left_denominator_guard)
open RetainedVerticalContourClearance (realGuard)
open RetainedRectangleAntiderivative (signed)
open RetainedRightContourRootSum (foldData rootCell perRootFold retained_right_height)
open RetainedRegularContourColumns (weightedColumn windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedSignedGaussianResidual (edgeSum)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def column : PTm 2 := columnSumBody rootCell
private def pairedColumns : PTm 2 := differenceBody column column

def signedBody : PTm 2 := differenceBody pairedColumns pairedColumns

def signedData (K y h J S L U Hg R : PTm n) : PTm n :=
  let W := rowCount S L
  let T := two*U
  let b := pairT W (foldData R (RetainedHorizontalContourFold.queryRows J S L zero U)
    (RetainedHorizontalContourFold.weightRows K y h S L zero U))
  let t := pairT W (foldData R (RetainedHorizontalContourFold.queryRows J S L U zero)
    (RetainedHorizontalContourFold.weightRows K y h S L U zero))
  let r := pairT T (foldData R (windowQueries J S Hg U) (windowWeights K y h S Hg U))
  let l := pairT T (foldData R (RetainedLeftContourFold.queryRows J S L U)
    (RetainedLeftContourFold.weightRows K y h S L U))
  pairT (pairT b t) (pairT l r)

ipra_subst signedData [two]

private theorem signed_ratio (a b c d : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub a b) (qsub d c) ≐ signed a b c d :=
  (qadd_congr (.eqRefl _) (reverse_difference d c).eqSymm).eqTrans
    (qadd_associative (qsub a b) c (GaussianRationalMetric.qnegative d)).eqSymm

/-- Read the actual signed contour column at a returned occurrence. -/
theorem signed_body_at (K y h J S L U Hg R i : PTm n) :
    Γ ⊢[PRAAx] inst2 signedBody i (signedData K y h J S L U Hg R) ≐ weightedColumn K y h J S L U Hg R i := by
  let W := rowCount S L
  let T := two*U
  let BV := foldData R (RetainedHorizontalContourFold.queryRows J S L zero U)
    (RetainedHorizontalContourFold.weightRows K y h S L zero U)
  let TV := foldData R (RetainedHorizontalContourFold.queryRows J S L U zero)
    (RetainedHorizontalContourFold.weightRows K y h S L U zero)
  let RV := foldData R (windowQueries J S Hg U) (windowWeights K y h S Hg U)
  let LV := foldData R (RetainedLeftContourFold.queryRows J S L U) (RetainedLeftContourFold.weightRows K y h S L U)
  have b := column_sum_at (Γ := Γ) rootCell i W BV
  have t := column_sum_at (Γ := Γ) rootCell i W TV
  have l := column_sum_at (Γ := Γ) rootCell i T LV
  have r := column_sum_at (Γ := Γ) rootCell i T RV
  have p := (difference_body_at column column i (pairT W BV) (pairT W TV)).eqTrans (qsub_congr b t)
  have q := (difference_body_at column column i (pairT T LV) (pairT T RV)).eqTrans (qsub_congr l r)
  exact ((difference_body_at pairedColumns pairedColumns i (pairT (pairT W BV) (pairT W TV))
    (pairT (pairT T LV) (pairT T RV))).eqTrans (qsub_congr p q)).eqTrans (signed_ratio _ _ _ _)

/-- Summing the signed columns gives the four literal edge folds, for
any stored root table and with the original edge orientations. -/
theorem signed_table_edges (K y h J S L U H R : PTm n) :
    let b := perRootFold R (RetainedHorizontalContourFold.queryRows J S L zero U)
      (RetainedHorizontalContourFold.weightRows K y h S L zero U) (rowCount S L)
    let t := perRootFold R (RetainedHorizontalContourFold.queryRows J S L U zero)
      (RetainedHorizontalContourFold.weightRows K y h S L U zero) (rowCount S L)
    let r := perRootFold R (windowQueries J S H U) (windowWeights K y h S H U) (two*U)
    let l := perRootFold R (RetainedLeftContourFold.queryRows J S L U)
      (RetainedLeftContourFold.weightRows K y h S L U) (two*U)
    Γ ⊢[PRAAx] sum signedBody (length R) (signedData K y h J S L U H R) ≐ signed b t r l := by
  intro b t r l
  let W := rowCount S L
  let T := two*U
  let BV := pairT W (foldData R (RetainedHorizontalContourFold.queryRows J S L zero U)
    (RetainedHorizontalContourFold.weightRows K y h S L zero U))
  let TV := pairT W (foldData R (RetainedHorizontalContourFold.queryRows J S L U zero)
    (RetainedHorizontalContourFold.weightRows K y h S L U zero))
  let RV := pairT T (foldData R (windowQueries J S H U) (windowWeights K y h S H U))
  let LV := pairT T (foldData R (RetainedLeftContourFold.queryRows J S L U)
    (RetainedLeftContourFold.weightRows K y h S L U))
  let N := length R
  have bt : Γ ⊢[PRAAx] sum pairedColumns N (pairT BV TV) ≐ qsub b t :=
    finite_sum_difference column column N BV TV
  have lr : Γ ⊢[PRAAx] sum pairedColumns N (pairT LV RV) ≐ qsub l r :=
    finite_sum_difference column column N LV RV
  exact (finite_sum_difference pairedColumns pairedColumns N (pairT BV TV) (pairT LV RV)).eqTrans
    ((qsub_congr bt lr).eqTrans (signed_ratio b t r l))

/-- At a successful split and cleared original contour, the four
original quotient folds sum exactly by distinct returned occurrence
indices, including repeated roots. -/
theorem original_edge_sum (K y h q ordinal J k Hg S L U G E : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hJ : Γ ⊢[PRAAx] le Hg (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hU : Γ ⊢[PRAAx] le U (S*Hg))
    (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E)
    (hs : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J k ≐ one) :
    let A := entry (block q) ordinal
    let R := roots (sndT A) q (fstT A) J k
    (Γ ⊢[PRAAx] heightGuard R S zero U G E) →
    (Γ ⊢[PRAAx] heightGuard R S U zero G E) →
    (Γ ⊢[PRAAx] realGuard R J L S G E) →
    (Γ ⊢[PRAAx] edgeSum K y h q ordinal J k Hg S L U ≐ sum signedBody (length R) (signedData K y h J S L U Hg R)) := by
  intro A R hb ht hl
  have b := horizontal_fold_of_clearance K y h q ordinal J k S L zero U G E hS hG hE hs hb
  have t := horizontal_fold_of_clearance K y h q ordinal J k S L U zero G E hS hG hE hs ht
  have r := retained_right_height K y h q ordinal J k S Hg U hq ho hS hJ hk hU hs
  have l := retained_fold_eq_of_guard q ordinal J k (RetainedLeftContourFold.queryRows J S L U)
    (RetainedLeftContourFold.weightRows K y h S L U) (two*U) hs
    (left_denominator_guard q ordinal J k S L U G E hS hG hE hs hl)
  exact (qsub_congr (qadd_congr (qsub_congr b t) r) l).eqTrans
    (signed_table_edges K y h J S L U Hg R).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootSignedAssembly
