import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorWeightedPole

/-! # Exact regular and constant-pole terms of the original signed contour -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRegularContourColumns

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalFiniteSum (add_shuffle)
open GaussianNameArithmetic (sum_difference)
open GaussianRationalSumSegments (segment)
open RetainedRightContourRootSum (contourStep rootContribution)
open RetainedRightContourPrecision (windowQueries)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRectangleAntiderivative (signed)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedContourPoleDecomposition (regularContribution root_contribution_split)
open RetainedInteriorWeightedPole (horizontalStep originalPole)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def windowWeights (p y h S H U : PTm n) : PTm n :=
  segment (RetainedRightContourRootSum.weightRows p y h S H) (monus (S*H) U) (two*U)

private def bottomQueries (J S L U : PTm n) : PTm n :=
  RetainedHorizontalContourFold.queryRows J S L zero U
private def topQueries (J S L U : PTm n) : PTm n :=
  RetainedHorizontalContourFold.queryRows J S L U zero
private def bottomWeights (p y h S L U : PTm n) : PTm n :=
  RetainedHorizontalContourFold.weightRows p y h S L zero U
private def topWeights (p y h S L U : PTm n) : PTm n :=
  RetainedHorizontalContourFold.weightRows p y h S L U zero

/-- One actual root column from each of the four original query and
weight arrays, with the existing signed orientation. -/
def weightedColumn (p y h J S L U H R i : PTm n) : PTm n :=
  signed
    (rootContribution R (bottomQueries J S L U) (bottomWeights p y h S L U) (rowCount S L) i)
    (rootContribution R (topQueries J S L U) (topWeights p y h S L U) (rowCount S L) i)
    (rootContribution R (windowQueries J S H U) (windowWeights p y h S H U) (two*U) i)
    (rootContribution R (RetainedLeftContourFold.queryRows J S L U)
      (RetainedLeftContourFold.weightRows p y h S L U) (two*U) i)

/-- The same original sampled columns with the constant pole weight
removed before division. Each removed weight has the corresponding
horizontal or upward mesh differential. -/
def regularColumn (p y h J S L U H R i : PTm n) : PTm n :=
  let c := rootKernel p y h J (entry R i)
  let b := qmul (horizontalStep S) c
  let a := qmul (contourStep S) c
  signed
    (regularContribution R (bottomQueries J S L U) (bottomWeights p y h S L U) (rowCount S L) i b)
    (regularContribution R (topQueries J S L U) (topWeights p y h S L U) (rowCount S L) i b)
    (regularContribution R (windowQueries J S H U) (windowWeights p y h S H U) (two*U) i a)
    (regularContribution R (RetainedLeftContourFold.queryRows J S L U)
      (RetainedLeftContourFold.weightRows p y h S L U) (two*U) i a)

theorem signed_add (a b c d A B C D : PTm n) :
    Γ ⊢[PRAAx] signed (qadd a A) (qadd b B) (qadd c C) (qadd d D) ≐
      qadd (signed a b c d) (signed A B C D) := by
  let x := qsub a b
  let X := qsub A B
  have reorder : Γ ⊢[PRAAx]
      qadd (qsub (qadd a A) (qadd b B)) (qadd c C) ≐ qadd (qadd x c) (qadd X C) :=
    (qadd_congr (sum_difference a b A B) (.eqRefl _)).eqTrans (add_shuffle x X c C)
  exact (qsub_congr reorder (.eqRefl _)).eqTrans (sum_difference (qadd x c) d (qadd X C) D)

/-- Exact per-occurrence decomposition on the original four folds.
The first summand is the pole fold used by the common-mesh phase
proof, and the second keeps the original kernel's divided differences. -/
theorem weighted_column_split (p y h J S L U H R i : PTm n) :
    Γ ⊢[PRAAx] weightedColumn p y h J S L U H R i ≐
      qadd (originalPole p y h J S L U H R i) (regularColumn p y h J S L U H R i) := by
  let c := rootKernel p y h J (entry R i)
  let b := qmul (horizontalStep S) c
  let a := qmul (contourStep S) c
  have bottom := root_contribution_split (Γ := Γ) R (bottomQueries J S L U) (bottomWeights p y h S L U)
    (rowCount S L) i b
  have top := root_contribution_split (Γ := Γ) R (topQueries J S L U) (topWeights p y h S L U)
    (rowCount S L) i b
  have right := root_contribution_split (Γ := Γ) R (windowQueries J S H U) (windowWeights p y h S H U)
    (two*U) i a
  have left := root_contribution_split (Γ := Γ) R (RetainedLeftContourFold.queryRows J S L U)
    (RetainedLeftContourFold.weightRows p y h S L U) (two*U) i a
  exact (qsub_congr (qadd_congr (qsub_congr bottom top) right) left).eqTrans
    (signed_add _ _ _ _ _ _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRegularContourColumns
