import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightContourRootSum
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourAppendPoint
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularContourColumns
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference

/-! # The weighted principal quotient on the original right contour -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCorrectedFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (append_left length subst_length)
open CountedDiskPrincipalSplitChart (reportSplitStage splitBuffer)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_one)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianPolynomialCoefficientDifferences (scalar_scaled_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalFubini (columnBody column_entry columnSumBody column_sum_at column_first_succ)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianTaylorSplitLogDerivative (logDerivative)
open PrincipalPoleContourGuards (pole)
open PrincipalRightContourRootSum (principal_right_rows principalRow)
open PrincipalTaylorSplit (roots)
open RetainedContourAppendPoint (appendPoint append_point_last append_point_length subst_appendPoint)
open RetainedRegularContourColumns (windowWeights)
open RetainedRightContourPrecision (windowQueries)
open RetainedRightContourRootSum (cell_at foldData subst_foldData fold_eq_per_root_window
  perRootFold queryRows quotient_at quotientBody quotientFold rootCell rootContribution right_height_window_fits weightRows)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem principal_right_quotient_fold (K y h q J L S H U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let t := reportSplitStage q J L
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    Γ ⊢[PRAAx] quotientFold (splitBuffer q J t) V W (two*U) ≐
      perRootFold (roots q J t) V W (two*U) :=
  fold_eq_per_root_window _ _ (queryRows J S H) (weightRows K y h S H) _ (monus (S*H) U) (two*U)
    (right_height_window_fits S H U hU) (principal_right_rows q J L S H hq hL hS hH)

/-- The weighted principal quotient and the weighted reciprocal of the
fixed pole are evaluated at the identical query before subtraction. -/
def principalFoldBody : PTm 2 := differenceBody quotientBody (columnBody rootCell)

def foldWithPoleData (P R a V W : PTm n) : PTm n :=
  pairT (foldData P V W) (pairT (length R) (foldData (appendPoint R a) V W))

ipra_subst foldWithPoleData [subst_foldData,subst_length,subst_appendPoint]

def principalFoldData (q J L V W : PTm n) : PTm n :=
  let t := reportSplitStage q J L
  foldWithPoleData (splitBuffer q J t) (roots q J t) (pole J) V W

def principalRightFold (K y h q J L S H U : PTm n) : PTm n :=
  sum principalFoldBody (two*U) (principalFoldData q J L (windowQueries J S H U) (windowWeights K y h S H U))

private theorem pole_cell_congr (w z : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] qmul w (reciprocal (qsub z a)) ≐ qmul w (reciprocal (qsub z b)) := by
  ipra_congr (qmul (var 0) (reciprocal (qsub (var 1) (var 2))) : PTm 3)
    with [.eqRefl w,.eqRefl z,h]

theorem fold_with_pole_body_at (P R a V W j : PTm n) :
    Γ ⊢[PRAAx] inst2 principalFoldBody j (foldWithPoleData P R a V W) ≐
      qmul (entry W j) (qsub (logDerivative P (entry V j))
        (reciprocal (qsub (entry V j) a))) := by
  let Q := appendPoint R a
  let z := entry V j
  let w := entry W j
  have column := (column_entry (Γ := Γ) rootCell j (length R) (foldData Q V W)).eqTrans
    (cell_at Q V W j (length R))
  have poleTerm := column.eqTrans (pole_cell_congr w z (append_point_last R a))
  exact (difference_body_at quotientBody (columnBody rootCell) j (foldData P V W)
    (pairT (length R) (foldData Q V W))).eqTrans
      ((qsub_congr (quotient_at P V W j) poleTerm).eqTrans (scalar_scaled_difference w _ _))

theorem principal_fold_body_at (q J L V W j : PTm n) :
    Γ ⊢[PRAAx] inst2 principalFoldBody j (principalFoldData q J L V W) ≐
      qmul (entry W j) (principalRow q J L (entry V j)) :=
  fold_with_pole_body_at _ _ _ V W j

theorem principal_right_fold_split (K y h q J L S H U : PTm n) :
    let t := reportSplitStage q J L
    let R := roots q J t
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    Γ ⊢[PRAAx] principalRightFold K y h q J L S H U ≐
      qsub (quotientFold (splitBuffer q J t) V W (two*U))
        (rootContribution (appendPoint R (pole J)) V W (two*U) (length R)) :=
  finite_sum_difference quotientBody (columnBody rootCell) (two*U) _ _

private theorem appended_column_at_old (R P V W M i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] rootContribution (appendPoint R P) V W M i ≐ rootContribution R V W M i := by
  have read : Γ ⊢[PRAAx] entry (appendPoint R P) i ≐ entry R i := by
    unfold appendPoint
    exact append_left hi
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody rootCell) (columnBody rootCell) M
    (pairT i (foldData (appendPoint R P) V W)) (pairT i (foldData R V W)) (.allI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Q := appendPoint (s R) (s P)
  let Δ := lt j (s M) :: Γ.map Fm.shift
  have read' : Δ ⊢[PRAAx] entry Q (s i) ≐ entry (s R) (s i) := by
    simpa only [Δ,j,Q,s,Fm.shift,Syn.shift,Fm.subst_eq,
      LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,subst_appendPoint] using read.shift.wk
  have left := (column_entry (Γ := Δ) rootCell j (s i) (foldData Q (s V) (s W))).eqTrans
    (cell_at Q (s V) (s W) j (s i))
  have right := (column_entry (Γ := Δ) rootCell j (s i) (foldData (s R) (s V) (s W))).eqTrans
    (cell_at (s R) (s V) (s W) j (s i))
  simpa only [s,j,Q,Δ,Syn.shift,subst_pairT,subst_foldData,subst_appendPoint] using
    left.eqTrans ((pole_cell_congr (entry (s W) j) (entry (s V) j) read').eqTrans right.eqSymm)

/-- Appending a point preserves the original occurrence columns and
adds exactly one final column. -/
theorem per_root_fold_append (R P V W M : PTm n) :
    let Q := appendPoint R P
    Γ ⊢[PRAAx] perRootFold Q V W M ≐
      qadd (perRootFold R V W M) (rootContribution Q V W M (length R)) := by
  intro Q
  let d := pairT M (foldData Q V W)
  let e := pairT M (foldData R V W)
  have hprefix : Γ ⊢[PRAAx] sum (columnSumBody rootCell) (length R) d ≐ perRootFold R V W M := by
    change Γ ⊢[PRAAx] sum (columnSumBody rootCell) (length R) d ≐ sum (columnSumBody rootCell) (length R) e
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnSumBody rootCell) (columnSumBody rootCell) (length R) d e (.allI (.impI ?_))
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (length (s R)) :: Γ.map Fm.shift
    have hi : Δ ⊢[PRAAx] lt i (length (s R)) := Prf.hyp0
    have left := column_sum_at (Γ := Δ) rootCell i (s M) (foldData (appendPoint (s R) (s P)) (s V) (s W))
    have right := column_sum_at (Γ := Δ) rootCell i (s M) (foldData (s R) (s V) (s W))
    simpa only [s,i,d,e,Q,Δ,Syn.shift,subst_length,subst_pairT,subst_foldData,subst_appendPoint] using
      left.eqTrans ((appended_column_at_old (s R) (s P) (s V) (s W) (s M) i hi).eqTrans right.eqSymm)
  have hlen : Γ ⊢[PRAAx] length Q ≐ succ (length R) := append_point_length R P
  exact (sum_index_congr (columnSumBody rootCell) hlen (.eqRefl d)).eqTrans
    ((column_first_succ rootCell M (length R) (foldData Q V W)).eqTrans
      (qadd_congr hprefix (.eqRefl _)))

private theorem twice_canonical (C : PTm n) (hC : Γ ⊢[PRAAx] GaussianRationalHorner.canonical C) :
    Γ ⊢[PRAAx] qmul (radiusPoint two one) C ≐ qadd C C := by
  have hm : Γ ⊢[PRAAx] radiusPoint two one ≐ qadd (radiusPoint one one) (radiusPoint one one) :=
    (radius_congr (by ipra_ring) (.eqRefl one)).eqTrans (radius_add_same one one one (le_refl one)).eqSymm
  have hunit : Γ ⊢[PRAAx] qmul C (radiusPoint one one) ≐ C :=
    (qmul_congr (.eqRefl C) radius_one).eqTrans (GaussianReciprocalHorner.qmul_one_right C hC)
  exact (GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
    ((qmul_congr (.eqRefl C) hm).eqTrans ((qmul_add C _ _).eqTrans (qadd_congr hunit hunit)))

/-- Reversing the appended occurrence in the signed contour is the same
as keeping the original root fold and subtracting the final column once. -/
theorem per_root_fold_reverse_append (R P V W M : PTm n) :
    let Q := appendPoint R P
    let C := rootContribution Q V W M (length R)
    Γ ⊢[PRAAx] qsub (perRootFold Q V W M) (qmul (radiusPoint two one) C) ≐
      qsub (perRootFold R V W M) C := by
  intro Q C
  have hC : Γ ⊢[PRAAx] GaussianRationalHorner.canonical C := sum_canonical _ _ _
  exact (qsub_congr (per_root_fold_append R P V W M) (twice_canonical C hC)).eqTrans
    (sum_difference_cancel_right (perRootFold R V W M) C C)

/-- The native right-hand weighted quotient with its simple pole removed
is exactly the right component of the contour with that occurrence reversed. -/
theorem principal_right_fold_corrected_contour (K y h q J L S H U : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H)) :
    let R := roots q J (reportSplitStage q J L)
    let Q := appendPoint R (pole J)
    let V := windowQueries J S H U
    let W := windowWeights K y h S H U
    let M := two*U
    Γ ⊢[PRAAx] principalRightFold K y h q J L S H U ≐
      qsub (perRootFold Q V W M) (qmul (radiusPoint two one) (rootContribution Q V W M (length R))) :=
  (principal_right_fold_split K y h q J L S H U).eqTrans
    ((qsub_congr (principal_right_quotient_fold K y h q J L S H U hq hL hS hH hU) (.eqRefl _)).eqTrans
      (per_root_fold_reverse_append _ _ _ _ _).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightCorrectedFold
