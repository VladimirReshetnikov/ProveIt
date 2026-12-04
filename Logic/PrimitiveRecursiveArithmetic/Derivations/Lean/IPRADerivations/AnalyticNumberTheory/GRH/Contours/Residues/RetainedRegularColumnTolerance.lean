import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularContourColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedPolynomialContourFold

/-! # Signed tolerance of the actual regular root column -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRegularColumnTolerance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalSyntheticDivision (canonicalCoefficients)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianNamedDifference (difference_distance)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedInteriorWeightedPole (horizontalStep)
open RetainedRightContourRootSum (contourStep)
open RetainedRightContourPrecision (windowQueries)
open RetainedRegularContourColumns (regularColumn windowWeights)
open RetainedContourPoleDecomposition (regularBody splitData)
open RetainedRectangleResidueSampling (rootKernel)
open RetainedRectangleSubdivision (segmentBody segmentData)
open RetainedPolynomialContourCells (horizontalF verticalF data)
open RetainedPolynomialContourFold (fold meshFloor signed_tolerance)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bottomRows (K y h J S L U R i C A D : PTm n) : Fm PTm n :=
  let V := RetainedHorizontalContourFold.queryRows J S L zero U
  let W := RetainedHorizontalContourFold.weightRows K y h S L zero U
  let c := qmul (horizontalStep S) (rootKernel K y h J (entry R i))
  termsDistance regularBody (segmentBody horizontalF) (rowCount S L) (splitData R V W i c)
    (segmentData L zero (data C S U)) A D

def topRows (K y h J S L U R i C A D : PTm n) : Fm PTm n :=
  let V := RetainedHorizontalContourFold.queryRows J S L U zero
  let W := RetainedHorizontalContourFold.weightRows K y h S L U zero
  let c := qmul (horizontalStep S) (rootKernel K y h J (entry R i))
  termsDistance regularBody (segmentBody horizontalF) (rowCount S L) (splitData R V W i c)
    (segmentData L (zero+two*U) (data C S U)) A D

def leftRows (K y h J S L U R i C A D : PTm n) : Fm PTm n :=
  let V := RetainedLeftContourFold.queryRows J S L U
  let W := RetainedLeftContourFold.weightRows K y h S L U
  let c := qmul (contourStep S) (rootKernel K y h J (entry R i))
  termsDistance regularBody (segmentBody verticalF) (two*U) (splitData R V W i c)
    (segmentData zero L (data C S U)) A D

def rightRows (K y h J S L U H R i C A D : PTm n) : Fm PTm n :=
  let V := windowQueries J S H U
  let W := windowWeights K y h S H U
  let c := qmul (contourStep S) (rootKernel K y h J (entry R i))
  termsDistance regularBody (segmentBody verticalF) (two*U) (splitData R V W i c)
    (segmentData zero (L+rowCount S L) (data C S U)) A D

/-- Transfer exact aligned row bounds to the original regular column,
preserving bottom minus top plus right minus left. -/
theorem regular_against_polynomial_fold (K y h J S L U H R i C A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] bottomRows K y h J S L U R i C A D)
    (ht : Γ ⊢[PRAAx] topRows K y h J S L U R i C A D)
    (hr : Γ ⊢[PRAAx] rightRows K y h J S L U H R i C A D)
    (hl : Γ ⊢[PRAAx] leftRows K y h J S L U R i C A D) :
    Γ ⊢[PRAAx] distanceBounded (regularColumn K y h J S L U H R i) (fold C S L U)
      (two*(rowCount S L+two*U)*A) D := by
  have B := sum_distance _ _ (rowCount S L) _ _ A D hD hb
  have T := sum_distance _ _ (rowCount S L) _ _ A D hD ht
  have Rr := sum_distance _ _ (two*U) _ _ A D hD hr
  have Ll := sum_distance _ _ (two*U) _ _ A D hD hl
  have bt := difference_distance _ _ _ _ _ _ _ hD B T
  have r := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD bt Rr
  have out := difference_distance _ _ _ _ _ _ _ hD r Ll
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) out

/-- The two checked allowances pay the actual regular column on the
same original mesh. The row allowance is independent of its length
once the exact differential denominator has been factored out. -/
theorem actual_regular_tolerance (K y h J S L U Hg H R i C N A D V : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hc : Γ ⊢[PRAAx] canonicalCoefficients C)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hD : Γ ⊢[PRAAx] le one D) (hV : Γ ⊢[PRAAx] le one V)
    (pay : Γ ⊢[PRAAx] le ((num 4*(H+one))*A*(two*V)) D)
    (mesh : Γ ⊢[PRAAx] le (meshFloor C N H (two*V)) S)
    (hb : Γ ⊢[PRAAx] bottomRows K y h J S L U R i C A (S*D))
    (ht : Γ ⊢[PRAAx] topRows K y h J S L U R i C A (S*D))
    (hr : Γ ⊢[PRAAx] rightRows K y h J S L U Hg R i C A (S*D))
    (hl : Γ ⊢[PRAAx] leftRows K y h J S L U R i C A (S*D)) :
    Γ ⊢[PRAAx] distanceBounded (regularColumn K y h J S L U Hg R i) qzero one V := by
  let d := two*V
  let a := fold C S L U
  let actual := regularColumn K y h J S L U Hg R i
  have hSD := positive_product _ _ hS hD
  have hd := positive_product _ _ Common.one_le_two hV
  have count : Γ ⊢[PRAAx] le (two*(rowCount S L+two*U)) (num 4*(H+one)*S) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left two (add_le_add₂ (Common.monus_le_self (two*S) L) (mul_le_mul_left two hU)))
  have cost := mul_le_mul_right d (mul_le_mul_right A count)
  have paid : Γ ⊢[PRAAx] le (two*(rowCount S L+two*U)*A*d) (one*(S*D)) :=
    le_trans cost (le_congr (by dsimp [d]; ipra_ring) (by ipra_ring) (mul_le_mul_left S pay))
  have a₀ := distance_radius_mono actual a _ _ one d hSD hd paid
    (regular_against_polynomial_fold K y h J S L U Hg R i C A (S*D) hSD hb ht hr hl)
  have a₁ := signed_tolerance C N S L U H d hC hc hS hL hlo hU hd mesh
  exact distance_radius_mono actual qzero (one+one) d one V hd hV
    (le_congr (by ipra_ring) (by dsimp [d]; ipra_ring) (le_refl (two*V)))
    (distance_triangle_same actual a qzero one one d hd a₀ a₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRegularColumnTolerance
