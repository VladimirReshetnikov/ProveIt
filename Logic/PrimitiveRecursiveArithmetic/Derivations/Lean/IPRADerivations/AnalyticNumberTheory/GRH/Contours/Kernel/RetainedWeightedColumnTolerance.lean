import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorWeightedBuffer
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRegularColumnTolerance
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! # Signed tolerance of a full original weighted root column -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWeightedColumnTolerance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFubini (columnBody column_entry)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianNamedDifference (difference_distance)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedRightContourRootSum (rootCell foldData cell_at)
open RetainedRightContourPrecision (windowQueries)
open RetainedRegularContourColumns (weightedColumn windowWeights)
open RetainedRectangleSubdivision (segmentBody segmentData)
open RetainedPolynomialContourCells (horizontalF verticalF data)
open RetainedPolynomialContourFold (fold meshFloor signed_tolerance)
open RetainedPoleMeshTranslation (Rotation)
open RetainedExteriorWeightedBuffer (buffer weightedDegree weighted_length weighted_canonical cost)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnData (R V W i : PTm n) : PTm n := pairT i (foldData R V W)

ipra_subst columnData

theorem original_row (R V W i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnBody rootCell) j (columnData R V W i) ≐
      GaussianRationalHorner.qmul (entry W j)
        (GaussianRationalReciprocal.reciprocal (GaussianRationalMetric.qsub (entry V j) (entry R i))) :=
  (column_entry rootCell j i (foldData R V W)).eqTrans (cell_at R V W j i)

def horizontalRows (K y h J S L U a b v R i P A D : PTm n) : Fm PTm n :=
  let V := RetainedHorizontalContourFold.queryRows J S L a b
  let W := RetainedHorizontalContourFold.weightRows K y h S L a b
  termsDistance (columnBody rootCell) (segmentBody horizontalF) (rowCount S L) (columnData R V W i)
    (segmentData L v (data P S U)) A D

def leftRows (K y h J S L U R i P A D : PTm n) : Fm PTm n :=
  let V := RetainedLeftContourFold.queryRows J S L U
  let W := RetainedLeftContourFold.weightRows K y h S L U
  termsDistance (columnBody rootCell) (segmentBody verticalF) (two*U) (columnData R V W i)
    (segmentData zero L (data P S U)) A D

def rightRows (K y h J S L U Hg R i P A D : PTm n) : Fm PTm n :=
  let V := windowQueries J S Hg U
  let W := windowWeights K y h S Hg U
  termsDistance (columnBody rootCell) (segmentBody verticalF) (two*U) (columnData R V W i)
    (segmentData zero (L+rowCount S L) (data P S U)) A D

theorem weighted_against_polynomial_fold (K y h J S L U Hg R i P A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hb : Γ ⊢[PRAAx] horizontalRows K y h J S L U zero U zero R i P A D)
    (ht : Γ ⊢[PRAAx] horizontalRows K y h J S L U U zero (zero+two*U) R i P A D)
    (hr : Γ ⊢[PRAAx] rightRows K y h J S L U Hg R i P A D)
    (hl : Γ ⊢[PRAAx] leftRows K y h J S L U R i P A D) :
    Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J S L U Hg R i) (fold P S L U)
      (two*(rowCount S L+two*U)*A) D := by
  have b := sum_distance _ _ (rowCount S L) _ _ A D hD hb
  have t := sum_distance _ _ (rowCount S L) _ _ A D hD ht
  have r := sum_distance _ _ (two*U) _ _ A D hD hr
  have l := sum_distance _ _ (two*U) _ _ A D hD hl
  have bt := difference_distance _ _ _ _ _ _ _ hD b t
  have btr := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hD bt r
  have out := difference_distance _ _ _ _ _ _ _ hD btr l
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) out

def precision (Q y h H V : PTm n) : PTm n := binaryLength ((num 4*(H+one))*cost Q y h*(two*V))

def mesh (o : Rotation) (p B H C Q J r y h V : PTm n) : PTm n :=
  meshFloor (buffer o p B H C Q J r y h) (weightedDegree p B H C Q) H (two*V)

/-- The signed original column at cleared exterior vertices is small
once the four original row bounds hold. Both numerical payments keep
the same fixed polynomial independently of the final mesh. -/
theorem original_weighted_tolerance (o : Rotation) (p K B H C Q y h J S L U Hg R i V : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hlo : Γ ⊢[PRAAx] le S (num 4*L)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hV : Γ ⊢[PRAAx] le one V)
    (hp : Γ ⊢[PRAAx] le (precision Q y h H V) p)
    (hm : Γ ⊢[PRAAx] le (mesh o p B H C Q J (entry R i) y h V) S) :
    let P := buffer o p B H C Q J (entry R i) y h
    let A := cost Q y h
    let D := S*unit p
    (Γ ⊢[PRAAx] horizontalRows K y h J S L U zero U zero R i P A D) →
    (Γ ⊢[PRAAx] horizontalRows K y h J S L U U zero (zero+two*U) R i P A D) →
    (Γ ⊢[PRAAx] rightRows K y h J S L U Hg R i P A D) →
    (Γ ⊢[PRAAx] leftRows K y h J S L U R i P A D) →
    (Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J S L U Hg R i) qzero one V) := by
  intro P A D hb ht hr hl
  let d := two*V
  let f := fold P S L U
  let actual := weightedColumn K y h J S L U Hg R i
  have hSD := positive_product _ _ hS (unit_positive p)
  have hd := positive_product _ _ Common.one_le_two hV
  have count : Γ ⊢[PRAAx] le (two*(rowCount S L+two*U)) (num 4*(H+one)*S) :=
    le_congr (.eqRefl _) (by ipra_ring)
      (mul_le_mul_left two (add_le_add₂ (Common.monus_le_self (two*S) L) (mul_le_mul_left two hU)))
  have pay : Γ ⊢[PRAAx] le ((num 4*(H+one))*A*d) (unit p) :=
    le_trans (binary_length_correct _).andE₁ (GaussianExponentialReference.unit_monotone hp)
  have paid : Γ ⊢[PRAAx] le (two*(rowCount S L+two*U)*A*d) (one*D) :=
    le_trans (mul_le_mul_right d (mul_le_mul_right A count))
      (le_congr (by dsimp [d]; ipra_ring) (by dsimp [D]; ipra_ring) (mul_le_mul_left S pay))
  have a₀ := distance_radius_mono actual f _ _ one d hSD hd paid
    (weighted_against_polynomial_fold K y h J S L U Hg R i P A D hSD hb ht hr hl)
  have a₁ := signed_tolerance P (weightedDegree p B H C Q) S L U H d
    (weighted_length o p B H C Q J (entry R i) y h) (weighted_canonical o p B H C Q J (entry R i) y h)
    hS hL hlo hU hd hm
  exact distance_radius_mono actual qzero (one+one) d one V hd hV
    (le_congr (by ipra_ring) (by dsimp [d]; ipra_ring) (le_refl (two*V)))
    (distance_triangle_same actual f qzero one one d hd a₀ a₁)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWeightedColumnTolerance
