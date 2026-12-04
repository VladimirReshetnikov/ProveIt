import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourOccurrenceReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedUniformRootPhaseCaps

/-! # One explicit original contour schedule for both crossing branches -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedScheduledOccurrenceContour

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul qzero qmul_canonical canonical positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalLinearProduct (qadd_zero_right)
open GaussianRationalSyntheticDivision (qmul_zero_left)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalL1 (rawDen)
open RetainedContourOccurrenceReserve (reserve entry_paid)
open RetainedInteriorRegularTolerance (regularPrecision original_interior_regular_tolerance_of_local_clearance)
open RetainedWeightedColumnTolerance (precision)
open RetainedUniformRootPhaseCaps (capOfRoots uniform_caps)
open RetainedExteriorWeightedCommonMesh (common_mesh_excluded)
open RetainedHorizontalContourClearance (heightGuard rootGapDenominator)
open RetainedVerticalContourClearance (realGuard real_guard_at realGapNumerator)
open RetainedInteriorRootSquare (strictInterior)
open RetainedInteriorCommonMesh (commonDenominator common_denominator_positive)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases)
open RetainedRectangleResidueSampling (residueRow residue_row_rejected)
open RetainedInteriorWeightedPole (originalPole)
open RetainedRegularContourColumns (weightedColumn regularColumn weighted_column_split)
open RetainedRootPhaseSchedule (refinement refinement_positive reserve_paid clock degree common_mesh_phase
  mesh_paid square_paid phase_paid)
open RetainedKernelNumeratorPolynomial (requiredClock)
open CharacterMachinFullTurnName (fullTurnName)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def kernelPrecision (C y h E H V : PTm n) : PTm n := regularPrecision y h E H V+precision C y h H V

def meshFactor (C p B H J y h V R : PTm n) : PTm n :=
  refinement C C H C V (reserve p B H C C J y h V R)

def scaleFactor (C p B H J y h V R : PTm n) : PTm n := meshFactor C p B H J y h V R*commonDenominator R

def sampleClockAt (C p B H J y h V R S F : PTm n) : PTm n :=
  requiredClock p B (H+two) ((F*commonDenominator R)*S)+reserve p B H C C J y h V R

ipra_subst commonDenominator

ipra_subst sampleClockAt [two, subst_commonDenominator]

def sampleClock (C p B H J y h V R S : PTm n) : PTm n :=
  sampleClockAt C p B H J y h V R S (meshFactor C p B H J y h V R)

theorem scale_factor_positive (C p B H J y h V R : PTm n) :
    Γ ⊢[PRAAx] le one (scaleFactor C p B H J y h V R) :=
  positive_product _ _ (refinement_positive _ _ _ _ _ _) (common_denominator_positive R)

/-- The original weighted column agrees with its masked residue times the
Machin full turn at any paid mesh, row-weight clock, and turn precision. -/
theorem scheduled_column_of_crossed_clearance_at (y h B E H J S L U R i z V F K t : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (live : Γ ⊢[PRAAx] lt i (length R)) (can : Γ ⊢[PRAAx] canonical (entry R i))
    (strict : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i)) :
    let C := capOfRoots y h J S U R
    let p := kernelPrecision C y h E H V
    let A := F*commonDenominator R
    (Γ ⊢[PRAAx] le (meshFactor C p B H J y h V R) F) →
    (Γ ⊢[PRAAx] le (sampleClockAt C p B H J y h V R S F) K) →
    (Γ ⊢[PRAAx] le (clock C V) t) →
    (Γ ⊢[PRAAx] heightGuard R (A*S) zero (A*U) one E) →
    (Γ ⊢[PRAAx] heightGuard R (A*S) (A*U) zero one E) →
    (Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶
      le (one*rootGapDenominator (A*S) (entry R i)) (E*realGapNumerator J (two*(A*S)) (A*S) (entry R i))) →
    (Γ ⊢[PRAAx] realGuard R J (A*L) (A*S) one E) →
    (Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J (A*S) (A*L) (A*U) H R i)
      (qmul (residueRow K y h J S L U (entry R i)) (ap2 fullTurnName t z)) two V) := by
  intro C p A hFpaid hK htClock hb ht hr hl
  let P := reserve p B H C C J y h V R
  let r := entry R i
  let actual := weightedColumn K y h J (A*S) (A*L) (A*U) H R i
  let phase := ap2 fullTurnName t z
  let target := qmul (residueRow K y h J S L U r) phase
  have hP := entry_paid p B H C C J y h V R i live
  have hF : Γ ⊢[PRAAx] le one F := le_trans (refinement_positive C C H C V P) hFpaid
  have hA : Γ ⊢[PRAAx] le one A := positive_product _ _ hF (common_denominator_positive R)
  have hAS := positive_product _ _ hA hS
  have hAL : Γ ⊢[PRAAx] le (A*L) (two*(A*S)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hL)
  have hlo' : Γ ⊢[PRAAx] le (A*S) (num 4*(A*L)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hlo)
  have hAU : Γ ⊢[PRAAx] le (A*U) ((A*S)*H) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left A hU)
  have clockMesh : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (A*S)) K :=
    le_trans (le_add_right _ P) hK
  have clockRoot : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (rawDen r)) K :=
    le_trans hP.andE₂.andE₂ (le_trans (le_add_left P _) hK)
  have pF : Γ ⊢[PRAAx] le P F := le_trans (reserve_paid C C H C V P) hFpaid
  have fS : Γ ⊢[PRAAx] le F (A*S) :=
    le_trans (le_congr (Common.mul_one_right F) (.eqRefl _) (mul_le_mul_left F (common_denominator_positive R)))
      (le_congr (Common.mul_one_right A) (.eqRefl _) (mul_le_mul_left A hS))
  have cap := uniform_caps K y h J S U R i hy live
  have pole := common_mesh_phase K y h J S L U H R i F C C (degree C C H C V) C one t z V
    hS hL hU hF live cap.andE₁ cap.andE₂.andE₁ (le_refl _) cap.andE₂.andE₂ hV (le_refl _)
    (le_trans (mesh_paid C C H C V P) hFpaid) (le_trans (square_paid C C H C V P) hFpaid)
    (le_trans (phase_paid C V) (GaussianExponentialReference.unit_monotone htClock)) strict
  refine .orE (crossing_bit_cases J S L U r) ?_ ?_
  · have miss : (crossingBit J S L U r ≐ zero) :: Γ ⊢[PRAAx] crossingBit J S L U r ≐ zero := .hyp0
    have ext := common_mesh_excluded p K B H C C y h J S L U F R i H V hy.wk hh.wk hB.wk hS.wk hL.wk hlo.wk
      hU.wk hU.wk hF.wk live.wk cap.andE₁.wk cap.andE₂.andE₁.wk hV.wk (le_add_left _ _)
      (le_trans hP.andE₂.andE₁ pF).wk clockMesh.wk miss
    have zero : _ ⊢[PRAAx] target ≐ qzero :=
      (qmul_congr (residue_row_rejected K y h J S L U r miss) (.eqRefl _)).eqTrans (qmul_zero_left _)
    exact distance_radius_mono actual target one V two V hV.wk hV.wk
      (mul_le_mul_right V Common.one_le_two) (distance_congr (.eqRefl _) zero.eqSymm (.eqRefl _) (.eqRefl _) ext)
  · have hit : (crossingBit J S L U r ≐ one) :: Γ ⊢[PRAAx] crossingBit J S L U r ≐ one := .hyp0
    have inr := Prf.impE strict.wk hit
    have f : RetainedInteriorRegularRows.Inputs ((crossingBit J S L U r ≐ one) :: Γ)
        p K B y h J S L U H R i (A*S) (A*L) (A*U) one E :=
      ⟨hy.wk,hh.wk,hB.wk,hS.wk,hlo.wk,hU.wk,inr,can.wk,clockRoot.wk,hAS.wk,hlo'.wk,hAL.wk,hAU.wk,
        clockMesh.wk,le_refl one,hE.wk⟩
    have reg := original_interior_regular_tolerance_of_local_clearance p K B y h J S L U H R i (A*S) (A*L) (A*U) H one E V f
      live.wk hAU.wk hb.wk ht.wk (Prf.impE hr.wk hit) hl.wk hV.wk (le_add_right _ _) (le_trans hP.andE₁ (le_trans pF fS)).wk
    have d := GaussianNameArithmetic.sum_distance (originalPole K y h J (A*S) (A*L) (A*U) H R i) target
      (regularColumn K y h J (A*S) (A*L) (A*U) H R i) qzero one one V hV.wk pole.wk reg
    exact distance_congr (weighted_column_split K y h J (A*S) (A*L) (A*U) H R i).eqSymm
      (qadd_zero_right target (qmul_canonical _ _)) (by ipra_ring) (.eqRefl _) d

/-- The actual weighted column and the actual masked Machin contribution
agree at the joint primitive-recursive schedule, with error 2/V per
occurrence. The selected clearances remain object hypotheses. -/
theorem scheduled_column_of_crossed_clearance (y h B E H J S L U R i z V : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (live : Γ ⊢[PRAAx] lt i (length R)) (can : Γ ⊢[PRAAx] canonical (entry R i))
    (strict : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i)) :
    let C := capOfRoots y h J S U R
    let p := kernelPrecision C y h E H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] heightGuard R (A*S) zero (A*U) one E) →
    (Γ ⊢[PRAAx] heightGuard R (A*S) (A*U) zero one E) →
    (Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶
      le (one*rootGapDenominator (A*S) (entry R i)) (E*realGapNumerator J (two*(A*S)) (A*S) (entry R i))) →
    (Γ ⊢[PRAAx] realGuard R J (A*L) (A*S) one E) →
    (Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J (A*S) (A*L) (A*U) H R i)
      (qmul (residueRow K y h J S L U (entry R i)) (ap2 fullTurnName (clock C V) z)) two V) := by
  intro C p A K hb ht hr hl
  exact scheduled_column_of_crossed_clearance_at y h B E H J S L U R i z V
    (meshFactor C p B H J y h V R) K (clock C V) hy hh hB hS hL hlo hU hE hV live can strict
    (le_refl _) (le_refl _) (le_refl _) hb ht hr hl

theorem scheduled_column (y h B E H J S L U R i z V : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hB : Γ ⊢[PRAAx] le (y+h) (unit B))
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S)) (hlo : Γ ⊢[PRAAx] le S (num 4*L))
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hE : Γ ⊢[PRAAx] le one E) (hV : Γ ⊢[PRAAx] le one V)
    (live : Γ ⊢[PRAAx] lt i (length R)) (can : Γ ⊢[PRAAx] canonical (entry R i))
    (strict : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i)) :
    let C := capOfRoots y h J S U R
    let p := kernelPrecision C y h E H V
    let A := scaleFactor C p B H J y h V R
    let K := sampleClock C p B H J y h V R S
    (Γ ⊢[PRAAx] heightGuard R (A*S) zero (A*U) one E) →
    (Γ ⊢[PRAAx] heightGuard R (A*S) (A*U) zero one E) →
    (Γ ⊢[PRAAx] realGuard R J (two*(A*S)) (A*S) one E) →
    (Γ ⊢[PRAAx] realGuard R J (A*L) (A*S) one E) →
    (Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J (A*S) (A*L) (A*U) H R i)
      (qmul (residueRow K y h J S L U (entry R i)) (ap2 fullTurnName (clock C V) z)) two V) := by
  intro C p A K hb ht hr hl
  exact scheduled_column_of_crossed_clearance y h B E H J S L U R i z V
    hy hh hB hS hL hlo hU hE hV live can strict hb ht
    (.impI (real_guard_at R J (two*(A*S)) (A*S) one E i hr live).wk) hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedScheduledOccurrenceContour
