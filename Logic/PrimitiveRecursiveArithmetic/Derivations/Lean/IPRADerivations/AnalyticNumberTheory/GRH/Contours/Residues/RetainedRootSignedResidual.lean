import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRootSignedAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinPhaseAlgebra
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

/-! # Sum occurrence tolerances into the actual stored contour residual -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootSignedResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qmul qzero)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianMonicResidualRadius (bounded_difference_same_den)
open GaussianRationalMetric (qsub bounded distanceBounded qsub_canonical)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedRegularContourColumns (weightedColumn)
open RetainedRectangleResidueSampling (residueRow residueFold foldData foldBody fold_body_at residue_fold_scale)
open RetainedRootSignedAssembly (signedBody signedData signed_body_at original_edge_sum)
open RetainedSignedGaussianResidual (value edgeSum)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedVerticalContourClearance (realGuard)
open CharacterMachinFullTurnName (fullTurnName)
open CharacterMachinPhaseAlgebra (full_turn_phase_literal twiceImaginary)
open CharacterPiObservation (piSample)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Pointwise contour error on the actual returned occurrences. The
coarse mask selects the residues on the same physical rectangle. -/
def occurrenceTolerance (K y h J S L U F Hg R φ C D : PTm n) : Fm PTm n :=
  let s := @Syn.shift PTm _ n
  let i : PTm (n+1) := var 0
  .all (lt i (s (length R)) ⟶ distanceBounded
    (weightedColumn (s K) (s y) (s h) (s J) (s (F*S)) (s (F*L)) (s (F*U)) (s Hg) (s R) i)
    (qmul (residueRow (s K) (s y) (s h) (s J) (s S) (s L) (s U) (entry (s R) i)) (s φ)) (s C) (s D))

private theorem sum_against_residues (K y h J S L U F Hg R φ C D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (g : Γ ⊢[PRAAx] occurrenceTolerance K y h J S L U F Hg R φ C D) :
    Γ ⊢[PRAAx] distanceBounded (sum signedBody (length R) (signedData K y h J (F*S) (F*L) (F*U) Hg R))
      (qmul (residueFold K y h J S L U R) φ) (length R*C) D := by
  refine distance_congr (.eqRefl _) ((sum_multiply foldBody φ (length R) (foldData K y h J S L U R)).eqTrans
    (qmul_commutative _ _)) (.eqRefl _) (.eqRefl _) ?_
  refine sum_distance signedBody (multiplyBody foldBody) (length R) _ (pairT φ (foldData K y h J S L U R)) C D
    hD (.allI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  let W := signedData (s K) (s y) (s h) (s J) (s F*s S) (s F*s L) (s F*s U) (s Hg) (s R)
  let X := foldData (s K) (s y) (s h) (s J) (s S) (s L) (s U) (s R)
  let row := residueRow (s K) (s y) (s h) (s J) (s S) (s L) (s U) (entry (s R) i)
  have d : Δ ⊢[PRAAx] distanceBounded
      (weightedColumn (s K) (s y) (s h) (s J) (s F*s S) (s F*s L) (s F*s U) (s Hg) (s R) i)
      (qmul row (s φ)) (s C) (s D) := by
    have live : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (length R)) := by
      simpa [s,i,Δ,Syn.shift] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (length (s R)))
    have raw := Prf.impE g.allOpen.wk live
    simpa [occurrenceTolerance,s,i,Δ,row,Syn.shift] using raw
  have ex := (multiply_body_at (Γ := Δ) foldBody (s φ) i X).eqTrans
    ((qmul_congr (.eqRefl _) (fold_body_at (s K) (s y) (s h) (s J) (s S) (s L) (s U) (s R) i)).eqTrans
      (qmul_commutative (s φ) row))
  have e := signed_body_at (Γ := Δ) (s K) (s y) (s h) (s J) (s F*s S) (s F*s L) (s F*s U) (s Hg) (s R) i
  simpa [s,i,Δ,W,X,Syn.shift] using distance_congr e.eqSymm ex.eqSymm (.eqRefl _) (.eqRefl _) d

/-- The signed residual of the exact four root-column folds with the
literal residue fold and the existing Machin normalization. -/
def tableValue (r K y h J S L U H R : PTm n) : PTm n :=
  qsub (sum signedBody (length R) (signedData K y h J S L U H R))
    (qmul (residueFold K y h J S L U R) (qmul twiceImaginary (piSample r)))

/-- Sum the occurrence estimates before reading a particular splitter.
Refinement does not change the literal crossed-root residue sum. -/
theorem table_residual_of_occurrences (v z K y h J S L U F H R C D : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (g : Γ ⊢[PRAAx] occurrenceTolerance K y h J S L U F H R (ap2 fullTurnName v z) C D) :
    Γ ⊢[PRAAx] distanceBounded (tableValue (v+num 3) K y h J (F*S) (F*L) (F*U) H R) qzero (length R*C) D := by
  let T := tableValue (v+num 3) K y h J (F*S) (F*L) (F*U) H R
  have phase : Γ ⊢[PRAAx] ap2 fullTurnName v z ≐ qmul twiceImaginary (piSample (v+num 3)) :=
    (CharacterMachinFullTurnName.name_at v one z (le_refl one)).eqTrans (full_turn_phase_literal v)
  have e := qsub_congr (.eqRefl (sum signedBody (length R) (signedData K y h J (F*S) (F*L) (F*U) H R)))
    (qmul_congr (residue_fold_scale K y h J S L U R F hF) phase.eqSymm)
  exact bound_congr (e.eqSymm.eqTrans (qsub_zero_right T (qsub_canonical _ _)).eqSymm) (.eqRefl _) (.eqRefl _)
    (sum_against_residues K y h J S L U F H R (ap2 fullTurnName v z) C D hD g)

/-- The contribution of one distinguished occurrence, at the same edge
mesh and with its residue selected on the coarse rectangle. -/
def pointValue (r K y h J S L U F H R i : PTm n) : PTm n :=
  qsub (weightedColumn K y h J (F*S) (F*L) (F*U) H R i)
    (qmul (residueRow K y h J S L U (entry R i)) (qmul twiceImaginary (piSample r)))

/-- Reverse the sign of one actual occurrence in the full contour
residual, using the same exact mesh and the same normalization clock. -/
def correctedTableValue (r K y h J S L U F H R i : PTm n) : PTm n :=
  qsub (tableValue r K y h J (F*S) (F*L) (F*U) H R)
    (qmul (radiusPoint two one) (pointValue r K y h J S L U F H R i))

theorem corrected_table_residual_of_occurrences (v z K y h J S L U F H R i C D : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i (length R))
    (g : Γ ⊢[PRAAx] occurrenceTolerance K y h J S L U F H R (ap2 fullTurnName v z) C D) :
    Γ ⊢[PRAAx] distanceBounded (correctedTableValue (v+num 3) K y h J S L U F H R i)
      qzero ((length R+two)*C) D := by
  let φ := ap2 fullTurnName v z
  let T := tableValue (v+num 3) K y h J (F*S) (F*L) (F*U) H R
  let w := pointValue (v+num 3) K y h J S L U F H R i
  let corrected := correctedTableValue (v+num 3) K y h J S L U F H R i
  have phase : Γ ⊢[PRAAx] φ ≐ qmul twiceImaginary (piSample (v+num 3)) :=
    (CharacterMachinFullTurnName.name_at v one z (le_refl one)).eqTrans (full_turn_phase_literal v)
  have rule : Γ ⊢[PRAAx] lt i (length R) ⟶ distanceBounded
      (weightedColumn K y h J (F*S) (F*L) (F*U) H R i)
      (qmul (residueRow K y h J S L U (entry R i)) φ) C D := by
    simpa [occurrenceTolerance,φ,Syn.inst_zero,Syn.subst_inst_shift] using g.allE i
  have hw : Γ ⊢[PRAAx] bounded w C D :=
    bound_congr (qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _) phase)) (.eqRefl _) (.eqRefl _) (rule.impE hi)
  have hm := bounded_product_one_left hD (radius_bounded two one (le_refl one)) hw
  have ht : Γ ⊢[PRAAx] bounded T (length R*C) D :=
    bound_congr (qsub_zero_right T (qsub_canonical _ _)) (.eqRefl _) (.eqRefl _)
      (table_residual_of_occurrences v z K y h J S L U F H R C D hF hD g)
  exact bound_congr (qsub_zero_right corrected (qsub_canonical _ _)).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_difference_same_den T _ (length R*C) (two*C) D hD ht hm)

/-- Lift aligned occurrence estimates to the exact Gaussian residual
with the same signed quotient folds, masked sum and Machin phase. -/
theorem original_residual_of_occurrences (v z K y h q ordinal J k Hg S L U F G E C D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one (F*S)) (hJ : Γ ⊢[PRAAx] le Hg (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hU : Γ ⊢[PRAAx] le (F*U) ((F*S)*Hg))
    (hF : Γ ⊢[PRAAx] le one F) (hG : Γ ⊢[PRAAx] le one G) (hE : Γ ⊢[PRAAx] le one E)
    (hD : Γ ⊢[PRAAx] le one D)
    (hs : let A := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT A) q (fstT A) J k ≐ one) :
    let A := entry (block q) ordinal
    let R := roots (sndT A) q (fstT A) J k
    (Γ ⊢[PRAAx] heightGuard R (F*S) zero (F*U) G E) →
    (Γ ⊢[PRAAx] heightGuard R (F*S) (F*U) zero G E) →
    (Γ ⊢[PRAAx] realGuard R J (F*L) (F*S) G E) →
    (Γ ⊢[PRAAx] occurrenceTolerance K y h J S L U F Hg R (ap2 fullTurnName v z) C D) →
    (Γ ⊢[PRAAx] distanceBounded (value (v+num 3) K y h q ordinal J k Hg (F*S) (F*L) (F*U)) qzero (length R*C) D) := by
  intro A R hb ht hl g
  have e := original_edge_sum K y h q ordinal J k Hg (F*S) (F*L) (F*U) G E hq ho hS hJ hk hU hG hE hs hb ht hl
  have er : Γ ⊢[PRAAx] value (v+num 3) K y h q ordinal J k Hg (F*S) (F*L) (F*U) ≐
      tableValue (v+num 3) K y h J (F*S) (F*L) (F*U) Hg R :=
    qsub_congr e (.eqRefl _)
  exact distance_congr er.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (table_residual_of_occurrences v z K y h J S L U F Hg R C D hF hD g)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRootSignedResidual
