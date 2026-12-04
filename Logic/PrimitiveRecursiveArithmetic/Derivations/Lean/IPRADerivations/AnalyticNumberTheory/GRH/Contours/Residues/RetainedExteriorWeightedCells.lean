import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedWeightedColumnTolerance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRightRegularCells

/-! # Literal samples on the four exterior weighted edges -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedCells

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Probability.MedianWeighted (ad_le_of)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianCoefficientNameBounds (unit)
open RetainedHorizontalContourGeometry (point centered rowCount row_index_bounds)
open RetainedHorizontalContourKernel (kernel)
open RetainedExteriorPoleRectangleGeometry
  (horizontalStep horizontal_distance horizontal_displacement vertical_distance vertical_displacement)
open RetainedRightContourRootSum (contourStep)
open RetainedPoleMeshTranslation (Rotation)
open RetainedRotatedPolePrimitive (imageGuard)
open RetainedExteriorWeightedBuffer (buffer weighted_cell cost)
open RetainedWeightedColumnTolerance (original_row columnData)
open RetainedKernelSyntheticRegular (sampleGuard)
open RetainedKernelNumeratorPolynomial (requiredClock)
open RetainedRectanglePhysicalBounds (point_radius ordinate_cap)
open RetainedPolynomialContourCells (horizontal_at vertical_at horizontalF verticalF data)
open RetainedInteriorRightRegularCells (ordinate_translation window_weight_at)
open RetainedInteriorWeightedPole (window_query)
open RetainedRightContourPrecision (windowQueries)
open RetainedRegularContourColumns (windowWeights)
open QuarticTaylorCoefficientProgram (anchor)
open GaussianRationalFubini (columnBody)
open RetainedRightContourRootSum (rootCell)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Inputs (Γ : List (Fm PTm n)) (p K B H y h t r L U : PTm n) : Prop where
  hy : Γ ⊢[PRAAx] le one y
  hh : Γ ⊢[PRAAx] le one h
  hB : Γ ⊢[PRAAx] le (y+h) (unit B)
  ht : Γ ⊢[PRAAx] le one t
  hL : Γ ⊢[PRAAx] le L (two*(t*rawDen r))
  hlo : Γ ⊢[PRAAx] le (t*rawDen r) (num 4*L)
  hU : Γ ⊢[PRAAx] le U ((t*rawDen r)*H)
  clock : Γ ⊢[PRAAx] le (requiredClock p B (H+two) (t*rawDen r)) K

theorem Inputs.mesh_positive {p K B H y h t r L U : PTm n} (i : Inputs Γ p K B H y h t r L U) :
    Γ ⊢[PRAAx] le one (t*rawDen r) := positive_product _ _ i.ht (raw_den_positive r)

private theorem kernel_guard (p K B H x S a b : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hlo : Γ ⊢[PRAAx] le S (num 4*x)) (hhi : Γ ⊢[PRAAx] le x (two*S))
    (him : Γ ⊢[PRAAx] le (ad b a) (S*H)) (hc : Γ ⊢[PRAAx] le (requiredClock p B (H+two) S) K) :
    Γ ⊢[PRAAx] sampleGuard p K B (H+two) (H+num 3) x S a b := by
  have xcap : Γ ⊢[PRAAx] le (x+S) ((H+num 3)*S) :=
    le_trans (add_le_add_right S hhi)
      (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right S (le_add_left (num 3) H)))
  have im : Γ ⊢[PRAAx] le (ad b a) ((H+num 3)*S) :=
    le_trans him (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right S (le_add_right H (num 3))))
  have radi := point_radius x S a b (H+two) hS (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ hhi him))
  exact .andI hS (.andI hlo (.andI hhi (.andI xcap (.andI im (.andI radi hc)))))

private theorem reciprocal_congr {u v : PTm n} (r : PTm n) (e : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] reciprocal (qsub u r) ≐ reciprocal (qsub v r) := by
  ipra_congr (reciprocal (qsub (var 0) (var 1)) : PTm 2) with [e,.eqRefl r]

theorem left_cell (o : Rotation) (p K B H C Q y h J t R i L U j : PTm n)
    (f : Inputs Γ p K B H y h t (entry R i) L U) (hQ : Γ ⊢[PRAAx] le one Q)
    (hj : Γ ⊢[PRAAx] lt j (two*U)) (g : Γ ⊢[PRAAx] imageGuard o C Q J t U (entry R i) L j) :
    let r := entry R i
    let S := t*rawDen r
    let V := RetainedLeftContourFold.queryRows J S L U
    let W := RetainedLeftContourFold.weightRows K y h S L U
    Γ ⊢[PRAAx] distanceBounded (inst2 (columnBody rootCell) j (columnData R V W i))
      (ap3 verticalF j L (data (buffer o p B H C Q J r y h) S U)) (cost Q y h) (S*unit p) := by
  let r := entry R i
  let S := t*rawDen r
  let δ := contourStep S
  let P := buffer o p B H C Q J r y h
  let V := RetainedLeftContourFold.queryRows J S L U
  let W := RetainedLeftContourFold.weightRows K y h S L U
  have hS := f.mesh_positive
  have q := kernel_guard p K B H L S j U hS f.hlo f.hL (le_trans (ordinate_cap j U (le_of_lt hj)) f.hU) f.clock
  have hd : Γ ⊢[PRAAx] bounded δ one S :=
    bound_congr (vertical_displacement L S j U hS) (.eqRefl _) (.eqRefl _) (vertical_distance L S j U hS)
  have v := weighted_cell o p K B H C Q y h J t U r L j j U δ f.hy f.hh f.hB hQ f.ht g q (.eqRefl _) hd
  have w := RetainedLeftContourFold.weight_lookup K y h S L U j hj
  have z := RetainedLeftContourFold.query_lookup J S L U j hj
  have e := (original_row R V W i j).eqTrans (qmul_congr w (reciprocal_congr r z))
  exact distance_congr e.eqSymm (vertical_at L j P S U).eqSymm (.eqRefl _) (.eqRefl _) v

/-- The orientation is supplied by the enclosing signed fold. The
horizontal kernel is evaluated at its literal signed coordinate. -/
theorem horizontal_cell (o : Rotation) (p K B H C Q y h J t R i L U a b v j : PTm n)
    (f : Inputs Γ p K B H y h t (entry R i) L U) (hQ : Γ ⊢[PRAAx] le one Q)
    (hj : Γ ⊢[PRAAx] lt j (rowCount (t*rawDen (entry R i)) L))
    (him : Γ ⊢[PRAAx] le (ad b a) U)
    (g : Γ ⊢[PRAAx] imageGuard o C Q J t U (entry R i) (L+j) v)
    (phys : Γ ⊢[PRAAx] point (L+j) (t*rawDen (entry R i)) a b ≐ point (L+j) (t*rawDen (entry R i)) v U)
    (cent : Γ ⊢[PRAAx] centered J (L+j) (t*rawDen (entry R i)) a b ≐
      centered J (L+j) (t*rawDen (entry R i)) v U) :
    let r := entry R i
    let S := t*rawDen r
    let V := RetainedHorizontalContourFold.queryRows J S L a b
    let W := RetainedHorizontalContourFold.weightRows K y h S L a b
    Γ ⊢[PRAAx] distanceBounded (inst2 (columnBody rootCell) j (columnData R V W i))
      (ap3 horizontalF (L+j) v (data (buffer o p B H C Q J r y h) S U)) (cost Q y h) (S*unit p) := by
  let r := entry R i
  let S := t*rawDen r
  let x := L+j
  let δ := horizontalStep S
  let P := buffer o p B H C Q J r y h
  let V := RetainedHorizontalContourFold.queryRows J S L a b
  let W := RetainedHorizontalContourFold.weightRows K y h S L a b
  have hS := f.mesh_positive
  have row := row_index_bounds S L j f.hL hj
  have q := kernel_guard p K B H x S a b hS (le_trans f.hlo (mul_le_mul_left (num 4) row.andE₁))
    (le_of_lt row.andE₂) (le_trans him f.hU) f.clock
  have hd : Γ ⊢[PRAAx] bounded δ one S :=
    bound_congr (horizontal_displacement x S a b hS) (.eqRefl _) (.eqRefl _) (horizontal_distance x S a b hS)
  have d := weighted_cell o p K B H C Q y h J t U r x v a b δ f.hy f.hh f.hB hQ f.ht g q phys hd
  have w := RetainedHorizontalContourFold.weight_lookup K y h S L a b j hj
  have z := (RetainedHorizontalContourFold.query_lookup J S L a b j hj).eqTrans cent
  have e := (original_row R V W i j).eqTrans (qmul_congr w (reciprocal_congr r z))
  exact distance_congr e.eqSymm (horizontal_at x v P S U).eqSymm (.eqRefl _) (.eqRefl _) d

theorem right_cell (o : Rotation) (p K B H C Q y h J t R i L U Hg j : PTm n)
    (f : Inputs Γ p K B H y h t (entry R i) L U) (hQ : Γ ⊢[PRAAx] le one Q)
    (window : Γ ⊢[PRAAx] le U ((t*rawDen (entry R i))*Hg))
    (hj : Γ ⊢[PRAAx] lt j (two*U))
    (g : Γ ⊢[PRAAx] imageGuard o C Q J t U (entry R i) (two*(t*rawDen (entry R i))) j) :
    let r := entry R i
    let S := t*rawDen r
    let V := windowQueries J S Hg U
    let W := windowWeights K y h S Hg U
    Γ ⊢[PRAAx] distanceBounded (inst2 (columnBody rootCell) j (columnData R V W i))
      (ap3 verticalF j (two*S) (data (buffer o p B H C Q J r y h) S U)) (cost Q y h) (S*unit p) := by
  let r := entry R i
  let S := t*rawDen r
  let x := two*S
  let δ := contourStep S
  let a := monus (S*Hg) U
  let k := a+j
  let b := S*Hg
  let P := buffer o p B H C Q J r y h
  let V := windowQueries J S Hg U
  let W := windowWeights K y h S Hg U
  have hS := f.mesh_positive
  have eu : Γ ⊢[PRAAx] a+U ≐ b := (add_comm _ _).eqTrans (eq_add_of_le window).eqSymm
  have im0 : Γ ⊢[PRAAx] le b (k+U) :=
    le_congr eu (by dsimp [k]; ipra_ring) (le_add_right (a+U) j)
  have im1 : Γ ⊢[PRAAx] le k (b+U) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] a+two*U ≐ (a+U)+U).eqTrans
      (congrAdd eu (.eqRefl U))) (add_le_add_left a (le_of_lt hj))
  have low : Γ ⊢[PRAAx] le S (num 4*x) := le_of_eq_add (d:=num 7*S) (by dsimp [x]; ipra_ring)
  have q := kernel_guard p K B H x S k b hS low (le_refl _) (le_trans (ad_le_of im0 im1) f.hU) f.clock
  have hd : Γ ⊢[PRAAx] bounded δ one S :=
    bound_congr (vertical_displacement x S j U hS) (.eqRefl _) (.eqRefl _) (vertical_distance x S j U hS)
  have phys : Γ ⊢[PRAAx] point x S k b ≐ point x S j U := ordinate_translation (ZT.ofNat x) S Hg U j hS window
  have d := weighted_cell o p K B H C Q y h J t U r x j k b δ f.hy f.hh f.hB hQ f.ht g q phys hd
  have w := window_weight_at K y h S Hg U j hS window hj
  have z := window_query J S Hg U j hS window hj
  have e := (original_row R V W i j).eqTrans (qmul_congr w (reciprocal_congr r z))
  exact distance_congr e.eqSymm (vertical_at x j P S U).eqSymm (.eqRefl _) (.eqRefl _) d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedCells
