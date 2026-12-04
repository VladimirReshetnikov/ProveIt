import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedRotatedPolePrimitive
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectanglePrimitiveSubdivision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorWeightedPole

/-! # An absolute bound for a single weighted pole in any rotated subrectangle -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRotatedPoleRectangle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open GaussianRationalHorner (qmul qzero positive_product)
open GaussianRationalL1 (rawDen subst_rawDen raw_den_positive)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (multiplication_difference distance_mul_left)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalRiemannRefinement (termsDistance)
open RetainedHorizontalContourGeometry (centered)
open RetainedPoleMeshTranslation (Rotation)
open RetainedRotatedPolePrimitive (gridPrimitive subst_gridPrimitive imageGuard subst_imageGuard rotated_grid_cell
  horizontal_grid_step vertical_grid_step centered_displacement cellA cellD subst_cellA subst_cellD cell_den_positive)
open RetainedExteriorPoleRectangleGeometry (horizontal_displacement vertical_displacement)
open RetainedInteriorWeightedPole (horizontalF verticalF data subst_data horizontalStep weightedPole)
open RetainedRightContourRootSum (contourStep)
open RetainedRectanglePrimitiveSubdivision (advance transpose advance_at transpose_at rectangle_error)
open RetainedRectangleSubdivision (rectangle segmentBody segmentData subst_segmentData segment_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def primitiveData (H Q N J t U r c : PTm n) : PTm n := pack ![H,Q,N,J,t,U,r,c]

private def field (j : Fin 8) (u : PTm n) : PTm n := at1 (projections 8 j) u

@[simp] private theorem subst_field {m : ℕ} (j : Fin 8) (σ : Fin n → PTm m) (u : PTm n) :
    Syn.subst σ (field j u) = field j (Syn.subst σ u) := at1_subst _ _ _

private def packed (o : Rotation) (x j u : PTm n) : PTm n :=
  qmul (field 7 u)
    (gridPrimitive o (field 0 u) (field 1 u) (field 2 u) (field 3 u) (field 4 u) (field 5 u) (field 6 u) x j)

private def primitiveF (o : Rotation) : PR 3 := PTm.toPR (packed o (var 0) (var 1) (var 2) : PTm 3)

ipra_subst primitiveData [subst_pack]
ipra_subst packed

private theorem primitive_at (o : Rotation) (H Q N J t U r c x j : PTm n) :
    Γ ⊢[PRAAx] ap3 (primitiveF o) x j (primitiveData H Q N J t U r c) ≐
      qmul c (gridPrimitive o H Q N J t U r x j) := by
  let args : Fin 8 → PTm n := ![H,Q,N,J,t,U,r,c]
  let u := pack args
  have run : Γ ⊢[PRAAx] ap3 (primitiveF o) x j u ≐ packed o x j u := by
    simpa only [primitiveF,ap3,subst_packed,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (packed o (var 0) (var 1) (var 2) : PTm 3) ![x,j,u]
  have read (k : Fin 8) : Γ ⊢[PRAAx] field k u ≐ args k := projections_pack args k
  refine run.eqTrans ?_
  have inner : Γ ⊢[PRAAx] packed o x j u ≐
      qmul (args 7) (gridPrimitive o (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6) x j) := by
    unfold packed
    ipra_congr (qmul (var 7) (gridPrimitive o (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 8) (var 9)) : PTm 10)
      with [read 0,read 1,read 2,read 3,read 4,read 5,read 6,read 7,.eqRefl x,.eqRefl j]
  simpa [args] using inner

private theorem weighted_row (x y u v c B D A E : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E) (hc : Γ ⊢[PRAAx] bounded c B D)
    (hx : Γ ⊢[PRAAx] x ≐ qmul c u) (hy : Γ ⊢[PRAAx] y ≐ qmul c v)
    (h : Γ ⊢[PRAAx] distanceBounded v u A E) :
    Γ ⊢[PRAAx] distanceBounded x y (B*A) (D*E) :=
  distance_congr hx.eqSymm hy.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left hD hE hc (distance_symmetric _ _ _ _ hE h))

private theorem original_weight (b c r z δ : PTm n) (step : Γ ⊢[PRAAx] b ≐ δ) :
    Γ ⊢[PRAAx] weightedPole b c r z ≐ qmul c (qmul δ (reciprocal (qsub z r))) :=
  (qmul_congr (qmul_commutative b c) (.eqRefl _)).eqTrans
    ((qmul_associative c b (reciprocal (qsub z r))).eqTrans
      (qmul_congr (.eqRefl c) (qmul_congr step (.eqRefl _))))

private theorem horizontal_cell (o : Rotation) (H Q N J t U r c B D x j : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (h : Γ ⊢[PRAAx] imageGuard o H Q J t U r x j)
    (h' : Γ ⊢[PRAAx] imageGuard o H Q J t U r (succ x) j) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] distanceBounded (ap3 horizontalF x j (data J S U r c))
      (ap3 (advance (primitiveF o)) x j (primitiveData H Q N J t U r c))
      (B*cellA H Q N S) (D*cellD H Q N S) := by
  let S := t*rawDen r
  let f := primitiveF o
  let u := primitiveData H Q N J t U r c
  have hS := positive_product _ _ ht (raw_den_positive r)
  have step := (centered_displacement J x (succ x) S j U j U hS).eqTrans
    (horizontal_displacement x S j U hS)
  have actual := (RetainedInteriorWeightedPole.horizontal_at x j J S U r c).eqTrans
    (original_weight (horizontalStep S) c r (centered J x S j U) _ step.eqSymm)
  have prim := (advance_at (Γ := Γ) f x j u).eqTrans
    ((qsub_congr (primitive_at o H Q N J t U r c (succ x) j) (primitive_at o H Q N J t U r c x j)).eqTrans
      (multiplication_difference c _ _))
  exact weighted_row _ _ _ _ c B D _ _ hD (cell_den_positive H Q N S hQ hS) hc actual prim
    (rotated_grid_cell o H Q N J t U r x (succ x) j j hQ ht h h' (horizontal_grid_step J x S j U hS))

private theorem vertical_cell (o : Rotation) (H Q N J t U r c B D x j : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (h : Γ ⊢[PRAAx] imageGuard o H Q J t U r x j)
    (h' : Γ ⊢[PRAAx] imageGuard o H Q J t U r x (succ j)) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] distanceBounded (ap3 verticalF j x (data J S U r c))
      (ap3 (advance (transpose (primitiveF o))) j x (primitiveData H Q N J t U r c))
      (B*cellA H Q N S) (D*cellD H Q N S) := by
  let S := t*rawDen r
  let f := primitiveF o
  let u := primitiveData H Q N J t U r c
  have hS := positive_product _ _ ht (raw_den_positive r)
  have step := (centered_displacement J x x S j U (succ j) U hS).eqTrans
    (vertical_displacement x S j U hS)
  have actual := (RetainedInteriorWeightedPole.vertical_at x j J S U r c).eqTrans
    (original_weight (contourStep S) c r (centered J x S j U) _ step.eqSymm)
  have prim := (advance_at (Γ := Γ) (transpose f) j x u).eqTrans
    ((qsub_congr ((transpose_at f (succ j) x u).eqTrans (primitive_at o H Q N J t U r c x (succ j)))
      ((transpose_at f j x u).eqTrans (primitive_at o H Q N J t U r c x j))).eqTrans
        (multiplication_difference c _ _))
  exact weighted_row _ _ _ _ c B D _ _ hD (cell_den_positive H Q N S hQ hS) hc actual prim
    (rotated_grid_cell o H Q N J t U r x x j (succ j) hQ ht h h' (vertical_grid_step J x S j U hS))

/-- Every vertex on a horizontal strip edge, including its right endpoint. -/
def horizontalGuard (o : Rotation) (H Q J t U r x y W : PTm n) : Fm PTm n := .all
  ((le (Syn.shift x) (var 0) ⋏ le (var 0) (Syn.shift (x+W))) ⟶
    imageGuard o (Syn.shift H) (Syn.shift Q) (Syn.shift J) (Syn.shift t) (Syn.shift U) (Syn.shift r)
      (var 0) (Syn.shift y))

/-- Every vertex on an upward strip edge, including its upper endpoint. -/
def verticalGuard (o : Rotation) (H Q J t U r x y W : PTm n) : Fm PTm n := .all
  ((le (Syn.shift y) (var 0) ⋏ le (var 0) (Syn.shift (y+W))) ⟶
    imageGuard o (Syn.shift H) (Syn.shift Q) (Syn.shift J) (Syn.shift t) (Syn.shift U) (Syn.shift r)
      (Syn.shift x) (var 0))

private theorem shift_add (a b : PTm n) : Syn.shift (a+b) = Syn.shift a+Syn.shift b := by
  simp [Syn.shift]

ipra_subst horizontalGuard [Syn.subst_shift,Syn.shift_subst,shift_add]
ipra_subst verticalGuard [Syn.subst_shift,Syn.shift_subst,shift_add]

theorem horizontal_guard_at (o : Rotation) (H Q J t U r x y W j : PTm n)
    (h : Γ ⊢[PRAAx] horizontalGuard o H Q J t U r x y W)
    (lo : Γ ⊢[PRAAx] le x j) (hi : Γ ⊢[PRAAx] le j (x+W)) :
    Γ ⊢[PRAAx] imageGuard o H Q J t U r j y :=
  .impE (by simpa [horizontalGuard] using h.allE j) (.andI lo hi)

theorem vertical_guard_at (o : Rotation) (H Q J t U r x y W j : PTm n)
    (h : Γ ⊢[PRAAx] verticalGuard o H Q J t U r x y W)
    (lo : Γ ⊢[PRAAx] le y j) (hi : Γ ⊢[PRAAx] le j (y+W)) :
    Γ ⊢[PRAAx] imageGuard o H Q J t U r x j :=
  .impE (by simpa [verticalGuard] using h.allE j) (.andI lo hi)

private theorem horizontal_rows (o : Rotation) (H Q N J t U r c B D x y W : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (h : Γ ⊢[PRAAx] horizontalGuard o H Q J t U r x y W) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] termsDistance (segmentBody horizontalF) (segmentBody (advance (primitiveF o))) W
      (segmentData x y (data J S U r c)) (segmentData x y (primitiveData H Q N J t U r c))
      (B*cellA H Q N S) (D*cellD H Q N S) := by
  refine .allI (.impI ?_)
  let s (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (s W) :: Γ.map Fm.shift
  let j := s x+i
  let S := s t*rawDen (s r)
  have hs : Δ ⊢[PRAAx] horizontalGuard o (s H) (s Q) (s J) (s t) (s U) (s r) (s x) (s y) (s W) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,subst_horizontalGuard] using h.shift.wk
  have i0 : Δ ⊢[PRAAx] lt i (s W) := Prf.hyp0
  have lo : Δ ⊢[PRAAx] le (s x) j := le_add_right _ _
  have hi : Δ ⊢[PRAAx] le (succ j) (s x+s W) := le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left (s x) i0)
  have a := horizontal_guard_at _ _ _ _ _ _ _ _ _ _ _ hs lo (le_trans (le_succ_self j) hi)
  have b := horizontal_guard_at _ _ _ _ _ _ _ _ _ _ _ hs (le_trans lo (le_succ_self j)) hi
  have cs : Δ ⊢[PRAAx] bounded (s c) (s B) (s D) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded] using hc.shift.wk
  have p := horizontal_cell o (s H) (s Q) (s N) (s J) (s t) (s U) (s r) (s c) (s B) (s D) j (s y)
    (Order.shift_one_le hQ).wk (Order.shift_one_le ht).wk (Order.shift_one_le hD).wk cs a b
  have l := segment_at (Γ := Δ) horizontalF (s x) (s y) (data (s J) S (s U) (s r) (s c)) i
  have r' := segment_at (Γ := Δ) (advance (primitiveF o)) (s x) (s y)
    (primitiveData (s H) (s Q) (s N) (s J) (s t) (s U) (s r) (s c)) i
  simpa only [s,i,Δ,S,Syn.shift,subst_segmentData,subst_data,subst_primitiveData,subst_rawDen,
    subst_cellA,subst_cellD,PTm.subst_mul] using distance_congr l.eqSymm r'.eqSymm (.eqRefl _) (.eqRefl _) p

private theorem vertical_rows (o : Rotation) (H Q N J t U r c B D x y W : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (h : Γ ⊢[PRAAx] verticalGuard o H Q J t U r x y W) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] termsDistance (segmentBody verticalF) (segmentBody (advance (transpose (primitiveF o)))) W
      (segmentData y x (data J S U r c)) (segmentData y x (primitiveData H Q N J t U r c))
      (B*cellA H Q N S) (D*cellD H Q N S) := by
  refine .allI (.impI ?_)
  let s (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (s W) :: Γ.map Fm.shift
  let j := s y+i
  let S := s t*rawDen (s r)
  have hs : Δ ⊢[PRAAx] verticalGuard o (s H) (s Q) (s J) (s t) (s U) (s r) (s x) (s y) (s W) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,subst_verticalGuard] using h.shift.wk
  have i0 : Δ ⊢[PRAAx] lt i (s W) := Prf.hyp0
  have lo : Δ ⊢[PRAAx] le (s y) j := le_add_right _ _
  have hi : Δ ⊢[PRAAx] le (succ j) (s y+s W) := le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left (s y) i0)
  have a := vertical_guard_at _ _ _ _ _ _ _ _ _ _ _ hs lo (le_trans (le_succ_self j) hi)
  have b := vertical_guard_at _ _ _ _ _ _ _ _ _ _ _ hs (le_trans lo (le_succ_self j)) hi
  have cs : Δ ⊢[PRAAx] bounded (s c) (s B) (s D) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded] using hc.shift.wk
  have p := vertical_cell o (s H) (s Q) (s N) (s J) (s t) (s U) (s r) (s c) (s B) (s D) (s x) j
    (Order.shift_one_le hQ).wk (Order.shift_one_le ht).wk (Order.shift_one_le hD).wk cs a b
  have l := segment_at (Γ := Δ) verticalF (s y) (s x) (data (s J) S (s U) (s r) (s c)) i
  have r' := segment_at (Γ := Δ) (advance (transpose (primitiveF o))) (s y) (s x)
    (primitiveData (s H) (s Q) (s N) (s J) (s t) (s U) (s r) (s c)) i
  simpa only [s,i,Δ,S,Syn.shift,subst_segmentData,subst_data,subst_primitiveData,subst_rawDen,
    subst_cellA,subst_cellD,PTm.subst_mul] using distance_congr l.eqSymm r'.eqSymm (.eqRefl _) (.eqRefl _) p

/-- The original weighted-pole terms have a small absolute signed sum
on any aligned subrectangle whose four sides meet the same half-plane
margin, including all exterior strips. -/
theorem weighted_rectangle_error (o : Rotation) (H Q N J t U r c B D x y W V : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (ht : Γ ⊢[PRAAx] le one t)
    (hD : Γ ⊢[PRAAx] le one D) (hc : Γ ⊢[PRAAx] bounded c B D)
    (hb : Γ ⊢[PRAAx] horizontalGuard o H Q J t U r x y W)
    (hTop : Γ ⊢[PRAAx] horizontalGuard o H Q J t U r x (y+V) W)
    (hr : Γ ⊢[PRAAx] verticalGuard o H Q J t U r (x+W) y V)
    (hl : Γ ⊢[PRAAx] verticalGuard o H Q J t U r x y V) :
    let S := t*rawDen r
    Γ ⊢[PRAAx] distanceBounded (rectangle horizontalF verticalF x y (data J S U r c) W V)
      qzero (two*(W+V)*(B*cellA H Q N S)) (D*cellD H Q N S) := by
  let S := t*rawDen r
  let a := B*cellA H Q N S
  let d := D*cellD H Q N S
  have hS := positive_product _ _ ht (raw_den_positive r)
  have hd : Γ ⊢[PRAAx] le one d := positive_product _ _ hD (cell_den_positive H Q N S hQ hS)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by dsimp [a,S]; ipra_ring) (.eqRefl _)
    (rectangle_error horizontalF verticalF (primitiveF o) x y (data J S U r c) (primitiveData H Q N J t U r c)
      W V a a a a d hd
      (horizontal_rows o H Q N J t U r c B D x y W hQ ht hD hc hb)
      (horizontal_rows o H Q N J t U r c B D x (y+V) W hQ ht hD hc hTop)
      (vertical_rows o H Q N J t U r c B D (x+W) y V hQ ht hD hc hr)
      (vertical_rows o H Q N J t U r c B D x y V hQ ht hD hc hl))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRotatedPoleRectangle
