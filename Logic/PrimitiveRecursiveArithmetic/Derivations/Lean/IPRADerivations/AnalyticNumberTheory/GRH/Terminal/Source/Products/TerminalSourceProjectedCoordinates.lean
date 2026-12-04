import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalGoodProjectionNorm

/-!
# The actual projected source coordinates in the common filling table

Each class and chosen column has the original group source coordinates and
one column of coefficients, including the group order factor. The compiled
class table reads the coordinates of the corresponding matrix product.
Applying the same filling matrix reads exactly the projected filling vector.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalSourceShortNorm (classRows subst_classRows sourceShortNorm sourceClassNormCaps source_short_norm_le_class_count class_count_scale)
open TerminalFillingValueRows (valueRows subst_valueRows)
open TerminalRowGramDiagonal (normBody norm_body_at diagonalValue)
open GaussianRationalMetric (qnormSq subst_qnormSq)
open TerminalRowGramVariation (entriesBounded subst_entriesBounded)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps)
open RationalArgmin (rationalLE rationalLE_congr rationalEq_congr)
open RationalConvexSecants (scale)

local notation "unitWeight" => (one : PTm 2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- An original group coordinate matrix followed by its column of scaled coefficients. -/
def block (P p j : PTm n) : PTm n := cell P p j

def inputs (P p j : PTm n) : PTm n := fstT (block P p j)
def coefficients (P p j : PTm n) : PTm n := sndT (block P p j)

def projectedColumn (P N q p j : PTm n) : PTm n :=
  rightMap (inputs P p j) (coefficients P p j) N q one

ipra_subst block [subst_cell]
ipra_subst inputs
ipra_subst coefficients
ipra_subst projectedColumn [subst_rightMap, PTm.subst_succ, PTm.subst_zero]

private def coordinateData (P N q p : PTm n) : PTm n := pairT (pairT P p) (pairT N q)
private def coordinateBody : PTm 3 :=
  cell (projectedColumn (fstT (fstT (var 2))) (fstT (sndT (var 2))) (sndT (sndT (var 2)))
    (sndT (fstT (var 2))) (var 1)) (var 0) zero

def projectedClass (P N k q p : PTm n) : PTm n := table coordinateBody N k (coordinateData P N q p)

ipra_subst coordinateData
ipra_subst projectedClass [subst_table]

private def classesData (P N k q : PTm n) : PTm n := pairT P (pairT N (pairT k q))
private def classesBody : PTm 2 := projectedClass (fstT (var 1)) (fstT (sndT (var 1)))
  (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- The ordered class tables, in the same coordinate format as the source observer. -/
def projectedCoordinates (P c N k q : PTm n) : PTm n := sequence classesBody c (classesData P N k q)

ipra_subst classesData
ipra_subst projectedCoordinates [subst_sequence]

theorem projected_class_at (P c N k q p : PTm n) (hp : Γ ⊢[PRAAx] lt p c) :
    Γ ⊢[PRAAx] entry (projectedCoordinates P c N k q) p ≐ projectedClass P N k q p := by
  let d := classesData P N k q
  have first : Γ ⊢[PRAAx] fstT d ≐ P := fst_pair _ _
  have t : Γ ⊢[PRAAx] sndT d ≐ pairT N (pairT k q) := snd_pair _ _
  have widths := (congrSnd t).eqTrans (snd_pair N (pairT k q))
  apply (sequence_decode classesBody hp).eqTrans
  simp only [classesBody, inst2, subst_projectedClass, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (projectedClass (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [first, t.fstE, widths.fstE, widths.sndE, .eqRefl p] using [subst_projectedClass]

theorem projected_coordinate_at (P c N k q p r j : PTm n) (hp : Γ ⊢[PRAAx] lt p c)
    (hr : Γ ⊢[PRAAx] lt r N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (entry (projectedCoordinates P c N k q) p) r j ≐ cell (projectedColumn P N q p j) r zero := by
  let d := coordinateData P N q p
  have left : Γ ⊢[PRAAx] fstT d ≐ pairT P p := fst_pair _ _
  have right : Γ ⊢[PRAAx] sndT d ≐ pairT N q := snd_pair _ _
  refine (cell_congr (projected_class_at P c N k q p hp) (.eqRefl r) (.eqRefl j)).eqTrans
    ((table_lookup coordinateBody N k d r j hr hj).eqTrans ?_)
  simp only [coordinateBody, subst_cell, subst_projectedColumn, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, PTm.subst_zero]
  ipra_congr (cell (projectedColumn (var 0) (var 1) (var 2) (var 3) (var 4)) (var 5) zero : PTm 6)
    with [left.fstE, right.fstE, right.sndE, left.sndE, .eqRefl j, .eqRefl r]
    using [subst_projectedColumn, subst_cell, PTm.subst_zero]

/-- Filling a column of the projected class table reads the same one-column group product. -/
theorem filled_projected_column_at (F P c b N k q p r j : PTm n) (hp : Γ ⊢[PRAAx] lt p c)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (classRows F (projectedCoordinates P c N k q) b N k p) r j ≐
      cell (valueRows F (projectedColumn P N q p j) b N one) r zero := by
  let X := entry (projectedCoordinates P c N k q) p
  let Y := projectedColumn P N q p j
  refine (right_map_cell F X b N k r j hr hj).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
      (right_map_cell F Y b N one r zero hr (zero_lt_succ zero)).eqSymm)
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh N) :: Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let X' := entry (projectedCoordinates (sh P) (sh c) (sh N) (sh k) (sh q)) (sh p)
  let Y' := projectedColumn (sh P) (sh N) (sh q) (sh p) (sh j)
  have input := projected_coordinate_at (Γ := Δ) (sh P) (sh c) (sh N) (sh k) (sh q) (sh p) i (sh j)
    (Order.shift_lt hp).wk Prf.hyp0 (Order.shift_lt hj).wk
  have e := (scalar_body_at (Γ := Δ) (sh F) X' (sh r) (sh j) i).eqTrans
    ((qmul_congr (.eqRefl _) input).eqTrans (scalar_body_at (sh F) Y' (sh r) zero i).eqSymm)
  simpa only [Δ, sh, i, X, Y, X', Y', Syn.shift, subst_scalarData, subst_projectedCoordinates, subst_projectedColumn,
    subst_entry, PTm.subst_zero] using e

private theorem projected_class_diagonal (F P c b N k q p j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] diagonalValue unitWeight (classRows F (projectedCoordinates P c N k q) b N k p) b zero j ≐
      diagonalValue unitWeight (valueRows F (projectedColumn P N q p j) b N one) b zero zero := by
  let X := classRows F (projectedCoordinates P c N k q) b N k p
  let Y := valueRows F (projectedColumn P N q p j) b N one
  apply RationalFiniteSum.sum_ext _ _ _ _ _
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh b) :: Γ.map Fm.shift
  let r : PTm (n+1) := var 0
  let X' := classRows (sh F) (projectedCoordinates (sh P) (sh c) (sh N) (sh k) (sh q)) (sh b) (sh N) (sh k) (sh p)
  let Y' := valueRows (sh F) (projectedColumn (sh P) (sh N) (sh q) (sh p) (sh j)) (sh b) (sh N) one
  have read := filled_projected_column_at (Γ := Δ) (sh F) (sh P) (sh c) (sh b) (sh N) (sh k) (sh q) (sh p) r (sh j)
    (Order.shift_lt hp).wk Prf.hyp0 (Order.shift_lt hj).wk
  have e : Δ ⊢[PRAAx] qnormSq (cell X' r (sh j)) ≐ qnormSq (cell Y' r zero) := by
    ipra_congr (qnormSq (var 0) : PTm 1) with [read] using [subst_qnormSq]
  have terms := (norm_body_at (Γ := Δ) unitWeight X' zero (sh j) r).eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) e).eqTrans (norm_body_at unitWeight Y' zero zero r).eqSymm)
  have cmp := rationalEq_congr (.eqRefl _) terms (RationalArgmin.antisymm (RationalArgmin.reflexive _) (RationalArgmin.reflexive _))
  simpa only [Δ, sh, r, X, Y, X', Y', Syn.shift, RationalFiniteSum.term, subst_pairT, subst_classRows,
    subst_projectedCoordinates, subst_valueRows, subst_projectedColumn, PTm.subst_succ, PTm.subst_zero] using cmp

/-- The original finite chain energy and coefficient bounds, on each class of this column. -/
def projectionInput (F P b N q j L p : PTm n) : Fm PTm n :=
  entriesBounded (coefficients P p j) q one q ⋏
    columnCaps unitWeight (valueRows F (inputs P p j) b N q) b q zero L

ipra_subst projectionInput [subst_entriesBounded, subst_columnCaps, subst_valueRows, subst_inputs, subst_coefficients,
  PTm.subst_succ, PTm.subst_zero]

def projectionInputs (F P c b N q j L : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift c) ⟶ projectionInput (Syn.shift F) (Syn.shift P) (Syn.shift b) (Syn.shift N)
      (Syn.shift q) (Syn.shift j) (Syn.shift L) (var 0))

ipra_subst projectionInputs [subst_lt, subst_projectionInput, Syn.subst_shift, Syn.shift_subst]

def projectionFactor (c q : PTm n) : PTm n := c*((q*q)*(q*q))

ipra_subst projectionFactor

/-- The exact source norm of a chosen projected column has the original class-count times
group-order-to-the-fourth cap, on the same coordinate table read by the determinant. -/
theorem source_projected_norm_bound (F P c b N k q j L : PTm n)
    (hj : Γ ⊢[PRAAx] lt j k) (h : Γ ⊢[PRAAx] projectionInputs F P c b N q j L) :
    Γ ⊢[PRAAx] rationalLE (sourceShortNorm F (projectedCoordinates P c N k q) c b N k j) (scale (projectionFactor c q) L) := by
  let v := (q*q)*(q*q)
  let X := projectedCoordinates P c N k q
  have caps : Γ ⊢[PRAAx] sourceClassNormCaps F X c b N k j (scale v L) := by
    refine .allI (.impI ?_)
    let sh (t : PTm n) := Syn.shift t
    let Δ := lt (var 0) (sh c) :: Γ.map Fm.shift
    let p : PTm (n+1) := var 0
    have shift : Δ ⊢[PRAAx] projectionInputs (sh F) (sh P) (sh c) (sh b) (sh N) (sh q) (sh j) (sh L) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_projectionInputs] using h.shift.wk
    have rule : Δ ⊢[PRAAx] lt p (sh c) ⟶ projectionInput (sh F) (sh P) (sh b) (sh N) (sh q) (sh j) (sh L) p := by
      simpa only [projectionInputs, Fm.subst_imp, subst_lt, subst_projectionInput, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift] using shift.allE p
    have inp := rule.impE Prf.hyp0
    have actual := TerminalGoodProjectionNorm.good_projection_filling_norm_bound (sh F) (inputs (sh P) p (sh j))
      (coefficients (sh P) p (sh j)) (sh b) (sh N) (sh q) (sh L) inp.andE₁ inp.andE₂
    have equal := projected_class_diagonal (sh F) (sh P) (sh c) (sh b) (sh N) (sh k) (sh q) p (sh j)
      Prf.hyp0 (Order.shift_lt hj).wk
    simpa only [Δ, sh, p, v, X, Syn.shift, subst_projectedCoordinates, scale, RationalArithmetic.subst_multiply, GaussianRationalSyntheticBounds.subst_natCode, PTm.subst_mul] using
      rationalLE_congr equal.eqSymm (.eqRefl _) actual
  exact rationalLE_congr (.eqRefl _) (class_count_scale c v L)
    (source_short_norm_le_class_count F X c b N k j (scale v L) hj (RationalArithmetic.multiply_guard _ _) caps)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceProjectedCoordinates
