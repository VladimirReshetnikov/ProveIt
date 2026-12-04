import IPRADerivations.AnalyticNumberTheory.GRH.TerminalFillingGramTransport
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowGramHadamardSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowGramVariation
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianGridSumSquaredNorm

/-!
# The finite good-projection norm on one source class

The columns of a filling-value table are the chain values at the
original translated group elements. The projector coefficient table
contains the coefficients after multiplying by the order of the group.
The estimate retains that exact group order to the fourth power.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGoodProjectionNorm

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowGramDiagonal (diagonalValue norm_body_at)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps column_caps_at)
open TerminalRowGramVariation (entriesBounded subst_entriesBounded entry_bound_at)
open TerminalFillingValueRows (valueRows)
open TerminalFillingGramTransport (right_map_compose)
open GaussianFiniteSumSquaredNorm (squared_norm_nonnegative normBody norm_term)
open GaussianGridSumSquaredNorm (squareGrid columnEnergyCaps column_square row_energy_group_order_bound)
open GaussianRationalFubini (row column rowBody columnBody rowSumBody row_entry column_entry row_sum_at)
open GaussianRationalHorner (qmul subst_qmul qmul_represents positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents nonnegative_of_lower)
open GaussianRationalMetric (qnormSq subst_qnormSq qnormSq_canonical qnormSq_represents bounded squaredTolerance)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_nonnegative)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open RationalConvexSecants (scale)
open RationalArgmin (rationalLE rationalLE_congr rationalEq_congr transitive)
open RationalAlgebra (multiply_commutative multiply_congr multiply_monotone_right)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "gsum" => GaussianRationalFiniteSum.sum
local notation "rsum" => RationalFiniteSum.sum
local notation "unitWeight" => (one : PTm 2)

private theorem norm_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) : Γ ⊢[PRAAx] qnormSq u ≐ qnormSq v := by
  ipra_congr (qnormSq (var 0) : PTm 1) with [h] using [subst_qnormSq]

private theorem norm_product (u v : PTm n) :
    Γ ⊢[PRAAx] qnormSq (qmul u v) ≐ RationalArithmetic.multiply (qnormSq u) (qnormSq v) := by
  let a := rawGaussian u
  let b := rawGaussian v
  let D := rawDen u
  let E := rawDen v
  have hD := raw_den_positive (Γ := Γ) u
  have hE := raw_den_positive (Γ := Γ) v
  have hDE := positive_product D E hD hE
  have pu := raw_represents (Γ := Γ) u
  have pv := raw_represents (Γ := Γ) v
  have left := qnormSq_represents (qmul u v) (ComplexLogarithmRemainder.mul a b) (D*E) hDE
    (qmul_represents u v a b D E hD hE pu pv)
  have right := RationalRepresentations.represents_multiply _ _ _ _ _ _
    (qnormSq_represents u a D hD pu) (qnormSq_represents v b E hE pv)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (qnormSq_canonical _)
    (RationalArithmetic.multiply_guard _ _) left right (positive_product _ _ hDE hDE)
    (positive_product _ _ (positive_product _ _ hD hD) (positive_product _ _ hE hE))
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  have norm := natEq (ComplexLogarithmRemainder.normSq_mul (Γ := Γ) a b)
  simp only [Q.mk_mul, map_mul] at norm
  rw [norm]
  ring

private theorem group_product_bound (u v q : PTm n) (hv : Γ ⊢[PRAAx] bounded v q one) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qmul u v)) (scale (q*q) (qnormSq u)) := by
  have tol : Γ ⊢[PRAAx] squaredTolerance q one ≐ natCode (q*q) := by
    unfold squaredTolerance natCode
    ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 1) : PTm 2)
      with [.eqRefl (q*q), one_mul one] using [RationalIntegerNormalization.subst_normalize, ZT.subst_ofNat]
  have size := rationalLE_congr (.eqRefl _) tol hv
  have pos := nonnegative_of_lower _ _ (natCode_nonnegative zero) (squared_norm_nonnegative (Γ := Γ) u)
  have product := multiply_monotone_right _ _ (qnormSq u) pos size
  exact rationalLE_congr ((multiply_commutative (qnormSq v) (qnormSq u)).eqTrans (norm_product u v).eqSymm)
    (.eqRefl _) product

/-- Multiply each original chain value by its own original group coefficient. -/
def groupEntry : PTm 3 :=
  qmul (cell (fstT (var 2)) (var 0) (var 1)) (cell (sndT (var 2)) (var 1) zero)

private theorem group_entry_at (A C r j : PTm n) :
    Γ ⊢[PRAAx] inst3 groupEntry r j (pairT A C) ≐ qmul (cell A r j) (cell C j zero) := by
  simp only [groupEntry, inst3, subst_qmul, subst_cell, subst_fstT, subst_sndT, PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact qmul_congr (GaussianScalarColumnSelection.cell_congr (fst_pair A C) (.eqRefl _) (.eqRefl _))
    (GaussianScalarColumnSelection.cell_congr (snd_pair A C) (.eqRefl _) (.eqRefl _))

private theorem row_projection_at (A C b q r : PTm n) (hr : Γ ⊢[PRAAx] lt r b) :
    Γ ⊢[PRAAx] row groupEntry r q (pairT A C) ≐ cell (rightMap A C b q one) r zero := by
  have last := right_map_cell A C b q one r zero hr (le_refl one)
  refine (?_ : Γ ⊢[PRAAx] row groupEntry r q (pairT A C) ≐ scalarDot A C q r zero).eqTrans last.eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody groupEntry) scalarBody q
    (pairT r (pairT A C)) (scalarData A C r zero) (.allI (.impI ?_))
  let j : PTm (n+1) := var 0
  let Δ := lt j (Syn.shift q) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let C' := Syn.shift C
  let r' := Syn.shift r
  have e := (row_entry (Γ := Δ) groupEntry r' j (pairT A' C')).eqTrans
    ((group_entry_at A' C' r' j).eqTrans (scalar_body_at (Γ := Δ) A' C' r' zero j).eqSymm)
  simpa only [Δ, j, A', C', r', Syn.shift, subst_pairT, subst_scalarData, PTm.subst_zero] using e

private theorem unit_norm_at (A j r : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term (TerminalRowGramDiagonal.normBody unitWeight) r
      (pairT A (pairT zero (pairT j j))) ≐ qnormSq (cell A r j) := by
  have first : Γ ⊢[PRAAx] inst2 (TerminalRowGramDiagonal.normBody unitWeight) r
      (pairT A (pairT zero (pairT j j))) ≐ RationalArithmetic.multiply (natCode one) (qnormSq (cell A r j)) := by
    simpa only [inst2, PTm.subst_succ, PTm.subst_zero] using norm_body_at (Γ := Γ) unitWeight A zero j r
  exact first.eqTrans ((multiply_commutative _ _).eqTrans
    (RationalSumConstants.multiply_one_right _ (qnormSq_canonical (cell A r j))))

private theorem scaled_column_bound (A C b q t : PTm n)
    (hb : Γ ⊢[PRAAx] entriesBounded C q one q) (ht : Γ ⊢[PRAAx] lt t q) :
    Γ ⊢[PRAAx] rationalLE (fstT (column (squareGrid groupEntry) t b (pairT A C)))
      (scale (q*q) (diagonalValue unitWeight A b zero t)) := by
  let data := pairT A (pairT zero (pairT t t))
  let S := TerminalRowGramDiagonal.normBody unitWeight
  let F := normBody (columnBody groupEntry)
  let w := natCode (q*q)
  have amp := sum_homogeneous (Γ := Γ) S b w data
  refine rationalLE_congr (column_square groupEntry t b (pairT A C)).eqSymm amp ?_
  refine RationalFiniteSum.sum_monotone F (scaledBody S) b (pairT t (pairT A C)) (pairT w data) (.allI (.impI ?_))
  let r : PTm (n+1) := var 0
  let Δ := lt r (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let C' := Syn.shift C
  let t' := Syn.shift t
  let q' := Syn.shift q
  let w' := natCode (q'*q')
  let d := pairT A' (pairT zero (pairT t' t'))
  have hb' : Δ ⊢[PRAAx] entriesBounded C' q' one q' := by
    simpa only [Δ, C', q', Fm.shift, Syn.shift, subst_entriesBounded, PTm.subst_succ, PTm.subst_zero] using hb.shift.wk
  have hc := entry_bound_at C' q' one q' t' zero hb' (Order.shift_lt ht).wk (le_refl one)
  have left := norm_congr ((column_entry (Γ := Δ) groupEntry r t' (pairT A' C')).eqTrans
    (group_entry_at A' C' r t'))
  have right := (scaled_term (Γ := Δ) S r w' d).eqTrans
    (multiply_congr (.eqRefl _) (unit_norm_at A' t' r))
  simpa only [Δ, A', C', t', q', w', d, F, w, data, r, Syn.shift, subst_pairT, subst_natCode, norm_term,
    PTm.subst_mul, PTm.subst_zero] using
    rationalLE_congr left.eqSymm right.eqSymm (group_product_bound _ _ q' hc)

private theorem row_energy_read (A C b q : PTm n) :
    Γ ⊢[PRAAx] rsum (normBody (rowSumBody groupEntry)) b (pairT q (pairT A C)) ≐
      diagonalValue unitWeight (rightMap A C b q one) b zero zero := by
  refine RationalFiniteSum.sum_ext _ _ _ _ _ (.allI (.impI ?_))
  let r : PTm (n+1) := var 0
  let Δ := lt r (Syn.shift b) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let C' := Syn.shift C
  let b' := Syn.shift b
  let q' := Syn.shift q
  have hr : Δ ⊢[PRAAx] lt r b' := Prf.hyp0
  have cell := (row_sum_at (Γ := Δ) groupEntry r q' (pairT A' C')).eqTrans
    (row_projection_at A' C' b' q' r hr)
  have left := norm_congr cell
  have right := unit_norm_at (Γ := Δ) (rightMap A' C' b' q' one) zero r
  simpa only [Δ, A', C', b', q', r, Syn.shift, subst_pairT, subst_rightMap, PTm.subst_zero, PTm.subst_succ, norm_term]
    using rationalEq_congr left.eqSymm right.eqSymm (.eqRefl _)

/-- At one source class, the full squared norm of the actual good projection
has the group-order factor q⁴ and no filling-dimension factor. -/
theorem good_projection_norm_bound (A C b q L : PTm n)
    (coeff : Γ ⊢[PRAAx] entriesBounded C q one q)
    (chain : Γ ⊢[PRAAx] columnCaps unitWeight A b q zero L) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue unitWeight (rightMap A C b q one) b zero zero)
      (scale ((q*q)*(q*q)) L) := by
  refine rationalLE_congr (row_energy_read A C b q) (.eqRefl _) ?_
  refine row_energy_group_order_bound groupEntry b q (pairT A C) L (.allI (.impI ?_))
  let t : PTm (n+1) := var 0
  let Δ := lt t (Syn.shift q) :: Γ.map Fm.shift
  let A' := Syn.shift A
  let C' := Syn.shift C
  let b' := Syn.shift b
  let q' := Syn.shift q
  let L' := Syn.shift L
  have ht : Δ ⊢[PRAAx] lt t q' := Prf.hyp0
  have coeff' : Δ ⊢[PRAAx] entriesBounded C' q' one q' := by
    simpa only [Δ, C', q', Fm.shift, Syn.shift, subst_entriesBounded, PTm.subst_succ, PTm.subst_zero] using coeff.shift.wk
  have chain' : Δ ⊢[PRAAx] columnCaps unitWeight A' b' q' zero L' := by
    simpa only [Δ, A', b', q', L', Fm.shift, Syn.shift, subst_columnCaps, PTm.subst_zero] using chain.shift.wk
  have energy := column_caps_at unitWeight A' b' q' zero L' t chain' ht
  have monotone := RationalArithmetic.multiply_monotone (natCode (q'*q')) _ _ (natCode_nonnegative _) energy
  simpa only [Δ, t, A', C', b', q', L', Syn.shift, subst_pairT, scale, RationalArithmetic.subst_multiply,
    subst_natCode, PTm.subst_mul] using transitive (scaled_column_bound A' C' b' q' t coeff' ht) monotone

/-- Apply the same estimate to the projected Weyl coordinates before the
integral filling map. Matrix composition preserves all of the actual rows. -/
theorem good_projection_filling_norm_bound (F X C b N q L : PTm n)
    (coeff : Γ ⊢[PRAAx] entriesBounded C q one q)
    (chain : Γ ⊢[PRAAx] columnCaps unitWeight (valueRows F X b N q) b q zero L) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue unitWeight (valueRows F (rightMap X C N q one) b N one) b zero zero)
      (scale ((q*q)*(q*q)) L) := by
  have rows := right_map_compose (Γ := Γ) F X C b N q one
  have energy : Γ ⊢[PRAAx] diagonalValue unitWeight (rightMap (valueRows F X b N q) C b q one) b zero zero ≐
      diagonalValue unitWeight (valueRows F (rightMap X C N q one) b N one) b zero zero := by
    unfold valueRows
    ipra_congr (diagonalValue unitWeight (var 0) (var 1) zero zero : PTm 2)
      with [rows, .eqRefl b] using [TerminalRowGramDiagonal.subst_diagonalValue, PTm.subst_zero]
  exact rationalLE_congr energy (.eqRefl _) (good_projection_norm_bound (valueRows F X b N q) C b q L coeff chain)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGoodProjectionNorm
