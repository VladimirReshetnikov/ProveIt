import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLaplace
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLastRowTransport
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-!
# Remove the first scalar block of the actual determinant

The existing row selector moves the first row to the end, so both its
own determinant and the transported determinant have the same cofactor
sign. The retained table reads the original successor rows and columns.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qmul qzero qmul_canonical)
open GaussianRationalSyntheticDivision
  (qone qone_canonical qzero_canonical qzero_add qadd_congr qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qadd_commutative qmul_associative qmul_one_right)
open GaussianPolynomialDeterminantTerms (cell one_mul_canonical)
open GaussianRationalFiberVandermonde (table table_lookup delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianScalarDeterminant (scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr scalar_det_canonical)
open GaussianScalarDeterminantLaplace
  (expansion expansionBody expansion_body_at summand rowWeight unitSign unit_sign_canonical sign_bit_even sign_bit_odd)
open GaussianScalarDeterminantLastRowProduct (minorTable minor_lookup cell_congr)
open GaussianScalarDeterminantLastRowTransport
  (moveBody moveToLast moved_last_lookup moved_other_lookup move_body_at move_index_last move_index_other)
open GaussianScalarDeterminantRowSelection (selectorTable selector_lookup)
open GaussianScalarIdentityDeterminant (identityTable identity_lookup identity_det)
open GaussianRationalFiniteSum (sum_shift_first)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianTranslatedNonconstant (recode recode_congr recode_eq recode_canonical)
open GaussianRationalValueEquality (valueEqual equal_values_of_recode_equal)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_after)

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def tailBody : PTm 3 := cell (var 2) (succ (var 0)) (succ (var 1))

/-- The ordered live tail is the first row and column deleted. -/
def tailTable (A m : PTm n) : PTm n := table tailBody m m A

ipra_subst tailTable

theorem tail_lookup (A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (tailTable A m) i j ≐ cell A (succ i) (succ j) := by
  simpa [tailTable, tailBody] using table_lookup tailBody m m A i j hi hj

/-- The remaining `m` columns of a specified row contain exact scalar zeros. -/
def zeroAfterFirstColumn (A m r : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift A) (Syn.shift r) (succ (var 0)) ≐ qzero)

ipra_subst zeroAfterFirstColumn [Syn.subst_shift, Syn.shift_subst]

theorem zero_after_first_at (A m r j : PTm n) (h : Γ ⊢[PRAAx] zeroAfterFirstColumn A m r)
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] cell A r (succ j) ≐ qzero := by
  have rule : Γ ⊢[PRAAx] lt j m ⟶ cell A r (succ j) ≐ qzero := by
    simpa [zeroAfterFirstColumn] using h.allE j
  exact .impE rule hj

private theorem succ_live {i m : PTm n} (h : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (succ i) (succ m) := Order.succ_le_succ h

private theorem first_of_last_row (A m : PTm n) (h : Γ ⊢[PRAAx] zeroAfterFirstColumn A m m) :
    Γ ⊢[PRAAx] scalarDet A (succ m) ≐ summand A m zero := by
  let x := pairT A m
  let t := expansionBody
  let s := summand A m zero
  have suffix : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (shiftBody t) m x ≐ qzero := by
    refine sum_zero_of_terms _ _ _ (.allI (.impI ?_))
    let A' := Syn.shift A
    let m' := Syn.shift m
    let j : PTm (n+1) := var 0
    let Δ := lt j m' :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
    have h' : Δ ⊢[PRAAx] zeroAfterFirstColumn A' m' m' := by
      simpa only [Δ, A', m', Fm.shift, Syn.shift, subst_zeroAfterFirstColumn] using h.shift.wk
    have zeroCell := zero_after_first_at A' m' m' j h' hj
    have term : Δ ⊢[PRAAx] inst2 t (succ j) (pairT A' m') ≐ qzero :=
      (expansion_body_at A' m' (succ j)).eqTrans
        ((qmul_congr ((qmul_congr (.eqRefl _) zeroCell).eqTrans (qmul_zero_right _)) (.eqRefl _)).eqTrans
          (qmul_zero_left _))
    simpa only [Δ, A', m', j, x, Syn.shift, subst_pairT, inst2_shiftBody] using term
  exact (GaussianScalarDeterminantLaplace.last_row_expansion A m).eqTrans
    ((sum_shift_first t m x).eqTrans ((qadd_congr (expansion_body_at A m zero) suffix).eqTrans
      ((qadd_commutative s qzero).eqTrans (qzero_add s (qmul_canonical _ _)))))

private def selector (m : PTm n) : PTm n := selectorTable moveBody (succ m) (pairT m zero)

ipra_subst selector

private theorem selector_last (m j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ m)) :
    Γ ⊢[PRAAx] cell (selector m) m j ≐ delta zero j := by
  have e := (move_body_at (Γ := Γ) m zero m).eqTrans (move_index_last m zero)
  exact (selector_lookup moveBody (succ m) (pairT m zero) m j (le_refl _) hj).eqTrans (by
    ipra_congr (delta (var 0) (var 1) : PTm 2) with [e, .eqRefl j])

private theorem selector_other (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j (succ m)) : Γ ⊢[PRAAx] cell (selector m) i j ≐ delta (succ i) j := by
  have e := (move_body_at (Γ := Γ) m zero i).eqTrans
    ((move_index_other m zero i hi).eqTrans (slot_after zero i (zero_le _)))
  exact (selector_lookup moveBody (succ m) (pairT m zero) i j
    (lt_of_lt_of_le hi (le_succ_self _)) hj).eqTrans (by
      ipra_congr (delta (var 0) (var 1) : PTm 2) with [e, .eqRefl j])

private theorem delta_succ (i j : PTm n) : Γ ⊢[PRAAx] delta (succ i) (succ j) ≐ delta i j := by
  refine .orE (eq_or_ne i j) ?_ ?_
  · exact (delta_equal _ _ (congrSucc Prf.hyp0)).eqTrans (delta_equal _ _ Prf.hyp0).eqSymm
  · have h : neg (i ≐ j) :: Γ ⊢[PRAAx] neg (succ i ≐ succ j) :=
      .impI (.impE Prf.hyp1 ((pred_succ i).eqSymm.eqTrans ((congrPred Prf.hyp0).eqTrans (pred_succ j))))
    exact (delta_unequal _ _ h).eqTrans (delta_unequal _ _ Prf.hyp0).eqSymm

private theorem selector_minor_value (m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    valueEqual (cell (minorTable (selector m) m zero) i j) (cell (identityTable m) i j) := by
  have lookup := (minor_lookup (selector m) m zero i j hi hj).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl i) (slot_after zero j (zero_le _)))
  have e := lookup.eqTrans ((selector_other m i (succ j) hi (succ_live hj)).eqTrans
    ((delta_succ i j).eqTrans (identity_lookup m i j hi hj).eqSymm))
  exact equal_values_of_recode_equal _ _ (recode_congr e)

private theorem selector_minor_det (m : PTm n) :
    Γ ⊢[PRAAx] scalarDet (minorTable (selector m) m zero) m ≐ qone := by
  refine (scalar_det_congr _ (identityTable m) m ?_).eqTrans (identity_det m)
  refine .allI (.impI (.allI (.impI ?_)))
  let m' := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m' :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 1) m' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift m) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
  simpa only [Δ, m', Syn.shift, subst_selector, GaussianScalarDeterminantLastRowProduct.subst_minorTable,
    GaussianScalarIdentityDeterminant.subst_identityTable, Syn.subst_var, Fin.succ_zero_eq_one, ConciseIPRA.PTm.subst_zero] using
    selector_minor_value m' (var 1) (var 0) hi hj

private theorem selector_det (m : PTm n) : Γ ⊢[PRAAx] scalarDet (selector m) (succ m) ≐ unitSign (m+zero) := by
  have zeros : Γ ⊢[PRAAx] zeroAfterFirstColumn (selector m) m m := by
    refine .allI (.impI ?_)
    let m' := Syn.shift m
    let Δ := lt (var 0) m' :: Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
    have e := (selector_last m' (succ (var 0)) (succ_live h)).eqTrans
      (delta_unequal zero _ (Common.ne_of_lt (zero_lt_succ _)))
    simpa only [Δ, m', Syn.shift, subst_selector] using e
  have first : Γ ⊢[PRAAx] cell (selector m) m zero ≐ qone :=
    (selector_last m zero (zero_lt_succ m)).eqTrans (delta_equal _ _ (.eqRefl _))
  let sign := unitSign (m+zero)
  exact (first_of_last_row (selector m) m zeros).eqTrans
    ((qmul_congr (qmul_congr (.eqRefl sign) first) (selector_minor_det m)).eqTrans
      ((qmul_one_right _ (qmul_canonical _ _)).eqTrans (qmul_one_right sign (unit_sign_canonical _))))

private theorem moved_minor_value (A m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    valueEqual (cell (minorTable (moveToLast A m zero) m zero) i j) (cell (tailTable A m) i j) := by
  have skipI := slot_after (Γ := Γ) zero i (zero_le i)
  have skipJ := slot_after (Γ := Γ) zero j (zero_le j)
  let M := moveToLast A m zero
  have e := (minor_lookup M m zero i j hi hj).eqTrans
    ((cell_congr (.eqRefl M) (.eqRefl i) skipJ).eqTrans
      ((moved_other_lookup A m zero i (succ j) (zero_lt_succ m) hi (succ_live hj)).eqTrans
        (recode_congr ((cell_congr (.eqRefl A) skipI (.eqRefl (succ j))).eqTrans (tail_lookup A m i j hi hj).eqSymm))))
  exact equal_values_of_recode_equal _ _ ((recode_congr e).eqTrans (recode_eq _ (recode_canonical _)))

private theorem moved_minor_det (A m : PTm n) : Γ ⊢[PRAAx]
    scalarDet (minorTable (moveToLast A m zero) m zero) m ≐ scalarDet (tailTable A m) m := by
  refine scalar_det_congr _ _ m (.allI (.impI (.allI (.impI ?_))))
  let A' := Syn.shift (Syn.shift A)
  let m' := Syn.shift (Syn.shift m)
  let Δ := lt (var 0) m' :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 1) m' :=
    (Order.shift_lt (Γ := _ :: Γ.map Fm.shift) (a := var 0) (b := Syn.shift m) Prf.hyp0).wk
  have hj : Δ ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
  simpa only [Δ, A', m', Syn.shift, GaussianScalarDeterminantLastRowTransport.subst_moveToLast,
    GaussianScalarDeterminantLastRowProduct.subst_minorTable, subst_tailTable,
    Syn.subst_var, Fin.succ_zero_eq_one, ConciseIPRA.PTm.subst_zero] using moved_minor_value A' m' (var 1) (var 0) hi hj

private theorem sign_square (m : PTm n) : Γ ⊢[PRAAx] qmul (unitSign m) (unitSign m) ≐ qone := by
  refine .orE (par_cases m) ?_ ?_
  · have e := sign_bit_even (Γ := (par m ≐ zero) :: Γ) (par m) Prf.hyp0
    exact (qmul_congr e e).eqTrans (qmul_one_right _ qone_canonical)
  · have e := sign_bit_odd (Γ := (par m ≐ one) :: Γ) (par m) Prf.hyp0
    exact (qmul_congr e e).eqTrans ((GaussianScalarColumnSelection.negative_both_product _ _).eqTrans
      (qmul_one_right _ qone_canonical))

private theorem sign_cancel (m z : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul (unitSign m) (qmul (unitSign m) z) ≐ z :=
  (qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr (sign_square m) (.eqRefl z)).eqTrans (one_mul_canonical z hz))

/-- Split off the exact first entry if the other entries of its row
are zero. The tail determinant uses the same original row and column order. -/
theorem scalar_det_first_block (A m : PTm n) (h : Γ ⊢[PRAAx] zeroAfterFirstColumn A m zero) :
    Γ ⊢[PRAAx] scalarDet A (succ m) ≐ qmul (cell A zero zero) (scalarDet (tailTable A m) m) := by
  let M := moveToLast A m zero
  let sign := unitSign (m+zero)
  let x := scalarDet A (succ m)
  let y := qmul (cell A zero zero) (scalarDet (tailTable A m) m)
  have zeros : Γ ⊢[PRAAx] zeroAfterFirstColumn M m m := by
    refine .allI (.impI ?_)
    let A' := Syn.shift A
    let m' := Syn.shift m
    let Δ := lt (var 0) m' :: Γ.map Fm.shift
    have hj : Δ ⊢[PRAAx] lt (var 0) m' := Prf.hyp0
    have h' : Δ ⊢[PRAAx] zeroAfterFirstColumn A' m' zero := by
      simpa only [Δ, A', m', Syn.shift, Fm.shift, subst_zeroAfterFirstColumn, ConciseIPRA.PTm.subst_zero] using h.shift.wk
    have e := (moved_last_lookup A' m' zero (succ (var 0)) (zero_lt_succ _) (succ_live hj)).eqTrans
      ((recode_congr (zero_after_first_at A' m' zero (var 0) h' hj)).eqTrans (recode_eq _ qzero_canonical))
    simpa only [Δ, A', m', M, Syn.shift, GaussianScalarDeterminantLastRowTransport.subst_moveToLast, ConciseIPRA.PTm.subst_zero] using e
  have detMove : Γ ⊢[PRAAx] scalarDet M (succ m) ≐ qmul sign x :=
    (GaussianScalarDeterminantMultiplication.scalar_det_multiply (selector m) A (succ m)).eqTrans
      (qmul_congr (selector_det m) (.eqRefl x))
  have first := moved_last_lookup (Γ := Γ) A m zero zero (zero_lt_succ m) (zero_lt_succ m)
  have detExpand : Γ ⊢[PRAAx] scalarDet M (succ m) ≐ qmul sign y :=
    (first_of_last_row M m zeros).eqTrans
      ((qmul_congr (qmul_congr (.eqRefl sign) first) (moved_minor_det A m)).eqTrans
        ((qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl sign) (qmul_recode_left _ _))))
  exact (sign_cancel (m+zero) x (scalar_det_canonical _ _)).eqSymm.eqTrans
    ((qmul_congr (.eqRefl sign) (detMove.eqSymm.eqTrans detExpand)).eqTrans
      (sign_cancel (m+zero) y (qmul_canonical _ _)))

theorem actual_first_block_determinant_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (zeroAfterFirstColumn (var 0) (var 1) zero ⟶
      scalarDet (var 0) (succ (var 1)) ≐
        qmul (cell (var 0) zero zero) (scalarDet (tailTable (var 0) (var 1)) (var 1))) :=
  closeUniv 2 (.impI (scalar_det_first_block _ _ Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFirstBlockDeterminant
