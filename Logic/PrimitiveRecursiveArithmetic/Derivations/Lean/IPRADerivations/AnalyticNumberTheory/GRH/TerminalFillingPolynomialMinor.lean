import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminant
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Gaussian.GaussianBivariatePowerExpansion

/-!
# A coefficient buffer for a selected filling minor

The input records the numerical labels of the selected matrix variables.
Give variable (j) the exponent (b^j), construct the actual polynomial
matrix and compute its determinant. Evaluating the resulting coefficient
buffer recovers the selected scalar minor at the same substitution.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialMinor

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table subst_table table_length table_row_length table_lookup delta subst_delta)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul evaluate subst_evaluate)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (power subst_power power_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (deltaSum delta_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerExpansion (termBody subst_data term_body_at)
open LeanProofs.IPRA.Analysis.GaussianOffDominantTerms (term)
open LeanProofs.IPRA.Analysis.GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms
  (cell subst_cell tableShape rowCells subst_rowCells)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (determinant determinant_length)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet scalarRowEqual scalarCellsEqual evaluatedTable subst_evaluatedTable
    evaluated_lookup determinant_evaluation_specialization scalar_det_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (evaluate_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def monomialBody : PTm 2 := delta (fstT (var 1)) (monus (sndT (var 1)) (var 0))

private def monomial (e L : PTm n) : PTm n := sequence monomialBody (succ L) (pairT e L)

ipra_subst monomial [subst_sequence,subst_pairT,ConciseIPRA.PTm.subst_succ]

private theorem monomial_at (e L i : PTm n) (hi : Γ ⊢[PRAAx] le i L) :
    Γ ⊢[PRAAx] entry (monomial e L) (monus L i) ≐ delta e i := by
  have h := Order.lt_succ_of_le (Common.monus_le_self (Γ := Γ) L i)
  refine (sequence_decode monomialBody h (x := pairT e L)).eqTrans ?_
  simp only [monomialBody,inst2,subst_delta,PTm.subst_monus,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have he := fst_pair (Γ := Γ) e L
  have ht := (congrMonus (snd_pair (Γ := Γ) e L) (.eqRefl (monus L i))).eqTrans (Common.monus_monus_of_le hi)
  ipra_congr (delta (var 0) (var 1) : PTm 2) with [he, ht]

private def powerBody : PTm 2 := power (var 1) (var 0)

private theorem power_body_at (z i : PTm n) :
    inst2 powerBody i z = power z i := by
  simp only [powerBody,inst2,subst_power,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem monomial_value (e L z : PTm n) (he : Γ ⊢[PRAAx] le e L) :
    Γ ⊢[PRAAx] evaluate (monomial e L) z ≐ power z e := by
  have sum : Γ ⊢[PRAAx] powerSum (monomial e L) L z ≐ deltaSum powerBody (succ L) e z := by
    unfold powerSum deltaSum
    refine LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let Δ := lt (var 0) (succ (Syn.shift L)) :: Γ.map Fm.shift
    let L' := Syn.shift L
    let e' := Syn.shift e
    let z' := Syn.shift z
    have hm := monomial_at (Γ := Δ) e' L' (var 0) (Order.le_of_lt_succ Prf.hyp0)
    have ht := term_body_at (Γ := Δ) (monomial e' L') L' z' (var 0)
    have hd := delta_body_at (Γ := Δ) powerBody e' (var 0) z'
    rw [power_body_at] at hd
    simp only [term,LeanProofs.IPRA.Analysis.GaussianBalancedRadiusSyntax.coefficient] at ht
    simpa only [Δ,L',e',z',Syn.shift,subst_data,subst_monomial,subst_pairT,ConciseIPRA.PTm.subst_succ] using
      ht.eqTrans ((qmul_congr hm (.eqRefl _)).eqTrans hd.eqSymm)
  have selected := LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.sum_delta
    (Γ := Γ) powerBody (succ L) e z (Order.lt_succ_of_le he)
  rw [power_body_at] at selected
  exact (evaluate_power_sum (monomial e L) L z (sequence_length monomialBody (succ L) (pairT e L))).eqTrans
    (sum.eqTrans (selected.eqTrans (recode_eq _ (power_canonical z e))))

/-- The exponent of the variable at its given label. -/
def exponentAt (E b r j : PTm n) : PTm n := pw b (cell E r j)

ipra_subst exponentAt [pw,subst_ap2,subst_cell]

private def polynomialBody : PTm 3 :=
  monomial (exponentAt (fstT (var 2)) (fstT (sndT (var 2))) (var 0) (var 1)) (sndT (sndT (var 2)))

private def polynomialTable (E b m L : PTm n) : PTm n :=
  table polynomialBody m m (pairT E (pairT b L))

ipra_subst polynomialTable [subst_table,subst_pairT]

private theorem table_at (E b m L r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (polynomialTable E b m L) r j ≐ monomial (exponentAt E b r j) L := by
  refine (table_lookup polynomialBody m m (pairT E (pairT b L)) r j hr hj).eqTrans ?_
  simp only [polynomialBody,subst_monomial,subst_exponentAt,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) E (pairT b L)
  ipra_congr (monomial (exponentAt (var 0) (var 1) (var 2) (var 3)) (var 4) : PTm 5)
    with [fst_pair E (pairT b L), tail.fstE, .eqRefl r, .eqRefl j, tail.sndE]

private theorem table_shape (E b m L : PTm n) : Γ ⊢[PRAAx] tableShape (polynomialTable E b m L) m L := by
  unfold tableShape
  refine .andI (table_length _ _ _ _) (.andI (.allI (.impI ?_)) (.allI (.impI ?_)))
  · simpa only [polynomialTable,Syn.shift,subst_table,subst_pairT,subst_entry,subst_length,Syn.subst_var]
      using table_row_length polynomialBody (Syn.shift m) (Syn.shift m)
        (pairT (Syn.shift E) (pairT (Syn.shift b) (Syn.shift L))) (var 0) Prf.hyp0
  · unfold rowCells
    refine .allI (.impI ?_)
    let m' := Syn.shift (Syn.shift m)
    let L' := Syn.shift (Syn.shift L)
    let E' := Syn.shift (Syn.shift E)
    let b' := Syn.shift (Syn.shift b)
    let r : PTm (n+1+1) := var (Fin.succ 0)
    let Δ := lt (var 0) m' :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
    have hr : Δ ⊢[PRAAx] lt r m' :=
      (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
        lt (var 0) (Syn.shift m))).wk
    have h := (congrFst (table_at (Γ := Δ) E' b' m' L' r (var 0) hr Prf.hyp0)).eqTrans
      (sequence_length monomialBody (succ L') (pairT (exponentAt E' b' r (var 0)) L'))
    simpa only [Δ,m',L',E',b',r,Syn.shift,subst_cell,subst_polynomialTable,subst_lt,Syn.subst_var,length] using h

private def scalarBody : PTm 3 :=
  power (sndT (sndT (var 2))) (exponentAt (fstT (var 2)) (fstT (sndT (var 2))) (var 0) (var 1))

/-- The original matrix after substituting the same powers. -/
def scalarTable (E b m z : PTm n) : PTm n :=
  table scalarBody m m (pairT E (pairT b z))

ipra_subst scalarTable [subst_table,subst_pairT]

private theorem scalar_at (E b m z r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (scalarTable E b m z) r j ≐ power z (exponentAt E b r j) := by
  refine (table_lookup scalarBody m m (pairT E (pairT b z)) r j hr hj).eqTrans ?_
  simp only [scalarBody,subst_power,subst_exponentAt,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have tail := snd_pair (Γ := Γ) E (pairT b z)
  ipra_congr (power (var 0) (exponentAt (var 1) (var 2) (var 3) (var 4)) : PTm 5)
    with [tail.sndE, fst_pair E (pairT b z), tail.fstE, .eqRefl r, .eqRefl j]

private def boundedRow (E b m L r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    le (exponentAt (Syn.shift E) (Syn.shift b) (Syn.shift r) (var 0)) (Syn.shift L))

/-- The common coefficient horizon covers every power used in the selected matrix. -/
def exponentBound (E b m L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ boundedRow (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift L) (var 0))

ipra_subst boundedRow [Syn.subst_shift,Syn.shift_subst,subst_exponentAt]
ipra_subst exponentBound [Syn.subst_shift,Syn.shift_subst,subst_boundedRow]

private theorem bound_at (E b m L r j : PTm n) (h : Γ ⊢[PRAAx] exponentBound E b m L)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] le (exponentAt E b r j) L := by
  have first : Γ ⊢[PRAAx] lt r m ⟶ boundedRow E b m L r := by
    simpa only [exponentBound,Fm.subst_imp,subst_lt,subst_boundedRow,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE r
  have last : Γ ⊢[PRAAx] lt j m ⟶ le (exponentAt E b r j) L := by
    simpa only [boundedRow,Fm.subst_imp,subst_lt,subst_le,subst_exponentAt,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using (Prf.impE first hr).allE j
  exact .impE last hj

private def rowHorizonBody : PTm 2 :=
  exponentAt (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private def rowHorizon (E b m r : PTm n) : PTm n :=
  ap2 (sumF rowHorizonBody) m (pairT E (pairT b r))

ipra_subst rowHorizon [subst_ap2,subst_pairT]

private def horizonBody : PTm 2 :=
  rowHorizon (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- A coefficient horizon computed by summing the powers of the selected entries. -/
def horizon (E b m : PTm n) : PTm n :=
  ap2 (sumF horizonBody) m (pairT E (pairT b m))

ipra_subst horizon [subst_ap2,subst_pairT]

private theorem bound_by_horizon (E b m r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] le (exponentAt E b r j) (horizon E b m) := by
  have row := term_le_sum rowHorizonBody (x := pairT E (pairT b r)) hj
  have sum := term_le_sum horizonBody (x := pairT E (pairT b m)) hr
  have localEntry : Γ ⊢[PRAAx] inst2 rowHorizonBody j (pairT E (pairT b r)) ≐ exponentAt E b r j := by
    simp only [rowHorizonBody,inst2,subst_exponentAt,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    have tail := snd_pair (Γ := Γ) E (pairT b r)
    ipra_congr (exponentAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [fst_pair E (pairT b r),tail.fstE,tail.sndE,.eqRefl j]
  have localRow : Γ ⊢[PRAAx] inst2 horizonBody r (pairT E (pairT b m)) ≐ rowHorizon E b m r := by
    simp only [horizonBody,inst2,subst_rowHorizon,subst_fstT,subst_sndT,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    have tail := snd_pair (Γ := Γ) E (pairT b m)
    ipra_congr (rowHorizon (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [fst_pair E (pairT b m),tail.fstE,tail.sndE,.eqRefl r]
  exact le_trans (le_congr localEntry (.eqRefl _) row) (le_congr localRow (.eqRefl _) sum)

theorem horizon_covers (E b m : PTm n) : Γ ⊢[PRAAx] exponentBound E b m (horizon E b m) := by
  unfold exponentBound boundedRow
  refine .allI (.impI (.allI (.impI ?_)))
  let E' := Syn.shift (Syn.shift E)
  let b' := Syn.shift (Syn.shift b)
  let m' := Syn.shift (Syn.shift m)
  let r : PTm (n+1+1) := var (Fin.succ 0)
  let Δ := lt (var 0) m' :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r m' :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift m))).wk
  simpa only [Δ,E',b',m',r,Syn.shift,Syn.subst_var,subst_horizon] using
    bound_by_horizon E' b' m' r (var 0) hr Prf.hyp0

/-- The coefficient program for the selected filling minor. -/
def polynomialMinor (E b m L : PTm n) : PTm n := determinant (polynomialTable E b m L) m L

ipra_subst polynomialMinor

theorem minor_length (E b m L : PTm n) :
    Γ ⊢[PRAAx] length (polynomialMinor E b m L) ≐ succ (m*L) := determinant_length _ _ _

theorem minor_specialization (E b m L z : PTm n) (h : Γ ⊢[PRAAx] exponentBound E b m L) :
    Γ ⊢[PRAAx] evaluate (polynomialMinor E b m L) z ≐ scalarDet (scalarTable E b m z) m := by
  let M := polynomialTable E b m L
  refine (determinant_evaluation_specialization M m L z (table_shape E b m L)).eqTrans
    (scalar_det_congr _ _ _ ?_)
  unfold scalarCellsEqual scalarRowEqual
  refine .allI (.impI (.allI (.impI ?_)))
  let E' := Syn.shift (Syn.shift E)
  let b' := Syn.shift (Syn.shift b)
  let m' := Syn.shift (Syn.shift m)
  let L' := Syn.shift (Syn.shift L)
  let z' := Syn.shift (Syn.shift z)
  let r : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j m' :: (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift).map Fm.shift
  have hr : Δ ⊢[PRAAx] lt r m' :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift m))).wk
  have hj : Δ ⊢[PRAAx] lt j m' := Prf.hyp0
  have hs : Δ ⊢[PRAAx] exponentBound E' b' m' L' := by
    simpa only [Δ,E',b',m',L',Fm.shift,Syn.shift,subst_exponentBound] using h.shift.wk.shift.wk
  have eq := (evaluated_lookup (Γ := Δ) (polynomialTable E' b' m' L') m' z' r j hr hj).eqTrans
    ((evaluate_congr (table_at E' b' m' L' r j hr hj)
      (.eqRefl z')).eqTrans ((monomial_value _ _ _ (bound_at E' b' m' L' r j hs hr hj)).eqTrans
      (scalar_at E' b' m' z' r j hr hj).eqSymm))
  simpa only [Δ,M,E',b',m',L',z',r,j,Syn.shift,subst_lt,subst_cell,subst_polynomialTable,
    subst_scalarTable,subst_evaluatedTable,Syn.subst_var,
    LeanProofs.IPRA.Analysis.GaussianRationalValueEquality.subst_valueEqual] using
    equal_values_of_recode_equal _ _ (recode_congr eq)

theorem minor_specialization_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
    (exponentBound (var 0) (var 1) (var 2) (var 3) ⟶
      evaluate (polynomialMinor (var 0) (var 1) (var 2) (var 3)) (var 4) ≐
        scalarDet (scalarTable (var 0) (var 1) (var 2) (var 4)) (var 2)) :=
  closeUniv 5 (.impI (minor_specialization _ _ _ _ _ Prf.hyp0))

/-- The same determinant specialization with a computed coefficient horizon. -/
theorem computed_minor_specialization_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (evaluate (polynomialMinor (var 0) (var 1) (var 2) (horizon (var 0) (var 1) (var 2))) (var 3) ≐
      scalarDet (scalarTable (var 0) (var 1) (var 2) (var 3)) (var 2)) :=
  closeUniv 4 (minor_specialization _ _ _ _ _ (horizon_covers _ _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialMinor
