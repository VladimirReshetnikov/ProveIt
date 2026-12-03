import IPRADerivations.AnalyticNumberTheory.GRH.TerminalFillingKronecker
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalGridCoefficientEquality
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
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde
  (table subst_table table_length table_row_length table_lookup delta subst_delta delta_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul evaluate subst_evaluate)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (power subst_power power_canonical power_zero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr canonical_coefficient_at qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (deltaSum delta_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerExpansion (termBody subst_data term_body_at)
open LeanProofs.IPRA.Analysis.GaussianOffDominantTerms (term)
open LeanProofs.IPRA.Analysis.GaussianBivariatePowerExpansion (powerSum evaluate_power_sum)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms
  (cell subst_cell tableShape rowCells subst_rowCells scalarProduct subst_scalarProduct scalar_zero scalar_succ
    factor stage subst_stage stage_evaluation stage_length stage_canonical signPoint subst_signPoint sign_canonical)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (determinant determinant_length wordCode subst_wordCode coefficientTerm coefficient_leibniz coefficientSum coefficient_body_at)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant
  (scalarDet scalarRowEqual scalarCellsEqual evaluatedTable subst_evaluatedTable
    evaluated_lookup determinant_evaluation_specialization scalar_det_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalMonicReduction (evaluate_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr recode_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_bound count subst_count)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (power_add)
open LeanProofs.IPRA.Analysis.GaussianReciprocalHorner (qmul_one_right)
open LeanProofs.IPRA.Analysis.GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal bounded_coefficient_range)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteGridIdentity (gridPoint)

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker
  (labelRange labelPowerSum labelCounts label_power_sum_congr label_power_sum_digit)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Probability.ProductPower (dg)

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

theorem scalar_at (E b m z r j : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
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

private def addressData (E b m w : PTm n) : PTm n := pairT E (pairT b (pairT m w))

private def addressBody : PTm 2 :=
  let E := fstT (var 1)
  let b := fstT (sndT (var 1))
  let m := fstT (sndT (sndT (var 1)))
  let w := sndT (sndT (sndT (var 1)))
  exponentAt E b (digit m w (var 0)) (var 0)

/-- The exponent of the unsigned monomial selected by the first (q)
positions of the actual determinant word. -/
def termAddress (E b m w q : PTm n) : PTm n := ap2 (sumF addressBody) q (addressData E b m w)

ipra_subst termAddress [addressData, subst_ap2, subst_pairT]

theorem term_address_zero (E b m w : PTm n) : Γ ⊢[PRAAx] termAddress E b m w zero ≐ zero :=
  sum_zero _ _

private theorem address_body_at (E b m w q : PTm n) :
    Γ ⊢[PRAAx] inst2 addressBody q (addressData E b m w) ≐ exponentAt E b (digit m w q) q := by
  simp only [addressBody, addressData, inst2, subst_exponentAt, subst_digit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) E (pairT b (pairT m w))
  have rest := tail.sndE
  ipra_congr (exponentAt (var 0) (var 1) (digit (var 2) (var 3) (var 4)) (var 4) : PTm 5)
    with [fst_pair E (pairT b (pairT m w)), tail.fstE, rest.fstE, rest.sndE, .eqRefl q]

theorem term_address_succ (E b m w q : PTm n) : Γ ⊢[PRAAx]
    termAddress E b m w (succ q) ≐ termAddress E b m w q + exponentAt E b (digit m w q) q :=
  (sum_succ addressBody q (addressData E b m w)).eqTrans
    (congrAdd (.eqRefl _) (address_body_at E b m w q))

private def scalarAddressLaw (E b m L w z q : PTm n) : Fm PTm n :=
  le q m ⟶ (le (termAddress E b m w q) (q*L) ⋏
    scalarProduct (polynomialTable E b m L) m L w z q ≐ power z (termAddress E b m w q))

ipra_subst scalarAddressLaw [subst_termAddress, subst_scalarProduct, subst_polynomialTable,
  subst_power, subst_le]

private theorem scalar_address_zero (E b m L w z : PTm n) : Γ ⊢[PRAAx] scalarAddressLaw E b m L w z zero := by
  refine .impI (.andI ?_ ?_)
  · exact le_congr (term_address_zero _ _ _ _).eqSymm (zero_mul _).eqSymm (le_refl zero)
  · exact (scalar_zero _ _ _ _ _).eqTrans ((power_zero _).eqSymm.eqTrans (by
      ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl z, (term_address_zero _ _ _ _).eqSymm]))

private theorem scalar_address_step (E b m L w z q : PTm n)
    (h : Γ ⊢[PRAAx] exponentBound E b m L)
    (hq : Γ ⊢[PRAAx] lt q m)
    (ih : Γ ⊢[PRAAx] scalarAddressLaw E b m L w z q) :
    Γ ⊢[PRAAx] le (termAddress E b m w (succ q)) (succ q * L) ⋏
      scalarProduct (polynomialTable E b m L) m L w z (succ q) ≐ power z (termAddress E b m w (succ q)) := by
  have hprev := Prf.impE ih (le_trans (le_succ_self _) hq)
  have hr := digit_bound m w q hq
  have he := bound_at E b m L (digit m w q) q h hr hq
  have hs := term_address_succ (Γ := Γ) E b m w q
  refine .andI (le_congr hs.eqSymm (by ipra_ring) (Common.add_le_add hprev.andE₁ he)) ?_
  have hf : Γ ⊢[PRAAx] evaluate (factor (polynomialTable E b m L) m w q) z ≐
      power z (exponentAt E b (digit m w q) q) :=
    (evaluate_congr (table_at E b m L (digit m w q) q hr hq) (.eqRefl z)).eqTrans (monomial_value _ _ _ he)
  refine (scalar_succ _ _ _ _ _ _).eqTrans ((qmul_congr hprev.andE₂ hf).eqTrans ((power_add _ _ _).eqSymm.eqTrans ?_))
  ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl z, hs.eqSymm]

private theorem scalar_address (E b m L w z q : PTm n)
    (h : Γ ⊢[PRAAx] exponentBound E b m L) (hq : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] le (termAddress E b m w q) (q*L) ⋏
      scalarProduct (polynomialTable E b m L) m L w z q ≐ power z (termAddress E b m w q) := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] exponentBound (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift L) := by
    simpa only [Fm.shift, subst_exponentBound, Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx] .all (scalarAddressLaw (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift L)
      (Syn.shift w) (Syn.shift z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _, trivial⟩) [subst_scalarAddressLaw]
    · exact scalar_address_zero _ _ _ _ _ _
    · exact .impI (scalar_address_step _ _ _ _ _ _ _ hs.wk.wk Prf.hyp0 Prf.hyp1)
  have gate : Γ ⊢[PRAAx] scalarAddressLaw E b m L w z q := by
    simpa only [subst_scalarAddressLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE q
  exact .impE gate hq

theorem term_address_bound (E b m L w q : PTm n)
    (h : Γ ⊢[PRAAx] exponentBound E b m L) (hq : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] le (termAddress E b m w q) (q*L) :=
  (scalar_address E b m L w zero q h hq).andE₁

private theorem stage_address_value (E b m L w z q : PTm n)
    (h : Γ ⊢[PRAAx] exponentBound E b m L) (hq : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] evaluate (stage (polynomialTable E b m L) m L w q) z ≐
      evaluate (monomial (termAddress E b m w q) (q*L)) z := by
  have address := scalar_address E b m L w z q h hq
  exact (stage_evaluation _ _ _ _ _ _ (table_shape E b m L) hq).eqTrans
    (address.andE₂.eqTrans (monomial_value _ _ _ address.andE₁).eqSymm)

private theorem monomial_lookup (e L s : PTm n) (hs : Γ ⊢[PRAAx] le s L) :
    Γ ⊢[PRAAx] entry (monomial e L) s ≐ delta e (monus L s) := by
  refine (entry_congr (.eqRefl _) (Common.monus_monus_of_le hs).eqSymm).eqTrans ?_
  exact monomial_at e L _ (Common.monus_le_self L s)

private theorem stage_address_coefficient (E b m L w q s : PTm n)
    (h : Γ ⊢[PRAAx] exponentBound E b m L) (hq : Γ ⊢[PRAAx] le q m)
    (hs : Γ ⊢[PRAAx] le s (q*L)) : Γ ⊢[PRAAx]
    entry (stage (polynomialTable E b m L) m L w q) s ≐ delta (termAddress E b m w q) (monus (q*L) s) := by
  let P := stage (polynomialTable E b m L) m L w q
  let D := monomial (termAddress E b m w q) (q*L)
  have hp : Γ ⊢[PRAAx] length P ≐ succ (q*L) := stage_length _ _ _ _ _
  have hd : Γ ⊢[PRAAx] length D ≐ succ (q*L) := sequence_length _ _ _
  have hg : Γ ⊢[PRAAx] gridEqual P D (q*L) := by
    refine .allI (.impI ?_)
    have hb : Γ.map Fm.shift ⊢[PRAAx] exponentBound (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift L) := by
      simpa only [Fm.shift, Syn.shift, subst_exponentBound] using h.shift
    simpa only [P, D, Syn.shift, subst_stage, subst_polynomialTable, subst_monomial, subst_termAddress, PTm.subst_mul] using
      stage_address_value (Syn.shift E) (Syn.shift b) (Syn.shift m) (Syn.shift L) (Syn.shift w)
        (gridPoint (var 0)) (Syn.shift q) hb.wk (Order.shift_le hq).wk
  have lookup := monomial_lookup (termAddress E b m w q) (q*L) s hs
  exact (recode_eq _ (canonical_coefficient_at _ _ (stage_canonical _ _ _ _ _)
    (bounded_coefficient_range _ _ _ hp hs))).eqSymm.eqTrans
      ((coefficient_recode_equal P D (q*L) s hp hd hg hs).eqTrans
        ((recode_congr lookup).eqTrans (recode_eq _ (delta_canonical _ _))))

/-- Each actual signed Leibniz summand has one nonzero coefficient, at
the exponent obtained by summing its selected entry powers. The stored
index is descending from the common determinant horizon. -/
theorem leibniz_term_coefficient (E b m L t s : PTm n)
    (h : Γ ⊢[PRAAx] exponentBound E b m L) (hs : Γ ⊢[PRAAx] le s (m*L)) : Γ ⊢[PRAAx]
    coefficientTerm (polynomialTable E b m L) m L t s ≐
      qmul (signPoint m (wordCode m t)) (delta (termAddress E b m (wordCode m t) m) (monus (m*L) s)) :=
  qmul_congr (.eqRefl _) (stage_address_coefficient E b m L (wordCode m t) m s h (le_refl m) hs)

/-- The sign of a retained word if it contributes at this degree, and
the Gaussian rational zero otherwise. -/
def signedTermAtDegree (E b m t e : PTm n) : PTm n :=
  qmul (signPoint m (wordCode m t)) (delta (termAddress E b m (wordCode m t) m) e)

ipra_subst signedTermAtDegree [subst_termAddress, subst_wordCode, subst_signPoint, subst_delta,
  LeanProofs.IPRA.Analysis.GaussianRationalHorner.subst_qmul]

theorem signed_term_at_matching_degree (E b m t e : PTm n)
    (h : Γ ⊢[PRAAx] termAddress E b m (wordCode m t) m ≐ e) :
    Γ ⊢[PRAAx] signedTermAtDegree E b m t e ≐ signPoint m (wordCode m t) :=
  (qmul_congr (.eqRefl _) (RationalArithmetic.select_one _ _ _ (eqb_of_eq h))).eqTrans
    (qmul_one_right _ (sign_canonical _ _))

theorem signed_term_at_other_degree (E b m t e : PTm n)
    (h : Γ ⊢[PRAAx] neg (termAddress E b m (wordCode m t) m ≐ e)) :
    Γ ⊢[PRAAx] signedTermAtDegree E b m t e ≐ qzero :=
  (qmul_congr (.eqRefl _) (RationalArithmetic.select_zero _ _ _ (eqb_of_ne h))).eqTrans
    (qmul_zero_right _)

private def signedBody : PTm 2 :=
  signedTermAtDegree (fstT (var 1)) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (var 0) (sndT (sndT (sndT (var 1))))

private theorem signed_body_at (E b m t e : PTm n) :
    Γ ⊢[PRAAx] inst2 signedBody t (addressData E b m e) ≐ signedTermAtDegree E b m t e := by
  simp only [signedBody, addressData, inst2, subst_signedTermAtDegree, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) E (pairT b (pairT m e))
  have rest := tail.sndE
  ipra_congr (signedTermAtDegree (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair E (pairT b (pairT m e)), tail.fstE, rest.fstE, .eqRefl t, rest.sndE]

/-- The signed sum of all and only the retained determinant words
whose selected powers add to the requested degree. -/
def signedWordsAtDegree (E b m e : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum signedBody (count m) (addressData E b m e)

ipra_subst signedWordsAtDegree [GaussianRationalFiniteSum.subst_sum, subst_count, addressData, subst_pairT]

/-- Read the actual minor buffer by its numerical degree, with the
determinant signs and contribution test on each retained word. -/
theorem minor_coefficient_at_degree (E b m L e : PTm n)
    (h : Γ ⊢[PRAAx] exponentBound E b m L) (he : Γ ⊢[PRAAx] le e (m*L)) :
    Γ ⊢[PRAAx] entry (polynomialMinor E b m L) (monus (m*L) e) ≐ signedWordsAtDegree E b m e := by
  let s := monus (m*L) e
  refine (coefficient_leibniz _ _ _ s (Common.monus_le_self _ _)).eqTrans ?_
  unfold coefficientSum signedWordsAtDegree
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let Δ := lt (var 0) (count (Syn.shift m)) :: Γ.map Fm.shift
  let E' := Syn.shift E
  let b' := Syn.shift b
  let m' := Syn.shift m
  let L' := Syn.shift L
  let e' := Syn.shift e
  let s' := monus (m'*L') e'
  let t : PTm (n+1) := var 0
  have hb : Δ ⊢[PRAAx] exponentBound E' b' m' L' := by
    simpa only [Δ, E', b', m', L', Fm.shift, Syn.shift, subst_exponentBound] using h.shift.wk
  have he' : Δ ⊢[PRAAx] le e' (m'*L') := by
    simpa only [Δ, e', m', L', Syn.shift, PTm.subst_mul] using (Order.shift_le he).wk
  have slot := coefficient_body_at (Γ := Δ) (polynomialTable E' b' m' L') m' L' t s'
  have term := leibniz_term_coefficient E' b' m' L' t s' hb (Common.monus_le_self _ _)
  have addr : Δ ⊢[PRAAx] qmul (signPoint m' (wordCode m' t))
      (delta (termAddress E' b' m' (wordCode m' t) m') (monus (m'*L') s')) ≐
        signedTermAtDegree E' b' m' t e' := by
    unfold signedTermAtDegree
    ipra_congr (qmul (var 0) (delta (var 1) (var 2)) : PTm 3) with
      [.eqRefl _, .eqRefl _, Common.monus_monus_of_le he']
  simpa only [Δ, t, s, s', E', b', m', L', e', Syn.shift, subst_polynomialTable,
    PTm.subst_monus, PTm.subst_mul, GaussianPolynomialDeterminantTerms.subst_data, addressData,
    subst_pairT, subst_count] using
    slot.eqTrans (term.eqTrans (addr.eqTrans (signed_body_at E' b' m' t e').eqSymm))

theorem computed_minor_coefficient_at_degree (E b m e : PTm n)
    (he : Γ ⊢[PRAAx] le e (m*horizon E b m)) :
    Γ ⊢[PRAAx] entry (polynomialMinor E b m (horizon E b m)) (monus (m*horizon E b m) e) ≐
      signedWordsAtDegree E b m e :=
  minor_coefficient_at_degree _ _ _ _ _ (horizon_covers E b m) he

theorem computed_minor_coefficient_at_degree_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (le (var 3) (var 2 * horizon (var 0) (var 1) (var 2)) ⟶
      entry (polynomialMinor (var 0) (var 1) (var 2) (horizon (var 0) (var 1) (var 2)))
        (monus (var 2 * horizon (var 0) (var 1) (var 2)) (var 3)) ≐
      signedWordsAtDegree (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (.impI (computed_minor_coefficient_at_degree _ _ _ _ Prf.hyp0))

private def selectedLabelBody : PTm 2 :=
  let E := fstT (var 1)
  let m := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  cell E (digit m w (var 0)) (var 0)

/-- The original labels consulted by the actual determinant word, in
the column order used in the polynomial determinant recurrence. -/
def selectedLabelWord (E m w q : PTm n) : PTm n :=
  sequence selectedLabelBody q (pairT E (pairT m w))

ipra_subst selectedLabelWord [subst_sequence, subst_pairT]

theorem selected_label_at (E m w q i : PTm n) (hi : Γ ⊢[PRAAx] lt i q) :
    Γ ⊢[PRAAx] entry (selectedLabelWord E m w q) i ≐ cell E (digit m w i) i := by
  refine (sequence_decode selectedLabelBody hi).eqTrans ?_
  simp only [selectedLabelBody, inst2, subst_cell, subst_digit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) E (pairT m w)
  ipra_congr (cell (var 0) (digit (var 1) (var 2) (var 3)) (var 3) : PTm 4)
    with [fst_pair E (pairT m w), tail.fstE, tail.sndE, .eqRefl i]

/-- View the determinant term's actual address as the radix power
sum of the computed selected-label word. -/
theorem term_address_as_label_power_sum (E b m w q : PTm n) :
    Γ ⊢[PRAAx] termAddress E b m w q ≐ labelPowerSum (selectedLabelWord E m w q) b q := by
  refine label_power_sum_congr addressBody (addressData E b m w) _ b q (.allI (.impI ?_))
  let E' := Syn.shift E
  let b' := Syn.shift b
  let m' := Syn.shift m
  let w' := Syn.shift w
  let q' := Syn.shift q
  let i : PTm (n+1) := var 0
  let Δ := lt i q' :: Γ.map Fm.shift
  have address := address_body_at (Γ := Δ) E' b' m' w' i
  have reads := selected_label_at (Γ := Δ) E' m' w' q' i Prf.hyp0
  simpa only [Δ, E', b', m', w', q', i, Syn.shift, addressData, subst_pairT, subst_selectedLabelWord] using
    address.eqTrans (congrPw (.eqRefl b') reads.eqSymm)

/-- Within a radix greater than the number of selected entries, the
digit at a label in the actual determinant-word address counts exactly
the uses of that label in the word. -/
theorem term_address_digit (E T m w q N i : PTm n)
    (h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m w q) q N)
    (hq : Γ ⊢[PRAAx] le q T) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] dg (succ T) i (termAddress E (succ T) m w q) ≐
      entry (labelCounts (selectedLabelWord E m w q) (succ T) q N) i :=
  (congrAp2 remF (congrAp2 quoF (term_address_as_label_power_sum E (succ T) m w q) (.eqRefl _))
    (.eqRefl _)).eqTrans (label_power_sum_digit _ T q N i h hq hi)

/-- A retained word with the wrong multiplicity at any selected
label contributes zero to the requested minor coefficient. -/
theorem signed_word_zero_of_label_digit_mismatch (E T m t e N i : PTm n)
    (h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m (wordCode m t) m) m N)
    (hm : Γ ⊢[PRAAx] le m T) (hi : Γ ⊢[PRAAx] lt i N)
    (different : Γ ⊢[PRAAx] neg (dg (succ T) i e ≐
      entry (labelCounts (selectedLabelWord E m (wordCode m t) m) (succ T) m N) i)) :
    Γ ⊢[PRAAx] signedTermAtDegree E (succ T) m t e ≐ qzero := by
  refine signed_term_at_other_degree _ _ _ _ _ (.impI ?_)
  let Δ := (termAddress E (succ T) m (wordCode m t) m ≐ e) :: Γ
  have digit := term_address_digit (Γ := Δ) E T m (wordCode m t) m N i h.wk hm.wk hi.wk
  have equal : Δ ⊢[PRAAx]
      dg (succ T) i e ≐ dg (succ T) i (termAddress E (succ T) m (wordCode m t) m) :=
    congrAp2 remF (congrAp2 quoF Prf.hyp0.eqSymm (.eqRefl _)) (.eqRefl _)
  exact .impE different.wk (equal.eqTrans digit)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingPolynomialMinor
