import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianScalarPolynomialMatrixProduct
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.GaussianPolynomialMonicHornerReduction
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues

/-!
# The scalar action of the actual monic companion step

The coefficients of the monic polynomial are stored in descending order.
Its scalar companion matrix sends a column to its shift with zero padding
minus the first column entry times the nonleading monic coefficients.
The finite dot is evaluated by splitting off its first term, then summing
a single Kronecker weight. The argument is independent of any roots.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianMonicCompanionAction

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalHorner (qzero qadd qmul evaluate)
open GaussianRationalSyntheticDivision
  (qzero_canonical qadd_congr qmul_congr qsub_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianTranslatedNonconstant (recode recode_eq)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData scalar_body_at)
open GaussianRationalFiniteSum (sum sum_index_congr sum_congr_bounded sum_shift_first)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The first entry is the negative monic coefficient. Later entries
supply the shift. -/
def coefficient (P r s : PTm n) : PTm n :=
  RationalArithmetic.select (eqb s zero) (delta (succ r) s) (qnegative (entry P (succ r)))

def companionBody : PTm 3 := coefficient (var 2) (var 0) (var 1)
def scalarCompanion (P D : PTm n) : PTm n := table companionBody D D P

ipra_subst coefficient
ipra_subst scalarCompanion

theorem companion_cell (P D r s : PTm n)
    (hr : Γ ⊢[PRAAx] lt r D) (hs : Γ ⊢[PRAAx] lt s D) : Γ ⊢[PRAAx]
    cell (scalarCompanion P D) r s ≐ coefficient P r s :=
  (table_lookup companionBody D D P r s hr hs).eqTrans (by simpa [companionBody] using (Prf.eqRefl (coefficient P r s) : Γ ⊢[PRAAx] _))

private theorem coefficient_zero (P r : PTm n) : Γ ⊢[PRAAx]
    coefficient P r zero ≐ qnegative (entry P (succ r)) :=
  RationalArithmetic.select_one _ _ _ (eqb_of_eq (.eqRefl _))

private theorem coefficient_succ (P r k : PTm n) : Γ ⊢[PRAAx]
    coefficient P r (succ k) ≐ delta r k :=
  by
    have nz : Γ ⊢[PRAAx] neg (succ k ≐ zero) := .impI (succ_ne_zero Prf.hyp0)
    have e : Γ ⊢[PRAAx] eqb (succ r) (succ k) ≐ eqb r k := by
      unfold eqb
      exact congrMonus (.eqRefl _) (congrAdd (succ_monus_succ _ _) (succ_monus_succ _ _))
    exact (RationalArithmetic.select_zero _ _ _ (eqb_of_ne nz)).eqTrans
      (GaussianRationalMonicReconstruction.select_congr e (.eqRefl _) (.eqRefl _))

def next (A D r j : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (monus D (succ r))) qzero (cell A (succ r) j)

private def tailBody : PTm 2 := cell (fstT (var 1)) (succ (var 0)) (sndT (var 1))

private theorem tail_body_at (A j k : PTm n) : Γ ⊢[PRAAx]
    inst2 tailBody k (pairT A j) ≐ cell A (succ k) j := by
  simp only [tailBody,cell,inst2,subst_entry,PTm.succ,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact entry_congr (entry_congr (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

private theorem tail_sum (P A D r j : PTm n)
    (hD : Γ ⊢[PRAAx] D ≐ succ (pred D)) (hr : Γ ⊢[PRAAx] lt r D) : Γ ⊢[PRAAx]
    sum (shiftBody scalarBody) (pred D) (scalarData (scalarCompanion P D) A r j) ≐
      GaussianRationalMatrixFiniteSums.deltaSum tailBody (pred D) r (pairT A j) := by
  unfold GaussianRationalMatrixFiniteSums.deltaSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (pred (Syn.shift D)) :: Γ.map Fm.shift
  have size : Δ ⊢[PRAAx] Syn.shift D ≐ succ (pred (Syn.shift D)) := by
    simpa only [Fm.shift,Fm.subst_eq,Syn.shift,PTm.subst_pred,ConciseIPRA.PTm.subst_succ] using hD.shift.wk
  have row : Δ ⊢[PRAAx] lt (Syn.shift r) (Syn.shift D) := by
    simpa only [Fm.shift,Syn.shift,subst_lt] using hr.shift.wk
  have tailRange : Δ ⊢[PRAAx] lt (var 0) (pred (Syn.shift D)) := Prf.hyp0
  have range : Δ ⊢[PRAAx] lt (succ (var 0)) (Syn.shift D) :=
    lt_congr (.eqRefl _) size.eqSymm ((succ_monus_succ _ _).eqTrans tailRange)
  have e := (scalar_body_at (Γ := Δ) (scalarCompanion (Syn.shift P) (Syn.shift D))
      (Syn.shift A) (Syn.shift r) (Syn.shift j) (succ (var 0))).eqTrans
    ((qmul_congr ((companion_cell _ _ _ _ row range).eqTrans (coefficient_succ _ _ _))
        (tail_body_at (Syn.shift A) (Syn.shift j) (var 0)).eqSymm).eqTrans
      (GaussianRationalMatrixFiniteSums.delta_body_at tailBody (Syn.shift r) (var 0)
        (pairT (Syn.shift A) (Syn.shift j))).eqSymm)
  simpa only [Δ,inst2_shiftBody,Syn.shift,PTm.subst_pred,subst_scalarCompanion,
    GaussianRationalMatrixFiniteSums.subst_scalarData,subst_pairT] using e

private theorem recode_congr {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] recode a ≐ recode b := by
  ipra_congr (recode (var 0) : PTm 1) with [e]

private theorem tail_value (A D r j : PTm n)
    (hD : Γ ⊢[PRAAx] D ≐ succ (pred D)) : Γ ⊢[PRAAx]
    GaussianRationalMatrixFiniteSums.deltaSum tailBody (pred D) r (pairT A j) ≐
      recode (next A D r j) := by
  refine .orE (lt_or_le (succ r) D) ?_ ?_
  · have hr : lt (succ r) D :: Γ ⊢[PRAAx] lt r (pred D) :=
      (succ_monus_succ _ _).eqSymm.eqTrans (lt_congr (.eqRefl _) hD.wk Prf.hyp0)
    exact (GaussianRationalMatrixFiniteSums.sum_delta _ _ _ _ hr).eqTrans
      (recode_congr ((tail_body_at (Γ := lt (succ r) D :: Γ) A j r).eqTrans
        (RationalArithmetic.select_one _ _ _ (AnalyticNumberTheory.Totatives.sg_lt Prf.hyp0)).eqSymm))
  · have hr : le D (succ r) :: Γ ⊢[PRAAx] le (pred D) r :=
      (succ_monus_succ _ _).eqSymm.eqTrans (le_congr hD.wk (.eqRefl _) Prf.hyp0)
    exact (GaussianRationalMatrixFiniteSums.sum_delta_outside _ _ _ _ hr).eqTrans
      ((recode_eq qzero qzero_canonical).eqSymm.eqTrans
        (recode_congr
          (RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le Prf.hyp0)).eqSymm))

/-- Actual scalar matrix action on any column of a supplied table. Raw
Gaussian coefficient codes are permitted. -/
theorem scalar_dot (P A D r j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hr : Γ ⊢[PRAAx] lt r D) : Γ ⊢[PRAAx]
    scalarDot (scalarCompanion P D) A D r j ≐
      qsub (next A D r j) (qmul (cell A zero j) (entry P (succ r))) := by
  let T := scalarCompanion P D
  have size := RationalIntegerNormalization.positive_form hD
  have head : Γ ⊢[PRAAx] inst2 scalarBody zero (scalarData T A r j) ≐
      qnegative (qmul (cell A zero j) (entry P (succ r))) :=
    (scalar_body_at _ _ _ _ _).eqTrans
      ((qmul_congr ((companion_cell P D r zero hr hD).eqTrans (coefficient_zero _ _))
        (.eqRefl _)).eqTrans
        ((GaussianInverseBinomialRows.negative_product _ _).eqSymm.eqTrans
          (GaussianInverseBinomialRows.negative_congr
            (GaussianRationalPowerAlgebra.qmul_commutative _ _))))
  unfold scalarDot
  exact (sum_index_congr scalarBody size (.eqRefl _)).eqTrans
    ((sum_shift_first scalarBody (pred D) _).eqTrans
      ((qadd_congr head ((tail_sum P A D r j size hr).eqTrans (tail_value A D r j size))).eqTrans
        ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
          (GaussianRationalSyntheticCoefficientValues.qadd_recode_left _ _))))


def columnBody : PTm 3 := entry (var 2) (var 0)
def column (R D : PTm n) : PTm n := table columnBody D one R

theorem column_lookup (R D r : PTm n) (hr : Γ ⊢[PRAAx] lt r D) : Γ ⊢[PRAAx]
    cell (column R D) r zero ≐ entry R r := by
  simpa [column,columnBody] using table_lookup (Γ := Γ) columnBody D one R r zero hr (le_refl one)

private theorem next_column (R D r : PTm n) : Γ ⊢[PRAAx]
    next (column R D) D r zero ≐ GaussianRationalLinearProduct.padded R D (succ r) := by
  refine .orE (lt_or_le (succ r) D) ?_ ?_
  · exact (RationalArithmetic.select_one _ _ _ (AnalyticNumberTheory.Totatives.sg_lt Prf.hyp0)).eqTrans
      ((column_lookup _ _ _ Prf.hyp0).eqTrans
        (GaussianRationalLinearProduct.padded_inside _ _ _ Prf.hyp0).eqSymm)
  · exact (RationalArithmetic.select_zero _ _ _ (AnalyticNumberTheory.Totatives.sg_le Prf.hyp0)).eqTrans
      (GaussianRationalLinearProduct.padded_outside _ _ _ Prf.hyp0).eqSymm

/-- The output of the existing univariate monic step is the action of
the fixed scalar companion matrix. -/
theorem univariate_step (P R D r : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hR : Γ ⊢[PRAAx] length R ≐ D) (hr : Γ ⊢[PRAAx] lt r D) : Γ ⊢[PRAAx]
    entry (GaussianRationalMonicCompanion.companionY P R D) r ≐
      scalarDot (scalarCompanion P D) (column R D) D r zero :=
  (GaussianRationalMonicCompanion.companion_lookup P R D r hP hR hr).eqTrans
    ((qsub_congr (next_column R D r).eqSymm (qmul_congr (column_lookup R D zero hD).eqSymm
      (.eqRefl _))).eqTrans (scalar_dot P (column R D) D r zero hD hr).eqSymm)

open GaussianPolynomialMonicCompanion (rowShape companion values monicValues)

theorem polynomial_step (F R m a c x r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hR : Γ ⊢[PRAAx] rowShape R m a) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (companion F R m a c) m x) r ≐
      scalarDot (scalarCompanion (monicValues F m x) m) (column (values R m x) m) m r zero :=
  (GaussianPolynomialMonicCompanion.specialized_entry F R m a c r x hm hF hR hr).eqTrans
    (univariate_step _ _ _ _ hm (GaussianPolynomialMonicCompanion.monic_length _ _ _)
      (GaussianPolynomialMonicCompanion.values_length _ _ _) hr)

open GaussianPolynomialMultiplicationMatrix (stage matrix slot)

/-- Literal consecutive stages that supply the existing multiplication
matrix, with the input polynomial degree held fixed during specialization. -/
theorem multiplication_stage_succ (F G m a c j x r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hG : Γ ⊢[PRAAx] rowShape G m a) (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (stage F G m a c (succ j)) m x) r ≐
      scalarDot (scalarCompanion (monicValues F m x) m) (column (values (stage F G m a c j) m x) m)
        m r zero := by
  have step := GaussianPolynomialMultiplicationMatrix.stage_succ (Γ := Γ) F G m a c j
  have equiv := GaussianPolynomialMonicCompanion.values_congr step (.eqRefl m) (.eqRefl x)
  exact (entry_congr equiv (.eqRefl _)).eqTrans
    (polynomial_step _ _ _ _ _ _ _ hm hF (GaussianPolynomialMultiplicationMatrix.stage_shape _ _ _ _ _ _ hG) hr)

/-- Scalar readback from the stored multiplication matrix, including
the reversal from ascending matrix rows to descending coefficient slots. -/
theorem multiplication_matrix_cell (F G m a c x r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    cell (GaussianScalarDeterminant.evaluatedTable (matrix F G m a c) m x) r j ≐
      entry (values (stage F G m a c j) m x) (slot m r) :=
  (GaussianScalarDeterminant.evaluated_lookup _ _ _ _ _ hr hj).eqTrans
    ((GaussianPolynomialMonicCompanion.evaluation_congr
      (GaussianPolynomialMultiplicationMatrix.matrix_coefficient_polynomial _ _ _ _ _ _ _ hr hj)
      (.eqRefl _)).eqTrans
      ((GaussianPolynomialMultiplicationMatrix.matrix_entry_evaluation _ _ _ _ _ _ _ _).eqTrans
        (GaussianPolynomialMonicCompanion.values_lookup _ _ _ _
          (GaussianPolynomialMultiplicationMatrix.slot_range _ _ hr)).eqSymm))


/-- The Horner injection contributes the incoming value to the last
(coefficient-of-one) coordinate only. -/
def injectValue (u m r : PTm n) : PTm n :=
  RationalArithmetic.select (eqb (succ r) m) qzero u

private theorem inject_step (G C m a d r x : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G m (a+d))
    (hC : Γ ⊢[PRAAx] length C ≐ succ a)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (GaussianPolynomialConstantInjection.inject G C m a d) m x) r ≐
      qadd (entry (values G m x) r) (injectValue (evaluate C x) m r) := by
  have base := (GaussianPolynomialMonicCompanion.values_lookup
    (GaussianPolynomialConstantInjection.inject G C m a d) m x r hr).eqTrans
      (GaussianPolynomialMonicCompanion.evaluation_congr
        (GaussianPolynomialConstantInjection.inject_lookup _ _ _ _ _ _ hr) (.eqRefl x))
  refine base.eqTrans ((GaussianPolynomialConstantInjection.row_evaluation G C m a d r x hG hC hr).eqTrans
    (qadd_congr (GaussianPolynomialMonicCompanion.values_lookup _ _ _ _ hr).eqSymm ?_))
  refine .orE (eq_or_ne (succ r) m) ?_ ?_
  · have e := GaussianPolynomialConstantInjection.constant_last (Γ := (succ r ≐ m) :: Γ)
        C m a d r Prf.hyp0
    exact (GaussianPolynomialMonicCompanion.evaluation_congr e (.eqRefl _)).eqTrans
      (((GaussianRationalPolynomialBuffers.pad_evaluation _ _ _).eqTrans
        (GaussianPolynomialMonicCompanion.normalized_evaluation _ _)).eqTrans
        (RationalArithmetic.select_one _ _ _ (eqb_of_eq Prf.hyp0)).eqSymm)
  · have e := GaussianPolynomialConstantInjection.constant_other
        (Γ := neg (succ r ≐ m) :: Γ) C m a d r Prf.hyp0
    exact (GaussianPolynomialMonicCompanion.evaluation_congr e (.eqRefl _)).eqTrans
      ((GaussianRationalPolynomialBuffers.zeros_evaluation _ _).eqTrans
        (RationalArithmetic.select_zero _ _ _ (eqb_of_ne Prf.hyp0)).eqSymm)

open GaussianPolynomialMonicHornerReduction (width)

/-- The actual controlled Horner reduction step uses the same companion
matrix as the actual multiplication table, with a single constant injection.
There is no vanishing assumption at an auxiliary scalar root. -/
theorem horner_stage_succ (F H m a c j x r : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m c)
    (hIncoming : Γ ⊢[PRAAx] length (entry H j) ≐ succ a)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx]
    entry (values (GaussianPolynomialMonicHornerReduction.stage F H m a c (succ j)) m x) r ≐
      qadd (scalarDot (scalarCompanion (monicValues F m x) m)
        (column (values (GaussianPolynomialMonicHornerReduction.stage F H m a c j) m x) m) m r zero)
        (injectValue (evaluate (entry H j) x) m r) := by
  let R := GaussianPolynomialMonicHornerReduction.stage F H m a c j
  let G := companion F R m (width a c j) c
  have shapes : Γ ⊢[PRAAx] GaussianPolynomialMultiplicationMatrix.stored G m (a+succ j*c) :=
    GaussianPolynomialMultiplicationMatrix.stored_congr (.eqRefl _) (.eqRefl _)
      (by unfold width; ipra_ring) (GaussianPolynomialMultiplicationMatrix.companion_stored _ _ _ _ _)
  have step := GaussianPolynomialMonicHornerReduction.stage_succ (Γ := Γ) F H m a c j
  have e := GaussianPolynomialMonicCompanion.values_congr step (.eqRefl m) (.eqRefl x)
  exact (entry_congr e (.eqRefl _)).eqTrans
    ((inject_step G (entry H j) m a (succ j*c) r x (.andE₁ (.andE₂ shapes)) hIncoming hr).eqTrans
      (qadd_congr (polynomial_step F R m (width a c j) c x r hm hF
        (GaussianPolynomialMonicHornerReduction.stage_shape F H m a c j) hr) (.eqRefl _)))


theorem actual_horner_companion_action_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
      (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶
        length (entry (var 1) (var 5)) ≐ succ (var 3) ⟶ lt (var 7) (var 2) ⟶
        entry (values (GaussianPolynomialMonicHornerReduction.stage (var 0) (var 1)
          (var 2) (var 3) (var 4) (succ (var 5))) (var 2) (var 6)) (var 7) ≐
          qadd (scalarDot (scalarCompanion (monicValues (var 0) (var 2) (var 6)) (var 2))
            (column (values (GaussianPolynomialMonicHornerReduction.stage (var 0) (var 1)
              (var 2) (var 3) (var 4) (var 5)) (var 2) (var 6)) (var 2)) (var 2) (var 7) zero)
            (injectValue (evaluate (entry (var 1) (var 5)) (var 6)) (var 2) (var 7))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI
    (horner_stage_succ _ _ _ _ _ _ _ _ hyp2.wk hyp2 Prf.hyp1 Prf.hyp0)))))

end LeanProofs.IPRA.Analysis.GaussianMonicCompanionAction
