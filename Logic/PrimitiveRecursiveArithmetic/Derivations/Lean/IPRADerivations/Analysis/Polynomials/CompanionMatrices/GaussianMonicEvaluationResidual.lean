import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationMatrix
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalVariableHornerBudget

/-!
# The exact residual in a monic multiplication-matrix row evaluation

Away from a root, the companion action differs from the expected
eigenvalue action by the defining polynomial multiplied by a
computed Horner prefix. The prefix reads the actual leading entries
discarded by each original companion stage.
-/

namespace LeanProofs.IPRA.Analysis.GaussianMonicEvaluationResidual

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qzero qmul qadd evaluate horner horner_zero horner_succ horner_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qmul_zero_right qzero_add)
open GaussianRationalSyntheticCoefficientValues (qadd_sub_recode)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (power power_zero bound_congr bounded_product)
open GaussianReciprocalHorner (qmul_one_right qmul_associative qadd_commutative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values values_congr evaluation_congr monicValues companion_evaluation)
open GaussianPolynomialMultiplicationMatrix
  (stage subst_stage stage_zero stage_succ stage_shape normalized_values_evaluation
    multiply_power_step matrixPairing pairing_stage_evaluation)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def leadData (F G m a c x : PTm n) : PTm n :=
  pairT F (pairT G (pairT m (pairT a (pairT c x))))

private def fields (p : PTm n) (i : Fin 6) : PTm n :=
  ![fstT p, fstT (sndT p), fstT (sndT (sndT p)), fstT (sndT (sndT (sndT p))),
    fstT (sndT (sndT (sndT (sndT p)))), sndT (sndT (sndT (sndT (sndT p))))] i

@[simp] private theorem subst_fields {k : ℕ} (σ : Fin n → PTm k) (p : PTm n) (i : Fin 6) :
    Syn.subst σ (fields p i) = fields (Syn.subst σ p) i := by fin_cases i <;> simp [fields]

private theorem field_at (F G m a c x : PTm n) (i : Fin 6) : Γ ⊢[PRAAx]
    fields (leadData F G m a c x) i ≐ ![F,G,m,a,c,x] i := by
  fin_cases i
  · exact fst_pair _ _
  · exact (snd_pair _ _).fstE
  · exact (snd_pair _ _).sndE.fstE
  · exact (snd_pair _ _).sndE.sndE.fstE
  · exact (snd_pair _ _).sndE.sndE.sndE.fstE
  · exact (snd_pair _ _).sndE.sndE.sndE.sndE

private def leadBody : PTm 2 := evaluate
  (entry (stage (fields (var 1) 0) (fields (var 1) 1) (fields (var 1) 2)
    (fields (var 1) 3) (fields (var 1) 4) (var 0)) zero) (fields (var 1) 5)

private def leadSequence (F G m a c x : PTm n) : PTm n :=
  sequence leadBody m (leadData F G m a c x)

ipra_subst leadData
ipra_subst leadSequence

private theorem lead_at (F G m a c x j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (leadSequence F G m a c x) j ≐ evaluate (entry (stage F G m a c j) zero) x := by
  refine (sequence_decode leadBody hj).eqTrans ?_
  simp only [leadBody,inst2,GaussianRationalHorner.subst_evaluate,subst_entry,subst_stage,subst_fields,
    ConciseIPRA.PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (evaluate (entry (stage (var 0) (var 1) (var 2) (var 3) (var 4) (var 6)) zero) (var 5) : PTm 7)
    with [field_at F G m a c x 0,field_at F G m a c x 1,field_at F G m a c x 2,field_at F G m a c x 3,
      field_at F G m a c x 4,field_at F G m a c x 5,.eqRefl j]

def quotientValue (F G m a c x y j : PTm n) : PTm n :=
  horner (leadSequence F G m a c x) y j

ipra_subst quotientValue

private def stageValue (F G m a c x y j : PTm n) : PTm n :=
  evaluate (values (stage F G m a c j) m x) y

ipra_subst stageValue

private def invariant (F G m a c x y j : PTm n) : Fm PTm n :=
  le j m ⟶ qmul (evaluate (values G m x) y) (power y j) ≐
    qadd (qmul (evaluate (monicValues F m x) y) (quotientValue F G m a c x y j))
      (stageValue F G m a c x y j)

ipra_subst invariant

private theorem advance_error (y F a q u : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul y (qmul F q)) (qadd (qmul F a) u) ≐
      qadd (qmul F (qadd (qmul q y) a)) u := by
  have rotate : Γ ⊢[PRAAx] qmul y (qmul F q) ≐ qmul F (qmul q y) :=
    (qmul_commutative y (qmul F q)).eqTrans (qmul_associative F q y)
  exact (qadd_congr rotate (.eqRefl _)).eqTrans
    ((qadd_associative _ _ _).eqSymm.eqTrans (qadd_congr (qmul_add F (qmul q y) a).eqSymm (.eqRefl _)))

private theorem invariant_zero (F G m a c x y : PTm n) : Γ ⊢[PRAAx] invariant F G m a c x y zero := by
  refine .impI ?_
  let Δ := le zero m :: Γ
  have v := (evaluation_congr (values_congr (stage_zero (Γ := Δ) F G m a c) (.eqRefl _) (.eqRefl _)) (.eqRefl _)).eqTrans
    (normalized_values_evaluation G m x y)
  have zero := qmul_congr (.eqRefl (evaluate (monicValues F m x) y)) (horner_zero (Γ := Δ) (leadSequence F G m a c x) y)
  exact ((qmul_congr (.eqRefl _) (power_zero y)).eqTrans (qmul_one_right _ (horner_canonical _ _ _))).eqTrans
    (v.eqSymm.eqTrans ((qadd_congr (zero.eqTrans (qmul_zero_right _)) (.eqRefl _)).eqTrans
      (qzero_add _ (horner_canonical _ _ _))).eqSymm)

private theorem invariant_succ (F G m a c x y j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m c)
    (hg : Γ ⊢[PRAAx] rowShape G m a) (h : Γ ⊢[PRAAx] invariant F G m a c x y j) :
    Γ ⊢[PRAAx] invariant F G m a c x y (succ j) := by
  refine .impI ?_
  let H := stage F G m a c j
  let f := evaluate (monicValues F m x) y
  let q := quotientValue F G m a c x y j
  let a₀ := evaluate (entry H zero) x
  let u := stageValue F G m a c x y j
  let v := stageValue F G m a c x y (succ j)
  let Δ := lt j m :: Γ
  have hj : Δ ⊢[PRAAx] lt j m := Prf.hyp0
  have old : Δ ⊢[PRAAx] qmul (evaluate (values G m x) y) (power y j) ≐ qadd (qmul f q) u :=
    .impE h.wk (le_trans (le_succ_self j) hj)
  have step : Δ ⊢[PRAAx] qmul y u ≐ qadd (qmul f a₀) v :=
    (companion_evaluation F H m (GaussianPolynomialMultiplicationMatrix.bound a c j) c x y
      hm.wk hf.wk (stage_shape F G m a c j hg.wk)).eqTrans
        (qadd_congr (.eqRefl _) (evaluation_congr (values_congr (stage_succ F G m a c j).eqSymm (.eqRefl _) (.eqRefl _)) (.eqRefl _)))
  have next : Δ ⊢[PRAAx] quotientValue F G m a c x y (succ j) ≐ qadd (qmul q y) a₀ :=
    (horner_succ _ _ _).eqTrans (qadd_congr (.eqRefl _) (lead_at F G m a c x j hj))
  exact (multiply_power_step (evaluate (values G m x) y) y j).eqSymm.eqTrans
    ((qmul_congr (.eqRefl _) old).eqTrans ((qmul_add y (qmul f q) u).eqTrans
      ((qadd_congr (.eqRefl _) step).eqTrans
        ((advance_error y f a₀ q v).eqTrans (qadd_congr (qmul_congr (.eqRefl _) next.eqSymm) (.eqRefl _))))))

theorem matrix_pairing_residual (F G m a c x y j : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m c)
    (hg : Γ ⊢[PRAAx] rowShape G m a) (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx]
    qsub (qmul (evaluate (values G m x) y) (power y j)) (matrixPairing F G m a c j x y) ≐
      qmul (evaluate (monicValues F m x) y) (quotientValue F G m a c x y j) := by
  let F₁ := Syn.shift F
  let G₁ := Syn.shift G
  let m₁ := Syn.shift m
  let a₁ := Syn.shift a
  let c₁ := Syn.shift c
  let x₁ := Syn.shift x
  let y₁ := Syn.shift y
  have mm : Γ.map Fm.shift ⊢[PRAAx] le one m₁ := Order.shift_one_le hm
  have ff : Γ.map Fm.shift ⊢[PRAAx] rowShape F₁ m₁ c₁ := by
    simpa only [F₁,m₁,c₁,Fm.shift,Syn.shift,subst_rowShape] using hf.shift
  have gg : Γ.map Fm.shift ⊢[PRAAx] rowShape G₁ m₁ a₁ := by
    simpa only [G₁,m₁,a₁,Fm.shift,Syn.shift,subst_rowShape] using hg.shift
  have all : Γ ⊢[PRAAx] .all (invariant F₁ G₁ m₁ a₁ c₁ x₁ y₁ (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [F₁,G₁,m₁,a₁,c₁,x₁,y₁,subst_invariant]
    · exact invariant_zero F G m a c x y
    · exact invariant_succ F₁ G₁ m₁ a₁ c₁ x₁ y₁ (var 0) mm.wk ff.wk gg.wk Prf.hyp0
  have h : Γ ⊢[PRAAx] invariant F G m a c x y j := by
    simpa only [F₁,G₁,m₁,a₁,c₁,x₁,y₁,subst_invariant,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE j
  let v := stageValue F G m a c x y j
  let d := qmul (evaluate (monicValues F m x) y) (quotientValue F G m a c x y j)
  have comparison := (Prf.impE h (le_trans (le_succ_self _) hj)).eqTrans (qadd_commutative d v)
  exact (qsub_congr comparison (pairing_stage_evaluation _ _ _ _ _ _ _ _ hm hj)).eqTrans
    ((qadd_sub_recode v d).eqTrans (recode_eq d (GaussianRationalHorner.qmul_canonical _ _)))

/-- The quotient magnitude is evaluated from the actual discarded
coefficients and the radius of the query point. -/
def residualBudget (F G m a c x U j : PTm n) : PTm n :=
  GaussianRationalVariableHornerBudget.size (leadSequence F G m a c x) U j

def residualDenominator (F G m a c x : PTm n) : PTm n :=
  GaussianRationalVariableHornerBudget.denominator (leadSequence F G m a c x)

theorem matrix_pairing_error (F G m a c x y j U P Q : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m c)
    (hg : Γ ⊢[PRAAx] rowShape G m a) (hj : Γ ⊢[PRAAx] lt j m)
    (hq : Γ ⊢[PRAAx] le one Q) (hu : Γ ⊢[PRAAx] bounded y U one)
    (hp : Γ ⊢[PRAAx] bounded (evaluate (monicValues F m x) y) P Q) : Γ ⊢[PRAAx]
    distanceBounded (qmul (evaluate (values G m x) y) (power y j)) (matrixPairing F G m a c j x y)
      (P*residualBudget F G m a c x U j) (Q*residualDenominator F G m a c x) := by
  let C := leadSequence F G m a c x
  have len : Γ ⊢[PRAAx] length C ≐ m := sequence_length _ _ _
  have quo := GaussianRationalVariableHornerBudget.size_prefix C U y j hu
    (le_congr (.eqRefl _) len.eqSymm (le_trans (le_succ_self _) hj))
  exact bound_congr (matrix_pairing_residual F G m a c x y j hm hf hg hj).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product (evaluate (monicValues F m x) y) (quotientValue F G m a c x y j)
      P Q (residualBudget F G m a c x U j) (residualDenominator F G m a c x)
      hq (GaussianRationalVariableHornerBudget.denominator_positive C) hp quo)

theorem actual_matrix_pairing_residual_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶ lt (var 7) (var 2) ⟶
      qsub (qmul (evaluate (values (var 1) (var 2) (var 5)) (var 6)) (power (var 6) (var 7)))
        (matrixPairing (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 5) (var 6)) ≐
        qmul (evaluate (monicValues (var 0) (var 2) (var 5)) (var 6))
          (quotientValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))) :=
  closeUniv 8 (.impI (.impI (.impI (.impI (matrix_pairing_residual _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0)))))

theorem actual_matrix_pairing_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (le one (var 2) ⟶ rowShape (var 0) (var 2) (var 4) ⟶ rowShape (var 1) (var 2) (var 3) ⟶ lt (var 7) (var 2) ⟶
      le one (var 10) ⟶ bounded (var 6) (var 8) one ⟶ bounded (evaluate (monicValues (var 0) (var 2) (var 5)) (var 6)) (var 9) (var 10) ⟶
      distanceBounded (qmul (evaluate (values (var 1) (var 2) (var 5)) (var 6)) (power (var 6) (var 7)))
        (matrixPairing (var 0) (var 1) (var 2) (var 3) (var 4) (var 7) (var 5) (var 6))
        (var 9*residualBudget (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 8) (var 7))
        (var 10*residualDenominator (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))) :=
  closeUniv 11 (.impI (.impI (.impI (.impI (.impI (.impI (.impI (matrix_pairing_error _ _ _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk.wk.wk.wk.wk Prf.hyp1.wk.wk.wk.wk Prf.hyp1.wk.wk.wk Prf.hyp1.wk.wk hyp2 Prf.hyp1 Prf.hyp0))))))))

end LeanProofs.IPRA.Analysis.GaussianMonicEvaluationResidual
