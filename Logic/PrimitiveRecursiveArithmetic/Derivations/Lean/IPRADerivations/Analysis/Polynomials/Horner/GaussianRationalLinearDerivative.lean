import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSumAlgebra

/-! # Derivatives of the actual linear-factor and scalar-multiplication buffers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalLinearDerivative

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qzero qadd qmul canonical horner horner_zero horner_succ
  horner_canonical qmul_canonical qadd_canonical)
open GaussianRationalHornerDerivative (derivativePrefix prefixF evaluate prefix_zero prefix_succ)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (canonicalCoefficients qadd_congr qmul_congr qsub_congr
  qzero_canonical qzero_add qmul_zero_left qmul_zero_right)
open GaussianRationalLinearProduct (linear padded delayed_zero delayed_succ linear_lookup linear_length
  padded_inside padded_outside padded_canonical qadd_zero_right)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalHornerPerturbation (affine_difference)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalCoefficientScaling (qmul_add scaled)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSumAlgebra (qadd_associative shuffle_four)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute_right (a b x : PTm n) :
    Γ ⊢[PRAAx] qmul (qadd a b) x ≐ qadd (qmul a x) (qmul b x) :=
  (qmul_commutative _ _).eqTrans ((qmul_add x a b).eqTrans
    (qadd_congr (qmul_commutative _ _) (qmul_commutative _ _)))

private theorem add_sub_associate (u c v : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] canonical v) :
    Γ ⊢[PRAAx] qadd u (qsub c v) ≐ qsub (qadd u c) v := by
  have el := qsub_congr (qadd_congr (qmul_one_right u hu) (.eqRefl c))
    ((qadd_congr (qmul_zero_left GaussianRationalSyntheticDivision.qone) (.eqRefl v)).eqTrans (qzero_add v hv))
  have er := qadd_congr ((qmul_congr (qsub_zero_right u hu) (.eqRefl _)).eqTrans (qmul_one_right u hu))
    (.eqRefl (qsub c v))
  exact er.eqSymm.eqTrans ((affine_difference u qzero c v GaussianRationalSyntheticDivision.qone).eqSymm.eqTrans el)

private theorem factor_value_step (r y a p c : PTm n) (hc : Γ ⊢[PRAAx] canonical c) :
    Γ ⊢[PRAAx] qadd (qmul (qadd (qmul (qsub y r) a) p) y) (qsub c (qmul p r)) ≐
      qadd (qmul (qsub y r) (qadd (qmul a y) p)) c := by
  let f := qsub y r
  have e : Γ ⊢[PRAAx] qadd (qmul p y) (qsub c (qmul p r)) ≐ qadd (qmul f p) c := by
    have a := add_sub_associate (Γ := Γ) (qmul p y) c (qmul p r) (qmul_canonical _ _) (qmul_canonical _ _)
    have b := qsub_congr (Γ := Γ) (qadd_congr (qmul_commutative p y) (.eqRefl c))
      ((qmul_commutative p r).eqTrans (qadd_zero_right (qmul r p) (qmul_canonical _ _)).eqSymm)
    exact a.eqTrans (b.eqTrans ((affine_difference y r c qzero p).eqTrans
      (qadd_congr (.eqRefl _) (qsub_zero_right c hc))))
  exact (qadd_congr ((distribute_right _ _ _).eqTrans
    (qadd_congr (qmul_associative f a y) (.eqRefl _))) (.eqRefl _)).eqTrans
    ((qadd_associative _ _ _).eqTrans ((qadd_congr (.eqRefl _) e).eqTrans
      ((qadd_associative _ _ _).eqSymm.eqTrans (qadd_congr (qmul_add _ _ _).eqSymm (.eqRefl _)))))

private theorem factor_derivative_step (f y a d p : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul (qadd (qmul f d) a) y) (qadd (qmul f a) p) ≐
      qadd (qmul f (qadd (qmul d y) a)) (qadd (qmul a y) p) := by
  exact (qadd_congr ((distribute_right _ _ _).eqTrans
    (qadd_congr (qmul_associative f d y) (.eqRefl _))) (.eqRefl _)).eqTrans
    ((qadd_associative _ _ _).eqSymm.eqTrans ((shuffle_four _ _ _ _).eqTrans
      (qadd_congr (qmul_add _ _ _).eqSymm (.eqRefl _))))

private def linearLaw (C r y N j : PTm n) : Fm PTm n :=
  (horner (linear C r N) y (succ j) ≐ qadd (qmul (qsub y r) (horner C y j)) (padded C N j)) ⋏
  (derivativePrefix (linear C r N) y (succ j) ≐
    qadd (qmul (qsub y r) (derivativePrefix C y j)) (horner C y j))

ipra_subst linearLaw

private theorem linear_law_zero (C r y N : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ N)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients C) : Γ ⊢[PRAAx] linearLaw C r y N zero := by
  have hp := padded_canonical C N zero hC hc
  have e := (linear_lookup C r N zero (zero_le _)).eqTrans
    ((qsub_congr (.eqRefl _) ((qmul_congr (delayed_zero C N) (.eqRefl r)).eqTrans (qmul_zero_left r))).eqTrans
      (qsub_zero_right _ hp))
  have hv := (horner_succ (linear C r N) y zero).eqTrans
    ((qadd_congr ((qmul_congr (horner_zero _ _) (.eqRefl y)).eqTrans (qmul_zero_left y)) e).eqTrans
      (qzero_add _ hp))
  have hD := (prefix_succ (Γ := Γ) (linear C r N) y zero).eqTrans
    ((qadd_congr ((qmul_congr (prefix_zero _ _) (.eqRefl y)).eqTrans (qmul_zero_left y))
      (horner_zero _ _)).eqTrans (qzero_add _ qzero_canonical))
  exact .andI (hv.eqTrans ((qadd_congr ((qmul_congr (.eqRefl _) (horner_zero C y)).eqTrans
    (qmul_zero_right _)) (.eqRefl _)).eqTrans (qzero_add _ hp)).eqSymm)
    (hD.eqTrans ((qadd_congr ((qmul_congr (.eqRefl _) (prefix_zero C y)).eqTrans
      (qmul_zero_right _)) (horner_zero C y)).eqTrans (qzero_add _ qzero_canonical)).eqSymm)

private theorem linear_law_step (C r y N j : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ N)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients C) (hj : Γ ⊢[PRAAx] lt j N)
    (ih : Γ ⊢[PRAAx] linearLaw C r y N j) : Γ ⊢[PRAAx] linearLaw C r y N (succ j) := by
  let f := qsub y r
  let a := horner C y j
  let d := derivativePrefix C y j
  let p := padded C N j
  let c := padded C N (succ j)
  have ev : Γ ⊢[PRAAx] horner C y (succ j) ≐ qadd (qmul a y) p :=
    (horner_succ C y j).eqTrans (qadd_congr (.eqRefl _) (padded_inside C N j hj).eqSymm)
  have ec : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.MasterCertificate.entry (linear C r N) (succ j) ≐
      qsub c (qmul p r) :=
    (linear_lookup C r N (succ j) hj).eqTrans (qsub_congr (.eqRefl _)
      (qmul_congr (delayed_succ C N j) (.eqRefl _)))
  refine .andI ?_ ?_
  · exact (horner_succ (linear C r N) y (succ j)).eqTrans
      ((qadd_congr (qmul_congr ih.andE₁ (.eqRefl y)) ec).eqTrans
        ((factor_value_step r y a p c (padded_canonical C N _ hC hc)).eqTrans
          (qadd_congr (qmul_congr (.eqRefl f) ev.eqSymm) (.eqRefl c))))
  · exact (prefix_succ (linear C r N) y (succ j)).eqTrans
      ((qadd_congr (qmul_congr ih.andE₂ (.eqRefl y)) ih.andE₁).eqTrans
        ((factor_derivative_step f y a d p).eqTrans
          (qadd_congr (qmul_congr (.eqRefl f) (prefix_succ C y j).eqSymm) ev.eqSymm)))

private theorem linear_law (C r y N j : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ N)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients C) (hj : Γ ⊢[PRAAx] le j N) :
    Γ ⊢[PRAAx] linearLaw C r y N j := by
  let invariant := linearLaw (Syn.shift C) (Syn.shift r) (Syn.shift y) (Syn.shift N) (var 0)
  have hQF : invariant.QF := ⟨trivial, trivial⟩
  have atIndex : Γ ⊢[PRAAx] invariant.subst (Syn.inst j) := by
    refine qfIndAtMost hj hQF ?_ ?_
    · simpa [invariant] using linear_law_zero C r y N hC hc
    · ipra_ind_simp [invariant, subst_linearLaw, subst_repl_shift]
      refine .impI ?_
      have len : Γ.map Fm.shift ⊢[PRAAx] length (Syn.shift C) ≐ Syn.shift N := by
        simpa only [Fm.shift,Fm.subst_eq,subst_length,Syn.shift] using hC.shift
      have can : Γ.map Fm.shift ⊢[PRAAx] canonicalCoefficients (Syn.shift C) := by
        simpa only [Fm.shift,GaussianRationalSyntheticDivision.subst_canonicalCoefficients,Syn.shift] using hc.shift
      exact linear_law_step _ _ _ _ _ len.wk.wk can.wk.wk Prf.hyp0 Prf.hyp1
  simpa [invariant] using atIndex

/-- Product rule for the literal linear-factor constructor. The evaluated
derivative is the existing derivative of the original Horner program. -/
theorem linear_derivative (C r y N : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ N)
    (hc : Γ ⊢[PRAAx] canonicalCoefficients C) :
    Γ ⊢[PRAAx] evaluate (linear C r N) y ≐
      qadd (qmul (qsub y r) (evaluate C y)) (GaussianRationalHorner.evaluate C y) :=
  (congrAp3 prefixF (linear_length C r N) (.eqRefl (linear C r N)) (.eqRefl y)).eqTrans
    ((linear_law C r y N N hC hc (le_refl _)).andE₂.eqTrans
      (qadd_congr (qmul_congr (.eqRefl _) (congrAp3 prefixF hC.eqSymm (.eqRefl C) (.eqRefl y)))
        (congrAp3 GaussianRationalHorner.hornerF hC.eqSymm (.eqRefl C) (.eqRefl y))))


private def scaleLaw (C s y j : PTm n) : Fm PTm n :=
  le j (length C) ⟶ derivativePrefix (scaled C s) y j ≐ qmul s (derivativePrefix C y j)

ipra_subst scaleLaw

private theorem scale_law_step (C s y j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length C))
    (ih : Γ ⊢[PRAAx] derivativePrefix (scaled C s) y j ≐ qmul s (derivativePrefix C y j)) :
    Γ ⊢[PRAAx] derivativePrefix (scaled C s) y (succ j) ≐ qmul s (derivativePrefix C y (succ j)) :=
  (prefix_succ _ _ _).eqTrans
    ((qadd_congr ((qmul_congr ih (.eqRefl _)).eqTrans (qmul_associative _ _ _))
      (GaussianRationalCoefficientScaling.horner_linearity C s y j (le_of_lt hj))).eqTrans
        ((qmul_add _ _ _).eqSymm.eqTrans (qmul_congr (.eqRefl _) (prefix_succ _ _ _).eqSymm)))

private theorem scale_prefix (C s y j : PTm n) (hj : Γ ⊢[PRAAx] le j (length C)) :
    Γ ⊢[PRAAx] derivativePrefix (scaled C s) y j ≐ qmul s (derivativePrefix C y j) := by
  have all : Γ ⊢[PRAAx] .all (scaleLaw (Syn.shift C) (Syn.shift s) (Syn.shift y) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [subst_scaleLaw]
    · exact .impI ((prefix_zero _ _).eqTrans
        (((qmul_congr (.eqRefl _) (prefix_zero _ _)).eqTrans (qmul_zero_right _)).eqSymm))
    · exact .impI (scale_law_step _ _ _ _ Prf.hyp0
        (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0)))
  have rule : Γ ⊢[PRAAx] scaleLaw C s y j := by
    simpa only [subst_scaleLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE j
  exact .impE rule hj

/-- The derivative of the actual scaled coefficient buffer has the same
scaling as its Horner value. -/
theorem scaled_derivative (C s y : PTm n) :
    Γ ⊢[PRAAx] evaluate (scaled C s) y ≐ qmul s (evaluate C y) :=
  (congrAp3 prefixF (GaussianRationalCoefficientScaling.scaled_length C s) (.eqRefl _) (.eqRefl _)).eqTrans
    (scale_prefix C s y (length C) (le_refl _))

end LeanProofs.IPRA.Analysis.GaussianRationalLinearDerivative
