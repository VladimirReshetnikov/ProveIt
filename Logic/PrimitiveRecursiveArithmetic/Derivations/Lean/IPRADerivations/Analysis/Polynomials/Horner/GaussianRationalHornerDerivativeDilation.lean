import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-! The derivative of the dilated descending Horner buffer carries one extra
power of the dilation radius. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianRationalHornerDerivativeDilation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (horner horner_zero horner_succ qmul qadd qzero canonical qadd_canonical canonical_congr)
open GaussianRationalHornerDerivative (derivativePrefix evaluate prefixF prefix_zero prefix_succ)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qzero_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power power_zero)
open GaussianRationalPolynomialDilation (dilated dilated_lookup dilated_length)
open GaussianRationalTravelScaling (radius ratio inverse scaled scaled_index_congr scaled_point_congr
  ratio_scaled_succ inverse_next_power)
open GaussianRationalPowerExpansion (remaining_before)
open GaussianRationalCoefficientScaling (qmul_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_zero_point (A B e : PTm n) :
    Γ ⊢[PRAAx] scaled A B e qzero ≐ qzero :=
  (qmul_commutative _ _).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _)

private theorem derivative_canonical (C z i : PTm n) :
    Γ ⊢[PRAAx] canonical (derivativePrefix C z i) := by
  refine .orE (zero_or_succ i) ?_ ?_
  · have h : (i ≐ zero) :: Γ ⊢[PRAAx] i ≐ zero := Prf.hyp0
    exact canonical_congr ((congrAp3 prefixF h (.eqRefl _) (.eqRefl _)).eqTrans (prefix_zero C z)) qzero_canonical
  · have h : (i ≐ succ (pred i)) :: Γ ⊢[PRAAx] i ≐ succ (pred i) := Prf.hyp0
    exact canonical_congr ((congrAp3 prefixF h (.eqRefl _) (.eqRefl _)).eqTrans (prefix_succ C z (pred i)))
      (qadd_canonical _ _)

private def prefixLaw (C N A B z i : PTm n) : Fm PTm n :=
  let E := dilated C N (radius A B)
  let w := ratio A B z
  let e := monus (succ N) i
  (horner E w i ≐ scaled A B e (horner C z i)) ⋏
    (derivativePrefix E w i ≐ scaled A B (succ e) (derivativePrefix C z i))

ipra_subst prefixLaw

private theorem scaled_advance (A B z e h c : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qadd (qmul (scaled A B (succ e) h) (ratio A B z)) (scaled A B e c) ≐
      scaled A B e (qadd (qmul h z) c) :=
  (qadd_congr ((qmul_commutative _ _).eqTrans ((ratio_scaled_succ A B z e h hA hB).eqTrans
    (scaled_point_congr A B e (qmul_commutative z h)))) (.eqRefl _)).eqTrans
    (qmul_add _ _ _).eqSymm

private theorem prefix_step (C N A B z i : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) (ih : Γ ⊢[PRAAx] prefixLaw C N A B z i) :
    Γ ⊢[PRAAx] prefixLaw C N A B z (succ i) := by
  let E := dilated C N (radius A B)
  let w := ratio A B z
  let e := monus N i
  have hin := Order.le_of_lt_succ hi
  have old := remaining_before N i hin
  have next := succ_monus_succ (Γ := Γ) N i
  have hV := (Prf.andE₁ ih).eqTrans (scaled_index_congr A B (horner C z i) old)
  have hD := (Prf.andE₂ ih).eqTrans (scaled_index_congr A B (derivativePrefix C z i) (congrSucc old))
  have hentry : Γ ⊢[PRAAx] entry E i ≐ scaled A B e (entry C i) :=
    (dilated_lookup C N (radius A B) i hin).eqTrans (qmul_commutative _ _)
  apply Prf.andI
  · exact (horner_succ E w i).eqTrans ((qadd_congr (qmul_congr hV (.eqRefl _)) hentry).eqTrans
      ((scaled_advance A B z e _ _ hA hB).eqTrans
        ((scaled_point_congr A B e (horner_succ C z i).eqSymm).eqTrans
          (scaled_index_congr A B _ next.eqSymm))))
  · exact (prefix_succ E w i).eqTrans ((qadd_congr (qmul_congr hD (.eqRefl _)) hV).eqTrans
      ((scaled_advance A B z (succ e) _ _ hA hB).eqTrans
        ((scaled_point_congr A B (succ e) (prefix_succ C z i).eqSymm).eqTrans
          (scaled_index_congr A B _ (congrSucc next.eqSymm)))))

private theorem prefix_law (C N A B z i : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) (hi : Γ ⊢[PRAAx] le i (succ N)) :
    Γ ⊢[PRAAx] prefixLaw C N A B z i := by
  let sh (t : PTm n) := Syn.shift t
  have result : Γ ⊢[PRAAx] (prefixLaw (sh C) (sh N) (sh A) (sh B) (sh z) (var 0)).subst (Syn.inst i) := by
    refine qfIndAtMost hi ⟨trivial,trivial⟩ ?_ ?_
    · ipra_ind_simp [subst_prefixLaw, sh, Syn.subst_inst_shift]
      exact .andI ((horner_zero _ _).eqTrans ((scaled_zero_point A B _).eqSymm.eqTrans
        (scaled_point_congr A B _ (horner_zero C z).eqSymm)))
        ((prefix_zero _ _).eqTrans ((scaled_zero_point A B _).eqSymm.eqTrans
          (scaled_point_congr A B _ (prefix_zero C z).eqSymm)))
    · ipra_ind_simp [subst_prefixLaw, sh, subst_repl_shift,
        show Syn.shift (succ N) = succ (Syn.shift N) by simp [Syn.shift]]
      exact .impI (prefix_step _ _ _ _ _ _ (Order.shift_one_le hA).wk.wk (Order.shift_one_le hB).wk.wk Prf.hyp0 Prf.hyp1)
  ipra_simpa_inst [subst_prefixLaw, sh] using result

/-- Recover the original derivative from the actual dilated buffer by
evaluating at the normalized point and dividing by the dilation radius. -/
theorem derivative_unscaled (C N A B z : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] qmul (inverse A B) (evaluate (dilated C N (radius A B)) (ratio A B z)) ≐
      evaluate C z := by
  let E := dilated C N (radius A B)
  let w := ratio A B z
  have law := Prf.andE₂ (prefix_law C N A B z (succ N) hA hB (le_refl _))
  have exactScaled : Γ ⊢[PRAAx] evaluate E w ≐ scaled A B one (evaluate C z) :=
    (congrAp3 prefixF (dilated_length C N (radius A B)) (.eqRefl _) (.eqRefl _)).eqTrans
      (law.eqTrans ((scaled_index_congr A B _ (congrSucc (monus_self (succ N)))).eqTrans
        (scaled_point_congr A B one (congrAp3 prefixF hC.eqSymm (.eqRefl _) (.eqRefl _)))))
  have unit : Γ ⊢[PRAAx] qmul (inverse A B) (power (radius A B) one) ≐
      GaussianRationalSyntheticDivision.qone :=
    (inverse_next_power A B zero hA hB).eqTrans (power_zero _)
  exact (qmul_congr (.eqRefl _) exactScaled).eqTrans
    (GaussianRationalInvertibleNorm.qmul_roundtrip _ _ _ unit (derivative_canonical C z (length C)))

end LeanProofs.IPRA.Analysis.GaussianRationalHornerDerivativeDilation
