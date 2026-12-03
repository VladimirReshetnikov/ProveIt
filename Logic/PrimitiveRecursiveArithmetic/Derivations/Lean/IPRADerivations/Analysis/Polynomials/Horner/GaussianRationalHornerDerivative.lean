import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalVariableHornerBudget
import IPRADerivations.Analysis.Polynomials.Horner.Perturbation.GaussianRationalHornerPerturbation
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDegree
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicCompanion

/-!
# The derivative of the descending Gaussian-rational Horner fold

The derivative uses the original buffer and the original Horner prefix.
Its recurrence also preserves leading-zero trimming and coefficient
subtraction. A unit of room in the radius pays the derivative by the
ordinary size bound on the larger disk.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.GaussianRationalHornerDerivative

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (horner horner_zero qmul qadd qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr qmul_zero_left qzero_canonical)
open GaussianReciprocalHorner (qadd_zero_right)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalVariableHornerBudget (size size_succ size_zero size_prefix variation variation_succ
  variation_zero denominator denominator_positive)
open GaussianRationalPolynomialDegree (first degree canonicalTail tail_length tail_prefix trim_success degree_balance
  trimmed flag first_zero_prefix)
open GaussianTranslatedNonconstant (zeroPrefix zero_prefix_horner subst_zeroPrefix)
open GaussianCoefficientL1 (subCoefficients)
open GaussianRationalMonicCompanion (difference_prefix sub_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def step : PTm 4 := qadd (qmul (var 1) (var 3)) (horner (var 2) (var 3) (var 0))

def prefixF : PR 3 := recDef qzero step

def derivativePrefix (C z k : PTm n) : PTm n := ap3 prefixF k C z

def evaluate (C z : PTm n) : PTm n := derivativePrefix C z (length C)

ipra_subst derivativePrefix
ipra_subst evaluate

theorem prefix_zero (C z : PTm n) : Γ ⊢[PRAAx] derivativePrefix C z zero ≐ qzero := by
  simpa [derivativePrefix,prefixF,ap3] using (rec_zero_vecCons (Γ := Γ) (qzero : PTm 2) step ![C,z])

theorem prefix_succ (C z k : PTm n) : Γ ⊢[PRAAx]
    derivativePrefix C z (succ k) ≐ qadd (qmul (derivativePrefix C z k) z) (horner C z k) := by
  simpa [derivativePrefix,prefixF,ap3,step] using
    (rec_succ_vecCons (Γ := Γ) (qzero : PTm 2) step k ![C,z])

private theorem advance_zero (C z k : PTm n) (hD : Γ ⊢[PRAAx] derivativePrefix C z k ≐ qzero)
    (hV : Γ ⊢[PRAAx] horner C z k ≐ qzero) : Γ ⊢[PRAAx] derivativePrefix C z (succ k) ≐ qzero :=
  (prefix_succ C z k).eqTrans ((qadd_congr ((qmul_congr hD (.eqRefl z)).eqTrans (qmul_zero_left z)) hV).eqTrans
    (qadd_zero_right qzero qzero_canonical))

theorem evaluate_constant (C z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ one) :
    Γ ⊢[PRAAx] evaluate C z ≐ qzero :=
  (congrAp3 prefixF hC (.eqRefl C) (.eqRefl z)).eqTrans
    (advance_zero C z zero (prefix_zero C z) (horner_zero C z))

private theorem prefix_bound_step (C R z k : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one)
    (hk : Γ ⊢[PRAAx] le k (length C))
    (ih : Γ ⊢[PRAAx] bounded (derivativePrefix C z k) (variation C R k) (denominator C)) :
    Γ ⊢[PRAAx] bounded (derivativePrefix C z (succ k)) (variation C R (succ k)) (denominator C) := by
  have hE := denominator_positive (Γ := Γ) C
  have mul := bound_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (bounded_product _ _ _ _ _ _ hE (le_refl one) ih hz)
  have add := bounded_sum_same _ _ _ _ _ hE mul (size_prefix C R z k hz hk)
  exact bound_congr (prefix_succ C z k).eqSymm
    ((congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans (variation_succ C R k).eqSymm) (.eqRefl _) add

theorem prefix_bounded (C R z k : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one)
    (hk : Γ ⊢[PRAAx] le k (length C)) :
    Γ ⊢[PRAAx] bounded (derivativePrefix C z k) (variation C R k) (denominator C) := by
  let sh (t : PTm n) := Syn.shift t
  let invariant := bounded (derivativePrefix (sh C) (sh z) (var 0)) (variation (sh C) (sh R) (var 0)) (denominator (sh C))
  have result : Γ ⊢[PRAAx] invariant.subst (Syn.inst k) := by
    refine qfIndAtMost hk (le_QF _ _) ?_ ?_
    · simpa [invariant,sh] using
        bound_congr (prefix_zero C z).eqSymm (variation_zero C R).eqSymm (.eqRefl _)
          (GaussianMonicResidualRadius.zero_bounded zero (denominator C) (denominator_positive (Γ := Γ) C))
    · simp [invariant,sh,show Syn.shift (length C) = length (Syn.shift C) by simp [Syn.shift]]
      exact .impI (prefix_bound_step _ _ _ _ (GaussianRationalMetric.shift_bounded_one hz).wk.wk
        (le_of_lt Prf.hyp0) Prf.hyp1)
  simpa [invariant,sh] using result

private def room (C R k : PTm n) : Fm PTm n :=
  le (size C R k+variation C R k) (size C (succ R) k)

ipra_subst room

private theorem room_step (C R k : PTm n) (ih : Γ ⊢[PRAAx] room C R k) :
    Γ ⊢[PRAAx] room C R (succ k) := by
  let S := size C R k
  let V := variation C R k
  let T := size C (succ R) k
  let a := GaussianRationalVariableHornerBudget.coefficient C k
  have gain : Γ ⊢[PRAAx] le S (S+V) := le_add_right S V
  have raw : Γ ⊢[PRAAx] le (R*(S+V)+S+a) (R*(S+V)+(S+V)+a) :=
    add_le_add_right a (add_le_add_left _ gain)
  have right : Γ ⊢[PRAAx] R*(S+V)+(S+V)+a ≐ succ R*(S+V)+a := by ipra_ring
  have left : Γ ⊢[PRAAx] R*(S+V)+S+a ≐ size C R (succ k)+variation C R (succ k) :=
    (by ipra_ring : Γ ⊢[PRAAx] R*(S+V)+S+a ≐ (R*S+a)+(R*V+S)).eqTrans
      (congrAdd (size_succ C R k).eqSymm (variation_succ C R k).eqSymm)
  exact le_trans (le_congr left right raw)
    (le_congr (.eqRefl _) (size_succ C (succ R) k).eqSymm
      (add_le_add_right a (mul_le_mul_left (succ R) ih)))

/-- The derivative budget on the smaller disk is bounded by the usual
value budget on the disk of radius one larger. -/
theorem variation_le_larger_size (C R k : PTm n) :
    Γ ⊢[PRAAx] le (variation C R k) (size C (succ R) k) := by
  have all : Γ ⊢[PRAAx] Fm.all (room (Syn.shift C) (Syn.shift R) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_room]
    · exact le_congr ((zero_add zero).eqSymm.eqTrans
        (congrAdd (size_zero C R).eqSymm (variation_zero C R).eqSymm))
        (size_zero C (succ R)).eqSymm (le_refl zero)
    · exact room_step _ _ _ Prf.hyp0
  have atIndex : Γ ⊢[PRAAx] room C R k := by ipra_simpa_inst [subst_room] using all.allE k
  exact le_trans (le_add_left _ _) atIndex

private def linearity (C P L z k : PTm n) : Fm PTm n :=
  le k L ⟶ derivativePrefix (subCoefficients C P L) z k ≐ qsub (derivativePrefix C z k) (derivativePrefix P z k)

ipra_subst linearity

theorem difference_evaluation (C P L z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ L)
    (hP : Γ ⊢[PRAAx] length P ≐ L) :
    Γ ⊢[PRAAx] evaluate (subCoefficients C P L) z ≐ qsub (evaluate C z) (evaluate P z) := by
  let sh (t : PTm n) := Syn.shift t
  have all : Γ ⊢[PRAAx] Fm.all (linearity (sh C) (sh P) (sh L) (sh z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [sh,subst_linearity]
    · exact .impI ((prefix_zero _ z).eqTrans ((GaussianCoefficientNormOrder.qsub_self qzero).eqSymm.eqTrans
        (qsub_congr (prefix_zero C z).eqSymm (prefix_zero P z).eqSymm))).wk
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := lt i (sh L) :: linearity (sh C) (sh P) (sh L) (sh z) i :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt i (sh L) := Prf.hyp0
      have ih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] linearity (sh C) (sh P) (sh L) (sh z) i) (le_of_lt hi)
      have val := difference_prefix (sh C) (sh P) (sh L) (sh z) i (le_of_lt hi)
      exact (prefix_succ _ _ _).eqTrans ((qadd_congr (qmul_congr ih (.eqRefl _)) val).eqTrans
        ((GaussianRationalHornerPerturbation.affine_difference _ _ _ _ _).eqSymm.eqTrans
          (qsub_congr (prefix_succ _ _ _).eqSymm (prefix_succ _ _ _).eqSymm)))
  have law : Γ ⊢[PRAAx] linearity C P L z L := by ipra_simpa_inst [sh,subst_linearity] using all.allE L
  exact (congrAp3 prefixF (sub_length C P L) (.eqRefl _) (.eqRefl _)).eqTrans
    ((Prf.impE law (le_refl L)).eqTrans
      (qsub_congr (congrAp3 prefixF hC.eqSymm (.eqRefl _) (.eqRefl _))
        (congrAp3 prefixF hP.eqSymm (.eqRefl _) (.eqRefl _))))

private def zeroLaw (C z e k : PTm n) : Fm PTm n := le k e ⟶ derivativePrefix C z k ≐ qzero
ipra_subst zeroLaw

private theorem zero_prefix_derivative (C z e : PTm n) (h : Γ ⊢[PRAAx] zeroPrefix C e) :
    Γ ⊢[PRAAx] derivativePrefix C z e ≐ qzero := by
  let sh (t : PTm n) := Syn.shift t
  have hs : Γ.map Fm.shift ⊢[PRAAx] zeroPrefix (sh C) (sh e) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_zeroPrefix] using h.shift
  have all : Γ ⊢[PRAAx] Fm.all (zeroLaw (sh C) (sh z) (sh e) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [sh,subst_zeroLaw]
    · exact .impI (prefix_zero C z).wk
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := lt i (sh e) :: zeroLaw (sh C) (sh z) (sh e) i :: Γ.map Fm.shift
      have hle := le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh e))
      exact advance_zero (sh C) (sh z) i (.impE Prf.hyp1 hle)
        (zero_prefix_horner (sh C) (sh z) (sh e) i hs.wk.wk hle)
  have atIndex : Γ ⊢[PRAAx] zeroLaw C z e e := by ipra_simpa_inst [sh,subst_zeroLaw] using all.allE e
  exact .impE atIndex (le_refl e)

private def tailLaw (C e L z k : PTm n) : Fm PTm n :=
  le k L ⟶ derivativePrefix (canonicalTail C e L) z k ≐ derivativePrefix C z (e+k)

ipra_subst tailLaw

private theorem tail_evaluation (C e L z : PTm n) (h : Γ ⊢[PRAAx] zeroPrefix C e) :
    Γ ⊢[PRAAx] evaluate (canonicalTail C e L) z ≐ derivativePrefix C z (e+L) := by
  let sh (t : PTm n) := Syn.shift t
  have hs : Γ.map Fm.shift ⊢[PRAAx] zeroPrefix (sh C) (sh e) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_zeroPrefix] using h.shift
  have all : Γ ⊢[PRAAx] Fm.all (tailLaw (sh C) (sh e) (sh L) (sh z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,trivial⟩) [sh,subst_tailLaw]
    · exact .impI ((prefix_zero _ z).eqTrans (((congrAp3 prefixF (add_zero e) (.eqRefl C) (.eqRefl z)).eqTrans
        (zero_prefix_derivative C z e h)).eqSymm)).wk
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      let Δ := lt i (sh L) :: tailLaw (sh C) (sh e) (sh L) (sh z) i :: Γ.map Fm.shift
      have hi := le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt i (sh L))
      have ih := Prf.impE (Prf.hyp1 : Δ ⊢[PRAAx] tailLaw (sh C) (sh e) (sh L) (sh z) i) hi
      have value := tail_prefix (sh C) (sh e) (sh L) (sh z) i hs.wk.wk hi
      exact (prefix_succ _ _ _).eqTrans ((qadd_congr (qmul_congr ih (.eqRefl _)) value).eqTrans
        ((prefix_succ _ _ _).eqSymm.eqTrans (congrAp3 prefixF (by ipra_ring) (.eqRefl _) (.eqRefl _))))
  have law : Γ ⊢[PRAAx] tailLaw C e L z L := by ipra_simpa_inst [sh,subst_tailLaw] using all.allE L
  exact (congrAp3 prefixF (tail_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans (.impE law (le_refl _))

/-- Successful removal of the original leading zero coefficients preserves
the actual derivative evaluation. -/
theorem trimmed_evaluation (C N z : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N)
    (hs : Γ ⊢[PRAAx] flag C N ≐ one) :
    Γ ⊢[PRAAx] evaluate (trimmed C N) z ≐ evaluate C z :=
  (congrAp3 prefixF (congrFst (trim_success C N hs)) (trim_success C N hs) (.eqRefl z)).eqTrans
    ((tail_evaluation C (first C N) (succ (degree C N)) z (first_zero_prefix C N)).eqTrans
      (congrAp3 prefixF ((degree_balance C N hs).eqTrans hC.eqSymm) (.eqRefl _) (.eqRefl _)))

end LeanProofs.IPRA.Analysis.GaussianRationalHornerDerivative
