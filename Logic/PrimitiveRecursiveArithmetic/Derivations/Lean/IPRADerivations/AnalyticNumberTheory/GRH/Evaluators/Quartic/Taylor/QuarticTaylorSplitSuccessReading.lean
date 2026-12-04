import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitProgram

/-!
# Standard success of the degree scan on the scheduled quartic table

The object degree scan has only the two checked return flags. Its failure
case forces zero Horner evaluation. The finite approximation at two
supplies a nonzero Horner value in the standard model.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitSuccessReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate hornerF qzero)
open GaussianRationalPolynomialDegree (flag flag_cases all_zero_of_flag_zero)
open GaussianTranslatedNonconstant (zero_prefix_horner)
open StandardArithmetic (eval_eq eval_eq_single)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (read_eq_of_value_eq read_qzero)
open QuarticTaylorBudgets (termCount termCount_positive)
open QuarticTaylorScheduledTable
open scoped Fm

variable {n : ℕ}

/-- A standard-model nonzero Horner value rules out the actual degree fallback. -/
theorem read_flag_of_nonzero_horner (C N z : PTm n) (e : Fin n → ℕ)
    (hlen : ([] : List (Fm PTm n)) ⊢[PRAAx] length C ≐ succ N)
    (hnz : readGaussian (evaluate C z) e ≠ 0) :
    termValue (flag C N) e = 1 := by
  have hc := naturalTerms_sound (flag_cases (Γ := ([] : List (Fm PTm n))) C N) e (by simp)
  change termValue (flag C N) e = 0 ∨ termValue (flag C N) e = 1 at hc
  rcases hc with hz | ho
  · have h := all_zero_of_flag_zero C N (Γ := [flag C N ≐ zero]) Prf.hyp0
    have he : [flag C N ≐ zero] ⊢[PRAAx] evaluate C z ≐ qzero :=
      (congrAp3 hornerF hlen.wk (.eqRefl _) (.eqRefl _)).eqTrans
        (zero_prefix_horner C z (succ N) (succ N) h (le_refl _))
    have hguard : naturalTerms.Holds (flag C N ≐ zero) e := hz
    have heval := read_eq_of_value_eq e (eval_eq_single e hguard he)
    rw [read_qzero] at heval
    exact False.elim (hnz heval)
  · exact ho

/-- At sufficient approximation precision, the scheduled table has a successful degree scan. -/
theorem read_scheduled_flag (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e) :
    termValue (flag (scheduledTable m J k) (pred (termCount m J k))) e = 1 := by
  have hlen := (scheduled_length (Γ := ([] : List (Fm PTm n))) m J k).eqTrans
    (Common.pos_of_one_le (termCount_positive m J k))
  have hmargin := read_scheduled_at_two_margin m J k e hm hk
  apply read_flag_of_nonzero_horner (z := twoQuery J) _ _ e hlen
  intro hz
  rw [hz,norm_zero] at hmargin
  norm_num at hmargin

/-- The literal split program returns its success tag in the ordinary
complex-number interpretation at the checked quartic precision. -/
theorem read_returned_status (m J k t : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e) :
    termValue (QuarticTaylorSplitProgram.returnedStatus m J k t) e = 1 := by
  rw [StandardArithmetic.eval_eq e (QuarticTaylorSplitProgram.returned_status m J k t)]
  exact read_scheduled_flag m J k e hm hk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplitSuccessReading
