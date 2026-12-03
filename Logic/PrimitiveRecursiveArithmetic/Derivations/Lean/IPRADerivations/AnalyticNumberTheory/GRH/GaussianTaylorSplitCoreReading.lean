import IPRADerivations.AnalyticNumberTheory.GRH.QuarticTaylorSplitError
import IPRADerivations.AnalyticNumberTheory.GRH.QuarticTaylorReturnedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.StandardGaussianCoefficientError

/-!
# Value error of a successful tagged rational split
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitCoreReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open StandardArithmetic (eval_pw eval_two eval_eq_single holds_le)
open StandardGaussian (readRational readGaussian_congr)
open StandardGaussianFiniteFolds (bufferPolynomial read_eq_of_value_eq)
open StandardGaussianCoefficientError (read_rationalLE read_multiply read_eta norm_eval_sub_le)
open QuarticTaylorReturnedFactors (buffer_eq_of_horner)
open GaussianTaylorSplitCore
open scoped Fm

variable {n : ℕ}

private theorem holds_two (A B : Fm PTm n) (e : Fin n → ℕ)
    (hA : naturalTerms.Holds A e) (hB : naturalTerms.Holds B e) :
    ∀ φ ∈ [A,B], naturalTerms.Holds φ e := by
  intro φ hφ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hφ
  rcases hφ with rfl | rfl
  · exact hA
  · exact hB

/-- The scaled coefficient budget controls the evaluated split on a disk.
The successful constant case has zero error. -/
theorem buffer_error (S bound t : PTm n) (e : Fin n → ℕ)
    (hlen : ([] : List (Fm PTm n)) ⊢[PRAAx] length S ≐ succ bound)
    (h : naturalTerms.Holds (status S bound ≐ one) e) {x : ℂ} {r ε : ℝ}
    (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hε : 0 ≤ ε)
    (hpayment : readRational (GaussianRationalL1.qL1 (lead S bound)) e/
      (2 : ℝ)^(termValue t e)*r^(termValue (succ (degree S bound)) e) ≤ ε) :
    ‖(bufferPolynomial (returnedPolynomial S bound t) e).eval x-
      (bufferPolynomial S e).eval x‖ ≤ ε := by
  let d := degree S bound
  let C := trim S bound
  let D := returnedPolynomial S bound t
  rcases Nat.eq_zero_or_pos (termValue d e) with hd | hd
  · have hd' : naturalTerms.Holds (d ≐ zero) e := hd.trans (StandardArithmetic.eval_zero e).symm
    have he : bufferPolynomial D e = bufferPolynomial S e := by
      apply buffer_eq_of_horner e
      intro z
      have heq : [d ≐ zero,status S bound ≐ one] ⊢[PRAAx] evaluate D z ≐ evaluate S z :=
        constant_evaluation S bound t z hlen.wk.wk Prf.hyp0.wk Prf.hyp0
      have hv := naturalTerms_sound heq e (holds_two _ _ e hd' h)
      exact read_eq_of_value_eq e hv
    change ‖(bufferPolynomial D e).eval x-(bufferPolynomial S e).eval x‖ ≤ _
    rw [he,sub_self,norm_zero]
    exact hε
  · have hg : naturalTerms.Holds (le one d) e := (holds_le _ _ e).2 (by change 1 ≤ termValue d e; omega)
    have hp : [le one d,status S bound ≐ one] ⊢[PRAAx]
        RationalArgmin.rationalLE
          (coefficientNorm (subCoefficients C D (succ d)))
          (RationalArithmetic.multiply (GaussianRationalL1.qL1 (lead S bound))
            (GaussianFactorBudget.eta one (pw two t))) :=
      QuarticTaylorSplitError.returned_coefficient_error_for S bound t Prf.hyp0.wk Prf.hyp0
    have hnorm := read_rationalLE _ _ e (naturalTerms_sound hp e (holds_two _ _ e hg h))
    have hden := GaussianFactorBudget.power_positive (Γ := ([] : List (Fm PTm n)))
      two t (le_succ_self one)
    rw [read_multiply,read_eta _ _ e hden,eval_pw,eval_two] at hnorm
    have h₁ : termValue (one : PTm n) e = 1 := rfl
    rw [h₁,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_one_div] at hnorm
    have hC : termValue (length C) e = termValue (succ d) e :=
      StandardArithmetic.eval_eq e (GaussianRationalPolynomialDegree.trimmed_length _ _)
    have hD' : [status S bound ≐ one] ⊢[PRAAx] length D ≐ succ d :=
      (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans
        (returned_monic_length S bound t Prf.hyp0)
    have hD := eval_eq_single e h hD'
    have htrim : bufferPolynomial C e = bufferPolynomial S e := by
      apply buffer_eq_of_horner e
      intro u
      exact readGaussian_congr e (GaussianRationalPolynomialDegree.trimmed_evaluation _ _ u hlen)
    have hb := norm_eval_sub_le C D (succ d) e hC hD hr hx
    rw [htrim,norm_sub_rev] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_right hnorm (pow_nonneg (zero_le_one.trans hr) _)).trans
      hpayment)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitCoreReading
