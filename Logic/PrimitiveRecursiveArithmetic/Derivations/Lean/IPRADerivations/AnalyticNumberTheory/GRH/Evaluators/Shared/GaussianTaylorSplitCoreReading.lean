import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCore
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorReturnedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianCoefficientError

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

/-- The original leading entry has its source value after trimming and recoding. -/
theorem lead_l1_le_of_entry_bound (S bound : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds (status S bound ≐ one) e) {M : ℝ}
    (hentry : ∀ i : PTm n, termValue i e < termValue (succ bound) e →
      ‖StandardGaussian.readGaussian (LeanProofs.IPRA.Foundations.MasterCertificate.entry S i) e‖ ≤ M) :
    readRational (GaussianRationalL1.qL1 (lead S bound)) e ≤ 2*M := by
  let i := GaussianRationalPolynomialDegree.first S bound
  have hin := naturalTerms_sound (GaussianRationalPolynomialDegree.found_of_flag_one S bound
    (Γ := [status S bound ≐ one]) Prf.hyp0) e (by simpa using h)
  have hi := (StandardArithmetic.holds_lt _ _ e).1 hin
  have hre := eval_eq_single e h (GaussianRationalPolynomialDegree.trimmed_head S bound
    (Γ := [status S bound ≐ one]) Prf.hyp0)
  change termValue (lead S bound) e = termValue (GaussianTranslatedNonconstant.recode
    (LeanProofs.IPRA.Foundations.MasterCertificate.entry S i)) e at hre
  rw [StandardGaussianCoefficientError.read_qL1,read_eq_of_value_eq e hre,
    GaussianTranslatedNonconstant.recode,ComplexPhaseReading.read_qadd,
    StandardGaussianFiniteFolds.read_qzero,_root_.zero_add]
  exact (_root_.add_le_add ((Complex.abs_re_le_norm _).trans (hentry i hi))
    ((Complex.abs_im_le_norm _).trans (hentry i hi))).trans_eq (by ring)

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open QuarticTaylorReturnedFactors (read_product read_translated_entry polynomial_eq_of_nat_evaluation)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (read_evaluate naturalPoint read_naturalPoint eval_numeral)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open QuarticTaylorDiskProgram (translated translated_length)
open scoped BigOperators

private theorem centered_buffer_eq (S bound t : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds (status S bound ≐ one) e) :
    bufferPolynomial (returnedPolynomial S bound t) e =
      splitPolynomial (Finset.range (termValue (length (returnedRoots S bound t)) e))
        (fun i => readGaussian (entry (returnedRoots S bound t) (num i)) e)
        (readGaussian (returnedLead S bound t) e) := by
  apply polynomial_eq_of_nat_evaluation
  intro j
  let z : PTm n := naturalPoint (num j)
  have u := eval_eq_single e h (returned_product_evaluation S bound t z Prf.hyp0)
  have hv := read_eq_of_value_eq e u
  rw [read_evaluate,ComplexPhaseReading.read_qmul,read_product,read_naturalPoint,eval_numeral] at hv
  have hlen := eval_eq_single e h (root_count S bound t Prf.hyp0)
  rw [eval_splitPolynomial,hlen]
  exact hv

/-- The translated returned roots evaluate at the corresponding original
query exactly as the centered split polynomial. -/
theorem translated_buffer_eval (S bound t a : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds (status S bound ≐ one) e) (z : ℂ) :
    let R := translated (returnedRoots S bound t) a
    (splitPolynomial (Finset.range (termValue (length R) e))
      (fun i => readGaussian (entry R (num i)) e) (readGaussian (returnedLead S bound t) e)).eval z =
      (bufferPolynomial (returnedPolynomial S bound t) e).eval (z-(termValue a e : ℂ)) := by
  dsimp only
  rw [centered_buffer_eq S bound t e h,eval_splitPolynomial,eval_splitPolynomial,
    StandardArithmetic.eval_eq e (translated_length (returnedRoots S bound t) a)]
  refine congrArg (fun p : ℂ => readGaussian (returnedLead S bound t) e*p) ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [read_translated_entry _ _ i e (Finset.mem_range.1 hi)]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitCoreReading
