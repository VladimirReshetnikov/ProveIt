import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorDiskProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianCoefficientError
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSplitPolynomial

/-!
# Reading the actual translated root product

The returned Gaussian-rational root sequence, including repetitions,
represents the reconstructed buffer in the report's original coordinate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorReturnedFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_lt eval_succ eval_monus eval_ap2 eval_eq_single)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (naturalPoint read_naturalPoint read_evaluate bufferPolynomial
  read_eq_of_value_eq eval_numeral read_inst2_congr)
open StandardGaussianCoefficientError (read_qsub)
open ComplexPhaseReading (read_qadd read_qmul read_qone)
open GaussianRationalHorner (evaluate)
open GaussianRationalReconstruction (factors factorsF factorData product factors_zero factors_succ)
open QuarticTaylorDiskProgram (translated translated_length translated_lookup roots reportRoots leading splitStage)
open QuarticTaylorSplitProgram (returnedPolynomial returned_product_evaluation)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open scoped BigOperators Fm

variable {n : ℕ}

theorem polynomial_eq_of_nat_evaluation (P Q : Polynomial ℂ)
    (h : ∀ j : ℕ, P.eval (j : ℂ) = Q.eval (j : ℂ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  rintro _ ⟨j,rfl⟩
  exact h j

/-- Equality of the actual Horner programs transfers to their polynomials
at arbitrary complex arguments. -/
theorem buffer_eq_of_horner {C D : PTm n} (e : Fin n → ℕ)
    (h : ∀ u : PTm n, readGaussian (evaluate C u) e = readGaussian (evaluate D u) e) :
    bufferPolynomial C e = bufferPolynomial D e := by
  apply polynomial_eq_of_nat_evaluation
  intro j
  have hu := h (naturalPoint (num j))
  rw [read_evaluate,read_evaluate,read_naturalPoint,eval_numeral] at hu
  exact hu

private theorem read_factors_prefix (R N y : PTm n) (e : Fin n → ℕ) (m : ℕ) :
    readGaussian (factors R N y (num m)) e =
      ∏ i ∈ Finset.range m, (readGaussian y e-
        readGaussian (entry R (num (termValue N e-(i+1)))) e) := by
  induction m with
  | zero => rw [num,readGaussian_congr e (factors_zero R N y),read_qone,Finset.prod_range_zero]
  | succ m ih =>
      rw [num,readGaussian_congr e (factors_succ R N y (num m)),read_qmul,read_qsub,ih,Finset.prod_range_succ]
      have he : readGaussian (entry R (monus N (succ (num m)))) e =
          readGaussian (entry R (num (termValue N e-(m+1)))) e := by
        have hv : termValue (monus N (succ (num m))) e = termValue (num (termValue N e-(m+1))) e := by
          rw [eval_monus,eval_succ,eval_numeral,eval_numeral]
        simpa only [inst2,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one] using
          read_inst2_congr (entry (var 0 : PTm 2) (var 1)) e rfl hv
      rw [he,_root_.mul_comm]

theorem read_product (R N y : PTm n) (e : Fin n → ℕ) :
    readGaussian (product R N y) e =
      ∏ i ∈ Finset.range (termValue N e), (readGaussian y e-readGaussian (entry R (num i)) e) := by
  let m := termValue N e
  have he : termValue (product R N y) e = termValue (factors R N y (num m)) e := by
    change termValue (ap2 factorsF N (factorData R N y)) e =
      termValue (ap2 factorsF (num m) (factorData R N y)) e
    rw [eval_ap2,eval_ap2,eval_numeral]
  rw [read_eq_of_value_eq e he,read_factors_prefix]
  let f (i : ℕ) := readGaussian y e-readGaussian (entry R (num i)) e
  change (∏ i ∈ Finset.range m, f (m-(i+1))) = ∏ i ∈ Finset.range m, f i
  simpa only [show ∀ i : ℕ, m-1-i = m-(i+1) by omega] using Finset.prod_range_reflect f m

theorem read_translated_entry (R a : PTm n) (i : ℕ) (e : Fin n → ℕ)
    (hi : i < termValue (length R) e) :
    readGaussian (entry (translated R a) (num i)) e =
      readGaussian (entry R (num i)) e+(termValue a e : ℂ) := by
  have hb : naturalTerms.Holds (lt (num i) (length R)) e := (holds_lt _ _ e).2 (by rwa [eval_numeral])
  have he := eval_eq_single e hb (translated_lookup R a (num i) Prf.hyp0)
  rw [read_eq_of_value_eq e he,read_qadd,read_naturalPoint]

/-- The reported split polynomial, with the literally translated roots
and the original returned leading coefficient. -/
noncomputable def reportPolynomial (m J k : PTm n) (e : Fin n → ℕ) : Polynomial ℂ :=
  splitPolynomial (Finset.range (termValue (length (reportRoots m J k)) e))
    (fun i => readGaussian (entry (reportRoots m J k) (num i)) e)
    (readGaussian (leading m J k) e)

private theorem centered_buffer_eq (m J k : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds (QuarticTaylorSplitProgram.status m J (succ k) ≐ one) e) :
    bufferPolynomial (returnedPolynomial m J (succ k) (splitStage m J k)) e =
      splitPolynomial (Finset.range (termValue (length (roots m J k)) e))
        (fun i => readGaussian (entry (roots m J k) (num i)) e)
        (readGaussian (leading m J k) e) := by
  apply polynomial_eq_of_nat_evaluation
  intro j
  let y : PTm n := naturalPoint (num j)
  have hu := eval_eq_single e h
    (returned_product_evaluation m J (succ k) (splitStage m J k) y Prf.hyp0)
  have hread := read_eq_of_value_eq e hu
  rw [read_evaluate,read_qmul,read_product,read_naturalPoint,eval_numeral] at hread
  have hlength := eval_eq_single e h
    (QuarticTaylorSplitProgram.root_count m J (succ k) (splitStage m J k) Prf.hyp0)
  unfold roots leading
  rw [eval_splitPolynomial,hlength]
  exact hread

/-- Translating the actual roots gives the same evaluation at the original
query as the returned buffer at the centered query. -/
theorem reportPolynomial_eval (m J k : PTm n) (e : Fin n → ℕ) (z : ℂ)
    (h : naturalTerms.Holds (QuarticTaylorSplitProgram.status m J (succ k) ≐ one) e) :
    (reportPolynomial m J k e).eval z =
      (bufferPolynomial (returnedPolynomial m J (succ k) (splitStage m J k)) e).eval
        (z-(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)) := by
  rw [reportPolynomial,centered_buffer_eq m J k e h,eval_splitPolynomial,eval_splitPolynomial]
  have hlen := StandardArithmetic.eval_eq e (translated_length (roots m J k)
    (QuarticTaylorCoefficientProgram.anchor J))
  change termValue (length (reportRoots m J k)) e = _ at hlen
  rw [hlen]
  refine congrArg (fun p : ℂ => readGaussian (leading m J k) e*p) ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  change z-readGaussian (entry (translated (roots m J k) (QuarticTaylorCoefficientProgram.anchor J)) (num i)) e = _
  rw [read_translated_entry _ _ i e (Finset.mem_range.1 hi),QuarticTaylorCoefficientReading.eval_anchor]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorReturnedFactors
