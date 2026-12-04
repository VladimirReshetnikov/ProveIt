import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourIntegration
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorDiskError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterLFunctionReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.DirichletRightStripMargin

/-! # The literal retained right-side quotient and its analytic Euler line -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerComparison

open_ipra
open Set MeasureTheory DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_eq holds_le holds_lt eval_mul)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open GeneratedExponentTables (block count)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorSplit (roots leading status reportRoots reportPolynomial)
open NonprincipalExponentTaylorDiskError (reportPolynomial_error)
open OneSidedPerronInversion (eulerPoint eulerPoint_re)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial split_logDeriv)
open QuarticTaylorDiskProgram (translated translated_length)
open QuarticTaylorReturnedFactors (read_translated_entry)
open QuarticTaylorCoefficientReading (eval_anchor)
open RetainedRightContourFoldReading (retainedPoleSum)
open RetainedRightContourPoleQuadrature (poleSum)
open RetainedRightContourIntegration (quotientSample rightIntegral errorNumerators quotient_error)
open QuarticSplitLogDerivative (derivativeCap log_derivative_error_of_nonprincipal_disk_approximation)
open scoped BigOperators Interval Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem translated_split_polynomial (R a b : PTm n) (e : Fin n → ℕ) :
    splitPolynomial (Finset.range (termValue (length (translated R a)) e))
      (fun i => readGaussian (entry (translated R a) (num i)) e) (readGaussian b e) =
    splitPolynomial (Finset.range (termValue (length R) e))
      (fun i => readGaussian (entry R (num i)) e+(termValue a e : ℂ)) (readGaussian b e) := by
  have hl := StandardArithmetic.eval_eq e (translated_length R a)
  rw [splitPolynomial,splitPolynomial,hl]
  apply congrArg (fun f : Polynomial ℂ => Polynomial.C (readGaussian b e)*f)
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [read_translated_entry R a i e (Finset.mem_range.1 hi)]

/-- Interpret the translated report polynomial using its centered root occurrences. -/
theorem reportPolynomial_translated (C q o J k : PTm n) (e : Fin n → ℕ) :
    let R := roots C q o J k
    let a := QuarticTaylorApproximation.anchor (termValue J e)
    reportPolynomial C q o J k e =
      splitPolynomial (Finset.range (termValue (length R) e))
        (fun i => readGaussian (entry R (num i)) e+(a : ℂ)) (readGaussian (leading C q o J k) e) := by
  have hp := translated_split_polynomial (roots C q o J k) (QuarticTaylorCoefficientProgram.anchor J)
    (leading C q o J k) e
  simpa only [reportPolynomial,reportRoots,eval_anchor] using hp

/-- The exact translated root list reads as the logarithmic derivative
of the ordinary report polynomial at each regular right-line point. -/
theorem pole_sum_eq_quotient (q ordinal J k : PTm n) (e : Fin n → ℕ) (t : ℝ)
    (hne : let T := entry (block q) ordinal
      (reportPolynomial (sndT T) q (fstT T) J k e).eval (eulerPoint t) ≠ 0) :
    let T := entry (block q) ordinal
    let P := reportPolynomial (sndT T) q (fstT T) J k e
    retainedPoleSum q ordinal J k e t = P.derivative.eval (eulerPoint t)/P.eval (eulerPoint t) := by
  let T := entry (block q) ordinal
  let P := reportPolynomial (sndT T) q (fstT T) J k e
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
  let l := readGaussian (leading (sndT T) q (fstT T) J k) e
  have hP : P = splitPolynomial ids α l :=
    reportPolynomial_translated (sndT T) q (fstT T) J k e
  have hl : l ≠ 0 := by
    intro hl
    apply hne
    change P.eval _ = 0
    rw [hP,eval_splitPolynomial,hl,MulZeroClass.zero_mul]
  have hr : ∀ i ∈ ids, eulerPoint t ≠ α i := by
    intro i hi he
    apply hne
    change P.eval _ = 0
    rw [hP,eval_splitPolynomial,Finset.prod_eq_zero hi (sub_eq_zero.2 he),MulZeroClass.mul_zero]
  have hid := split_logDeriv ids α l (eulerPoint t) hl hr
  rw [← hP,logDeriv_apply,Polynomial.deriv] at hid
  exact hid.symm

/-- Actual returned roots approximate the matched nonprincipal Euler
logarithmic derivative on the entire right side. The classical right
margin at Re = 2 suffices for the comparison. -/
theorem pole_sum_error (q ordinal J k H : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e) (hH : termValue H e ≤ termValue J e+8)
    (t : ℝ) (ht : |t| ≤ termValue H e) :
    let T := entry (block q) ordinal
    let P := reportPolynomial (sndT T) q (fstT T) J k e
    P.eval (eulerPoint t) ≠ 0 ∧
      ‖retainedPoleSum q ordinal J k e t-
        deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)‖ ≤
      (1024+8*(derivativeCap (termValue q e) (termValue J e) : ℝ))*(1/2 : ℝ)^(termValue k e) := by
  let T := entry (block q) ordinal
  let P := reportPolynomial (sndT T) q (fstT T) J k e
  let ε := (1/2 : ℝ)^(termValue k e)
  have heps : ε ≤ (1/2 : ℝ)/2 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq (by norm_num)
  have hH' : (termValue H e : ℝ) ≤ (termValue J e : ℝ)+8 := by exact_mod_cast hH
  have hz : 2 ≤ (eulerPoint t).re := by rw [eulerPoint_re]
  have hheight : |(eulerPoint t).im| ≤ (termValue J e : ℝ)+8 := by
    rw [OneSidedPerronInversion.eulerPoint_im]
    exact ht.trans hH'
  have hcmp := log_derivative_error_of_nonprincipal_disk_approximation χ hχ (termValue J e) P
    (show (0 : ℝ) < 1/2 by norm_num) heps
    (fun _ hz => reportPolynomial_error (sndT T) q (fstT T) J k e χ hχ hrows.1 hrows.2 hk hz)
    (show (1/32 : ℝ) ≤ (eulerPoint t).re by rw [eulerPoint_re]; norm_num)
    (show (eulerPoint t).re ≤ 4 by rw [eulerPoint_re]; norm_num) hheight
    (DirichletRightStripMargin.half_le_norm_LFunction_of_two_le χ hz)
  have hne : P.eval (eulerPoint t) ≠ 0 := norm_pos_iff.1 ((by norm_num : (0 : ℝ) < (1/2)/2).trans_le hcmp.1)
  refine ⟨hne,?_⟩
  rw [pole_sum_eq_quotient q ordinal J k e t hne]
  exact hcmp.2.trans_eq (by ring)


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerComparison
