import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorDiskError

/-!
# Disk error of the literal arbitrary nonprincipal split

The actual scheduled exponent table supplies the centered coefficients
and the leading coefficient bound. The common rational split budget
pays the other half of the value error.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentTaylorDiskError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (holds_lt eval_eq_single eval_succ)
open StandardGaussian (readGaussian readGaussian_congr readRational)
open StandardGaussianFiniteFolds (bufferPolynomial read_eq_of_value_eq)
open GaussianGridRootBudget (eval_shifted_eq_eval_centered)
open GaussianTaylorSplitCoreReading (lead_l1_le_of_entry_bound buffer_error)
open PrincipalTaylorDiskError (split_disk_payment_of_lead_bound)
open NonprincipalExponentCoefficient (TableMatches scheduledExponentCoefficientF
  scheduledExponentCoefficient_at scheduledExponentCoefficient_error)
open NonprincipalExponentTaylorTable (scheduledTable scheduled_length scheduled_lookup
  computedApproximant computedApproximant_error)
open NonprincipalExponentTaylorSplit (source source_length read_flag reportPolynomial reportPolynomial_eval)
open QuarticTaylorApproximation (anchor innerRadius magnitude nonprincipal_cauchy_coefficient_norm_le)
open QuarticTaylorBudgets (termCountFor coefficientPrecisionFor read_termCountFor read_coefficientPrecisionFor)
open QuadraticTaylorSplit (horizon splitStage)
open DirichletCharacter
open scoped Fm

variable {n : ℕ}

private theorem source_eval (C q h J k : PTm n) (e : Fin n → ℕ) (x : ℂ) :
    (bufferPolynomial (source C q h J k) e).eval x =
      (computedApproximant C q h J k e).eval (x+(anchor (termValue J e) : ℂ)) := by
  rw [source,scheduledTable,GaussianTaylorRows.bufferPolynomial_eq,read_termCountFor,
    read_coefficientPrecisionFor,computedApproximant,
    eval_shifted_eq_eval_centered _ (anchor (termValue J e) : ℂ),add_sub_cancel_right]

private theorem leading_l1_bound (C q h J K : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ)
    (hs : naturalTerms.Holds (GaussianTaylorSplitCore.status (source C q h J K) (horizon q J K) ≐ one) e) :
    readRational (GaussianRationalL1.qL1 (GaussianTaylorSplitCore.lead (source C q h J K) (horizon q J K))) e ≤
      2*((magnitude (termValue q e) (termValue J e) : ℝ)+1) := by
  let S := source C q h J K
  let B := horizon q J K
  let N := termCountFor q J K
  let s := coefficientPrecisionFor q J K
  apply lead_l1_le_of_entry_bound S B e hs
  intro i hi
  have hlen : termValue N e = termValue (succ B) e := by
    have h₁ := StandardArithmetic.eval_eq e (scheduled_length C q h J K)
    have h₂ := StandardArithmetic.eval_eq e (source_length C q h J K)
    exact h₁.symm.trans h₂
  let j := monus N (succ i)
  have hidx : naturalTerms.Holds (lt i N) e := (holds_lt _ _ e).2 (hi.trans_eq hlen.symm)
  have he := read_eq_of_value_eq e (eval_eq_single e hidx
    (scheduled_lookup C q h J K i Prf.hyp0))
  change readGaussian (entry S i) e =
    readGaussian (NonprincipalExponentCoefficient.scheduledExponentCoefficient C q h J s j) e at he
  have hcoeff := scheduledExponentCoefficient_error C q h J s j e χ hχ hh hc
  rw [readGaussian_congr e (scheduledExponentCoefficient_at C q h J s j),← he] at hcoeff
  have htrue := nonprincipal_cauchy_coefficient_norm_le χ hχ (termValue J e) (termValue j e)
  have herr := hcoeff.trans ((div_le_one (by positivity)).2
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  exact ((norm_le_norm_sub_add _ _).trans (_root_.add_le_add herr htrue)).trans_eq (_root_.add_comm _ _)

private theorem holds_one (u : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (u ≐ one) e ↔ termValue u e = 1 := Iff.rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The product of the translated roots actually returned by the
nonprincipal splitter meets the requested disk precision. -/
theorem reportPolynomial_error (C q h J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ) (hk : 2 ≤ termValue k e)
    {z : ℂ} (hz : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e)) :
    ‖(reportPolynomial C q h J k e).eval z-χ.LFunction z‖ ≤ (1/2 : ℝ)^(termValue k e) := by
  let K := succ k
  let S := source C q h J K
  let B := horizon q J K
  let t := splitStage q J k
  let r : ℝ := (anchor (termValue J e) : ℝ)+1
  have hs := (holds_one (GaussianTaylorSplitCore.status S B) e).2
    (read_flag C q h J k e χ hχ hh hc hk)
  have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ r := hz.trans (by unfold innerRadius r; linarith only)
  have hlength := StandardArithmetic.eval_eq e (source_length (Γ := []) C q h J K)
  have hcount := StandardArithmetic.eval_eq e (scheduled_length (Γ := []) C q h J K)
  have hlen := hlength.symm.trans hcount
  rw [read_termCountFor,show termValue K e = termValue k e+1 from eval_succ k e] at hlen
  have he := buffer_error S B t e (source_length C q h J K) hs hr hx (by positivity)
    (split_disk_payment_of_lead_bound q J k S B e hlen (leading_l1_bound C q h J K e χ hχ hh hc hs))
  rw [source_eval,sub_add_cancel] at he
  have hf := computedApproximant_error C q h J K e χ hχ hh hc hz
  rw [show termValue K e = termValue k e+1 from eval_succ k e] at hf
  rw [reportPolynomial_eval C q h J k e z χ hχ hh hc hk]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add he hf).trans_eq (by rw [pow_succ]; ring))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentTaylorDiskError
