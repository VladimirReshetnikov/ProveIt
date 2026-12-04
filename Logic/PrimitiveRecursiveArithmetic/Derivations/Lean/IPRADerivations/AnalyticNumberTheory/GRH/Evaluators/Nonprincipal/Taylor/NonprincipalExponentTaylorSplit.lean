import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Taylor.NonprincipalExponentTaylorTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCoreReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitSuccessReading

/-!
# The literal rational split of the nonprincipal exponent coefficient table

The original tagged scan, monic factor descent, dyadic tolerance and
translation by the report anchor act on the actual exponent-based buffer.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentTaylorSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorCoefficientReading (eval_anchor)
open QuarticTaylorBudgets (termCountFor_positive)
open QuadraticTaylorSplit (horizon splitStage)
open NonprincipalExponentTaylorTable (scheduledTable scheduled_length read_scheduled computedApproximant_error)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalApproximantDiskBounds (norm_at_two)
open QuarticTaylorApproximation (mem_inner_disk_of_rectangle)
open QuarticTaylorScheduledTable (read_twoQuery)
open DirichletCharacter
open QuarticTaylorScheduledTable (twoQuery)
open QuarticTaylorDiskProgram (translated translated_length)
open OneSidedSplitPolynomial (splitPolynomial)
open GaussianRationalHorner (evaluate)
open StandardGaussian (readGaussian)
open GaussianTaylorSplitCoreReading (translated_buffer_eval)
open scoped BigOperators Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (C q h J k : PTm n) : PTm n := scheduledTable C q h J k

def status (C q h J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedStatus (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def roots (C q h J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedRoots (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def leading (C q h J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedLead (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def reportRoots (C q h J k : PTm n) : PTm n := translated (roots C q h J k) (anchor J)

def output (C q h J k : PTm n) : PTm n :=
  pairT (status C q h J k) (pairT (leading C q h J k) (reportRoots C q h J k))

/-- Tag, original lead, and translated rational roots of the actual buffer. -/
def outputF : PR 5 :=
  PTm.toPR (output (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)

ipra_subst source [NonprincipalExponentTaylorTable.scheduledTable,NonprincipalExponentTaylorTable.pack,
  GaussianTaylorRows.subst_table,QuarticTaylorBudgets.subst_termCountFor,
  QuarticTaylorBudgets.subst_coefficientPrecisionFor]
ipra_subst status [GaussianTaylorSplitCore.subst_returnedStatus, QuadraticTaylorSplit.subst_horizon,
  QuadraticTaylorSplit.subst_splitStage]
ipra_subst roots [GaussianTaylorSplitCore.subst_returnedRoots, QuadraticTaylorSplit.subst_horizon,
  QuadraticTaylorSplit.subst_splitStage]
ipra_subst leading [GaussianTaylorSplitCore.subst_returnedLead, QuadraticTaylorSplit.subst_horizon,
  QuadraticTaylorSplit.subst_splitStage]
ipra_subst reportRoots [QuarticTaylorDiskProgram.subst_translated,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst output

theorem output_at (C q h J k : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app outputF ![C,q,h,J,k] ≐ output C q h J k := by
  unfold outputF
  refine (toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) ![C,q,h,J,k]).eqTrans ?_
  rw [subst_output]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem source_length (C q h J k : PTm n) : Γ ⊢[PRAAx]
    length (source C q h J k) ≐ succ (horizon q J k) :=
  (scheduled_length C q h J k).eqTrans (Common.pos_of_one_le (termCountFor_positive q J k))

theorem report_root_count_bound (C q h J k : PTm n) : Γ ⊢[PRAAx]
    le (length (reportRoots C q h J k)) (horizon q J (succ k)) :=
  le_congr (translated_length (roots C q h J k) (anchor J)).eqSymm (.eqRefl _)
    (GaussianTaylorSplitCore.root_count_bound (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k))

/-- The explicit scheduled degree also bounds the number of returned occurrences. -/
theorem read_report_root_count_bound (C q h J k : PTm n) (e : Fin n → ℕ) :
    termValue (length (reportRoots C q h J k)) e <
      QuarticTaylorApproximation.terms (termValue q e) (termValue J e) (termValue k e+1) := by
  have hcount := (StandardArithmetic.holds_le _ _ e).1
    (naturalTerms_sound (report_root_count_bound (Γ := []) C q h J k) e (by simp))
  have hs := StandardArithmetic.eval_eq e (source_length (Γ := []) C q h J (succ k))
  have ht := StandardArithmetic.eval_eq e (scheduled_length (Γ := []) C q h J (succ k))
  have he : termValue (succ (horizon q J (succ k))) e =
      QuarticTaylorApproximation.terms (termValue q e) (termValue J e) (termValue k e+1) := by
    have hc := hs.symm.trans ht
    rwa [QuarticTaylorBudgets.read_termCountFor, StandardArithmetic.eval_succ] at hc
  rw [← he,StandardArithmetic.eval_succ]
  exact Nat.lt_succ_of_le hcount

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The splitter's standard-model degree flag succeeds on the genuine
nonprincipal table at sufficient scheduled precision. -/
theorem read_flag (C q h J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ) (hk : 2 ≤ termValue k e) :
    termValue (GaussianTaylorSplitCore.status (source C q h J (succ k)) (horizon q J (succ k))) e = 1 := by
  let K := succ k
  have hK : 3 ≤ termValue K e := by dsimp only [K]; rw [StandardArithmetic.eval_succ]; omega
  have hsmall : (1/2 : ℝ)^(termValue K e) ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hK).trans_eq (by norm_num)
  have hz : ‖(2 : ℂ)-(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)‖ ≤
      QuarticTaylorApproximation.innerRadius (termValue J e) :=
    mem_inner_disk_of_rectangle _ (by norm_num) (by norm_num) (by simp [abs_zero]; positivity)
  have herr := (computedApproximant_error C q h J K e χ hχ hh hc hz).trans hsmall
  have h₂ := norm_at_two χ hχ (z := 2) (by norm_num)
  have hmargin : (1/8 : ℝ) ≤ ‖readGaussian (evaluate (scheduledTable C q h J K) (twoQuery J)) e‖ := by
    rw [read_scheduled,read_twoQuery,sub_add_cancel]
    have hnorm := norm_sub_norm_le (χ.LFunction 2)
      ((NonprincipalExponentTaylorTable.computedApproximant C q h J K e).eval 2)
    rw [norm_sub_rev] at hnorm
    linarith only [herr,h₂,hnorm]
  have hnz : readGaussian (evaluate (scheduledTable C q h J (succ k)) (twoQuery J)) e ≠ 0 :=
    norm_pos_iff.1 ((show (0 : ℝ) < 1/8 by norm_num).trans_le hmargin)
  exact QuarticTaylorSplitSuccessReading.read_flag_of_nonzero_horner
    (source C q h J (succ k)) (horizon q J (succ k)) (twoQuery J) e
    (source_length C q h J (succ k)) hnz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem read_returned_status (C q h J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ) (hk : 2 ≤ termValue k e) :
    termValue (status C q h J k) e = 1 := by
  calc
    _ = termValue (GaussianTaylorSplitCore.status (source C q h J (succ k)) (horizon q J (succ k))) e :=
      StandardArithmetic.eval_eq e
        (GaussianTaylorSplitCore.returned_status (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k))
    _ = _ := read_flag C q h J k e χ hχ hh hc hk

/-- The tagged PR5 output takes the success branch under the same inputs. -/
theorem read_output_status (C q h J k : PTm n) (e : Fin n → ℕ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ) (hk : 2 ≤ termValue k e) :
    termValue (fstT (ConciseIPRA.PTm.app outputF ![C,q,h,J,k])) e = 1 := by
  have houtput : ([] : List (Fm PTm n)) ⊢[PRAAx]
      fstT (ConciseIPRA.PTm.app outputF ![C,q,h,J,k]) ≐ status C q h J k :=
    (congrFst (output_at C q h J k)).eqTrans (fst_pair _ _)
  rw [StandardArithmetic.eval_eq e houtput]
  exact read_returned_status C q h J k e χ hχ hh hc hk

/-- The ordinary polynomial formed from the actual translated output roots. -/
noncomputable def reportPolynomial (C q h J k : PTm n) (e : Fin n → ℕ) : Polynomial ℂ :=
  splitPolynomial (Finset.range (termValue (length (reportRoots C q h J k)) e))
    (fun i => readGaussian (entry (reportRoots C q h J k) (num i)) e)
    (readGaussian (leading C q h J k) e)

private theorem holds_one (u : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (u ≐ one) e ↔ termValue u e = 1 := Iff.rfl

/-- The translated rational product evaluates as the actual splitter's
centered polynomial at the corresponding original query. -/
theorem reportPolynomial_eval (C q h J k : PTm n) (e : Fin n → ℕ) (z : ℂ)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hh : 0 < termValue h e) (hc : TableMatches C q h e χ) (hk : 2 ≤ termValue k e) :
    (reportPolynomial C q h J k e).eval z =
      (StandardGaussianFiniteFolds.bufferPolynomial (GaussianTaylorSplitCore.returnedPolynomial
        (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k)) e).eval
          (z-(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)) := by
  have hstatus := (holds_one _ e).2 (read_flag C q h J k e χ hχ hh hc hk)
  have h := translated_buffer_eval (source C q h J (succ k)) (horizon q J (succ k)) (splitStage q J k)
    (anchor J) e hstatus z
  rw [eval_anchor] at h
  exact h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalExponentTaylorSplit
