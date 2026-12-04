import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorScheduledTable
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCore
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorReturnedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitSuccessReading

/-!
# The literal rational split of the quadratic coefficient table

The original tagged scan, monic factor descent, dyadic tolerance and
translation by the report anchor act on the actual quadratic buffer.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorCoefficientReading (eval_anchor)
open QuarticTaylorBudgets (termCountFor termCountFor_positive strictBinaryLength)
open QuadraticTaylorScheduledTable (scheduledTable scheduled_length read_scheduled_at_two_margin)
open QuarticTaylorScheduledTable (twoQuery)
open QuarticTaylorDiskProgram (translated translated_length)
open QuarticTaylorReturnedFactors
  (read_product read_translated_entry polynomial_eq_of_nat_evaluation)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open GaussianRationalHorner (evaluate)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open GaussianRationalL1 (qL1)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open StandardGaussian (readGaussian)
open ComplexPhaseReading (read_qmul)
open StandardGaussianFiniteFolds
  (bufferPolynomial read_evaluate read_eq_of_value_eq naturalPoint read_naturalPoint eval_numeral)
open StandardArithmetic (eval_eq_single)
open scoped BigOperators Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (q J k : PTm n) : PTm n := scheduledTable q J k
def horizon (q J k : PTm n) : PTm n := pred (termCountFor q J k)

/-- The same whole outer-disk cap and the same rational-split error cost. -/
def magnitude (q J : PTm n) : PTm n := pw two (num 11)*succ q*pw (succ (anchor J)) two

def diskCost (q J k : PTm n) : PTm n :=
  two*succ (magnitude q J)*pw (succ (anchor J)) (termCountFor q J (succ k))

def splitStage (q J k : PTm n) : PTm n := succ k+strictBinaryLength (diskCost q J k)

def status (q J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedStatus (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def roots (q J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedRoots (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def leading (q J k : PTm n) : PTm n :=
  GaussianTaylorSplitCore.returnedLead (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def reportRoots (q J k : PTm n) : PTm n := translated (roots q J k) (anchor J)

def output (q J k : PTm n) : PTm n :=
  pairT (status q J k) (pairT (leading q J k) (reportRoots q J k))

/-- Tag, original lead, and translated rational roots of the actual buffer. -/
def outputF : PR 3 :=
  PTm.toPR (output (var 0) (var 1) (var 2) : PTm 3)

ipra_subst source [QuadraticTaylorScheduledTable.subst_scheduledTable]
ipra_subst horizon [QuarticTaylorBudgets.subst_termCountFor,PTm.subst_pred]
ipra_subst magnitude [num,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst diskCost [QuarticTaylorCoefficientProgram.subst_anchor,QuarticTaylorBudgets.subst_termCountFor]
ipra_subst splitStage [QuarticTaylorBudgets.subst_strictBinaryLength]
ipra_subst status [GaussianTaylorSplitCore.subst_returnedStatus]
ipra_subst roots [GaussianTaylorSplitCore.subst_returnedRoots]
ipra_subst leading [GaussianTaylorSplitCore.subst_returnedLead]
ipra_subst reportRoots [QuarticTaylorDiskProgram.subst_translated,QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst output

theorem output_at (q J k : PTm n) : Γ ⊢[PRAAx]
    ConciseIPRA.PTm.app outputF ![q,J,k] ≐ output q J k := by
  unfold outputF
  refine (toPR_eq (Γ := Γ) (output (var 0) (var 1) (var 2) : PTm 3) ![q,J,k]).eqTrans ?_
  rw [subst_output]
  simp only [Syn.subst_var]
  exact .eqRefl _

theorem source_length (q J k : PTm n) : Γ ⊢[PRAAx]
    length (source q J k) ≐ succ (horizon q J k) :=
  (scheduled_length q J k).eqTrans (Common.pos_of_one_le (termCountFor_positive q J k))

theorem report_root_count_bound (q J k : PTm n) : Γ ⊢[PRAAx]
    le (length (reportRoots q J k)) (horizon q J (succ k)) :=
  le_congr (translated_length (roots q J k) (anchor J)).eqSymm (.eqRefl _)
    (GaussianTaylorSplitCore.root_count_bound (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The splitter's standard-model degree flag succeeds on the genuine
quadratic table at sufficient scheduled precision. -/
theorem read_flag (q J k : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hk : 2 ≤ termValue k e) :
    termValue (GaussianTaylorSplitCore.status (source q J (succ k)) (horizon q J (succ k))) e = 1 := by
  have hmargin := read_scheduled_at_two_margin q J (succ k) e hq hq₂
    (show 3 ≤ termValue (succ k) e by rw [StandardArithmetic.eval_succ]; omega)
  have hnz : readGaussian (evaluate (scheduledTable q J (succ k)) (twoQuery J)) e ≠ 0 :=
    norm_pos_iff.1 ((show (0 : ℝ) < 1/8 by norm_num).trans_le hmargin)
  exact QuarticTaylorSplitSuccessReading.read_flag_of_nonzero_horner
    (source q J (succ k)) (horizon q J (succ k)) (twoQuery J) e
    (source_length q J (succ k)) hnz

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem read_returned_status (q J k : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hk : 2 ≤ termValue k e) :
    termValue (status q J k) e = 1 := by
  calc
    _ = termValue (GaussianTaylorSplitCore.status (source q J (succ k)) (horizon q J (succ k))) e :=
      StandardArithmetic.eval_eq e
        (GaussianTaylorSplitCore.returned_status (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k))
    _ = _ := read_flag q J k e hq hq₂ hk

/-- The actual restored split has the original scaled coefficient error
whenever the selected polynomial has positive degree. -/
theorem coefficient_error (q J k : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status (source q J (succ k)) (horizon q J (succ k)) ≐ one)
    (hd : Γ ⊢[PRAAx] le one
      (GaussianTaylorSplitCore.degree (source q J (succ k)) (horizon q J (succ k)))) :
    let S := source q J (succ k)
    let B := horizon q J (succ k)
    let t := splitStage q J k
    Γ ⊢[PRAAx] rationalLE
      (coefficientNorm (subCoefficients (GaussianTaylorSplitCore.trim S B)
        (GaussianTaylorSplitCore.returnedPolynomial S B t) (succ (GaussianTaylorSplitCore.degree S B))))
      (multiply (qL1 (GaussianTaylorSplitCore.lead S B)) (GaussianFactorBudget.eta one (pw two t))) :=
  QuarticTaylorSplitError.returned_coefficient_error_for _ _ _ hs hd

/-- The ordinary polynomial formed from the actual translated output roots. -/
noncomputable def reportPolynomial (q J k : PTm n) (e : Fin n → ℕ) : Polynomial ℂ :=
  splitPolynomial (Finset.range (termValue (length (reportRoots q J k)) e))
    (fun i => readGaussian (entry (reportRoots q J k) (num i)) e)
    (readGaussian (leading q J k) e)

private theorem centered_buffer_eq (q J k : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds
      (GaussianTaylorSplitCore.status (source q J (succ k)) (horizon q J (succ k)) ≐ one) e) :
    bufferPolynomial (GaussianTaylorSplitCore.returnedPolynomial
      (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)) e =
      splitPolynomial (Finset.range (termValue (length (roots q J k)) e))
        (fun i => readGaussian (entry (roots q J k) (num i)) e)
        (readGaussian (leading q J k) e) := by
  apply polynomial_eq_of_nat_evaluation
  intro j
  let z : PTm n := naturalPoint (num j)
  have u := eval_eq_single e h
    (GaussianTaylorSplitCore.returned_product_evaluation
      (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k) z Prf.hyp0)
  have hv := read_eq_of_value_eq e u
  rw [read_evaluate,read_qmul,read_product,read_naturalPoint,eval_numeral] at hv
  have hlen := eval_eq_single e h (GaussianTaylorSplitCore.root_count
    (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k) Prf.hyp0)
  unfold roots leading
  rw [eval_splitPolynomial,hlen]
  exact hv

private theorem holds_one (u : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (u ≐ one) e ↔ termValue u e = 1 := Iff.rfl

/-- The translated rational product evaluates as the actual splitter's
centered polynomial at the corresponding original query. -/
theorem reportPolynomial_eval (q J k : PTm n) (e : Fin n → ℕ) (z : ℂ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hk : 2 ≤ termValue k e) :
    (reportPolynomial q J k e).eval z =
      (bufferPolynomial (GaussianTaylorSplitCore.returnedPolynomial
        (source q J (succ k)) (horizon q J (succ k)) (splitStage q J k)) e).eval
          (z-(QuarticTaylorApproximation.anchor (termValue J e) : ℂ)) := by
  rw [reportPolynomial,centered_buffer_eq q J k e ((holds_one _ e).2 (read_flag q J k e hq hq₂ hk)),
    eval_splitPolynomial,eval_splitPolynomial]
  have hlen := StandardArithmetic.eval_eq e (translated_length (roots q J k) (anchor J))
  change termValue (length (reportRoots q J k)) e = _ at hlen
  rw [hlen]
  refine congrArg (fun p : ℂ => readGaussian (leading q J k) e*p) ?_
  refine Finset.prod_congr rfl fun i hi => ?_
  change z-readGaussian (entry (translated (roots q J k) (anchor J)) (num i)) e = _
  rw [read_translated_entry _ _ i e (Finset.mem_range.1 hi),eval_anchor]
  ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorSplit
