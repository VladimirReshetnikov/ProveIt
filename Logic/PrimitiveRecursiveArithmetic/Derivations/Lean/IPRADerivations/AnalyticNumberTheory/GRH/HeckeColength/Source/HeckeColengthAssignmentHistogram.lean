import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthPackedMinor
import IPRADerivations.Foundations.BoundedSyntax

/-!
# The row histogram of a coded symmetric-power assignment

Each digit chooses the output row of one ordered linear factor.
Check the actual occurrence count at each requested exponent
coordinate before retaining an assignment.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAssignmentHistogram

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound term_subst)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations
open BoundedSyntax (BFm formula formula_subst bit bit_subst bounded_reflection)
open HeckeColengthPackedMinor (read_digit)
open StandardArithmetic (eval_sumF eval_inst2 eval_var eval_shift holds_lt)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardEuclideanReading (eval_eqb)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 280000

variable {k : ℕ} {Γ : List (Fm PTm k)}

def assignmentHistogramData (d W r : PTm k) : PTm k := pairT d (pairT W r)

ipra_subst assignmentHistogramData [subst_pairT]

private def rowBit (d W r i : PTm k) : PTm k := eqb (digit d W i) r

ipra_subst rowBit [subst_digit]

def assignmentHistogramBody : PTm 2 :=
  rowBit (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Count the factors whose assigned output row is `r`. -/
def assignmentCount (d N W r : PTm k) : PTm k :=
  ap2 (sumF assignmentHistogramBody) N (assignmentHistogramData d W r)

ipra_subst assignmentCount [subst_ap2, subst_assignmentHistogramData]

theorem assignment_histogram_body_at (d W r i : PTm k) :
    Γ ⊢[PRAAx] inst2 assignmentHistogramBody i (assignmentHistogramData d W r) ≐ eqb (digit d W i) r := by
  simp only [assignmentHistogramBody, assignmentHistogramData, inst2, subst_rowBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have wr := snd_pair (Γ := Γ) d (pairT W r)
  change Γ ⊢[PRAAx] _ ≐ rowBit d W r i
  ipra_congr (rowBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair d (pairT W r), (congrFst wr).eqTrans (fst_pair W r),
      (congrSnd wr).eqTrans (snd_pair W r), .eqRefl i]

/-- The literal coded sum is the occurrence count at that output row. -/
theorem eval_assignment_count (d N W r : PTm k) (e : Fin k → ℕ) (hd : 0 < termValue d e) :
    termValue (assignmentCount d N W r) e =
      ∑ i : Fin (termValue N e),
        if (termValue W e / (termValue d e)^i.val) % termValue d e = termValue r e then 1 else 0 := by
  unfold assignmentCount
  rw [eval_sumF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← eval_numeral i.val e, ← eval_inst2,
    StandardArithmetic.eval_eq e (assignment_histogram_body_at d W r (num i.val))]
  rw [eval_eqb, read_digit _ _ _ e hd, eval_numeral]

private def assignmentSyntax (d N W A : PTm k) : BFm k :=
  .all d (.eq (assignmentCount (Syn.shift d) (Syn.shift N) (Syn.shift W) (var 0))
    (entry (Syn.shift A) (var 0)))

private theorem subst_assignmentSyntax {m : ℕ} (σ : Fin k → PTm m) (d N W A : PTm k) :
    (assignmentSyntax d N W A).subst σ =
      assignmentSyntax (Syn.subst σ d) (Syn.subst σ N) (Syn.subst σ W) (Syn.subst σ A) := by
  simp only [assignmentSyntax, BFm.subst, subst_assignmentCount, subst_entry, Syn.subst_var, Syn.up_zero,
    BoundedFormulas.subst_up_shift']

/-- The original monomial requires exactly these counts in its rows. -/
def assignmentValid (d N W A : PTm k) : Fm PTm k := formula (assignmentSyntax d N W A)

private def checker : BFm 4 := assignmentSyntax (var 0) (var 1) (var 2) (var 3)

/-- The actual compiled test for the row exponent buffer `A`. -/
def assignmentBit (d N W A : PTm k) : PTm k := bit checker ![d,N,W,A]

ipra_subst assignmentBit [bit_subst]

theorem assignment_reflect (d N W A : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (assignmentBit d N W A ≐ one) (assignmentValid d N W A) := by
  have aArg : (![d,N,W,A] : Fin 4 → PTm k) 3 = A := rfl
  simpa only [assignmentBit, assignmentValid, checker, ← formula_subst, subst_assignmentSyntax,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, aArg] using
    bounded_reflection checker ![d,N,W,A]

/-- A retained assignment has the original exponent count at any
specified live row in iPRA. -/
theorem assignment_count_at (d N W A r : PTm k) (hr : Γ ⊢[PRAAx] lt r d)
    (h : Γ ⊢[PRAAx] assignmentBit d N W A ≐ one) :
    Γ ⊢[PRAAx] assignmentCount d N W r ≐ entry A r := by
  have all := (assignment_reflect d N W A).iffMp h
  have rule : Γ ⊢[PRAAx] lt r d ⟶ assignmentCount d N W r ≐ entry A r := by
    ipra_simpa_inst [assignmentValid, assignmentSyntax, formula, Fm.subst_imp, Fm.subst_eq,
      subst_lt, subst_assignmentCount, subst_entry] using Prf.allE r all
  exact rule.impE hr

private theorem eval_shifted_assignment_count (d N W : PTm k) (e : Fin k → ℕ) (r : ℕ) :
    termValue (assignmentCount d N W (num r)) e =
      termValue (assignmentCount (Syn.shift d) (Syn.shift N) (Syn.shift W) (var 0)) (Fin.cases r e) := by
  have h := term_subst (assignmentCount (Syn.shift d) (Syn.shift N) (Syn.shift W) (var 0))
    (Syn.inst (num r)) e
  have val : (fun i => termValue (Syn.inst (num r : PTm k) i) e) = Fin.cases r e := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp only [Syn.inst_zero, Fin.cases_zero, eval_numeral]
    · rfl
  simpa only [val, subst_assignmentCount, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h

/-- The actual bit passes exactly when every decoded row count
equals the corresponding supplied exponent. -/
theorem eval_assignment_bit_iff (d N W A : PTm k) (e : Fin k → ℕ) :
    termValue (assignmentBit d N W A) e = 1 ↔
      ∀ r : Fin (termValue d e),
        termValue (assignmentCount d N W (num r.val)) e = termValue (entry A (num r.val)) e := by
  have h := naturalTerms_sound (assignment_reflect (Γ := []) d N W A) e (by simp)
  have sem : termValue (assignmentBit d N W A) e = termValue one e ↔
      naturalTerms.Holds (assignmentValid d N W A) e := ⟨h.1, h.2⟩
  rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at sem
  refine sem.trans ?_
  change (∀ r : ℕ, naturalTerms.Holds (lt (var 0) (Syn.shift d)) (Fin.cases r e) →
    termValue (assignmentCount (Syn.shift d) (Syn.shift N) (Syn.shift W) (var 0)) (Fin.cases r e) =
      termValue (entry (Syn.shift A) (var 0)) (Fin.cases r e)) ↔ _
  simp only [holds_lt, eval_var, Fin.cases_zero, eval_shift, ← eval_shifted_assignment_count,
    eval_entry, eval_numeral]
  exact ⟨fun h r => h r.val r.isLt, fun h r hr => h ⟨r,hr⟩⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAssignmentHistogram
