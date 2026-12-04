import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingReading

/-!
# Validate the compiled marking at its numerical reading
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingValidity

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid)
open TerminalFillingMarkingReading (Filling fillingFamilyCode read_marked_rows_lt)
open TerminalFillingMinorAction (selectionIn subst_selectionIn)
open TerminalFillingProductAction (subst_height subst_dimension)

open scoped Fm

set_option autoImplicit false

variable {k : ℕ}

private theorem holds_inst_numeral (A : Fm PTm (k + 1)) (e : Fin k → ℕ) (i : ℕ) :
    naturalTerms.Holds (A.subst (Syn.inst (num i))) e ↔
      naturalTerms.Holds A (Fin.cases i e) := by
  rw [TermModel.holds_subst]
  have he : (fun j => naturalTerms.eval (Syn.inst (num i) j) e) = Fin.cases i e := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cases_zero, Syn.inst_zero, naturalTerms, eval_numeral]
    · rfl
  rw [he]

/-- Verify a bounded universal formula from its closed numeral instances. -/
theorem holds_bounded_all (a : PTm k) (A : Fm PTm (k + 1)) (e : Fin k → ℕ)
    (h : ∀ i : Fin (termValue a e), naturalTerms.Holds (A.subst (Syn.inst (num i.val))) e) :
    naturalTerms.Holds (.all (lt (var 0) (Syn.shift a) ⟶ A)) e := by
  intro i hi
  have hn : naturalTerms.Holds (lt (num i) a) e := by
    simpa only [subst_lt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      (holds_inst_numeral (lt (var 0) (Syn.shift a)) e i).2 hi
  have ib : i < termValue a e := by
    simpa only [eval_numeral] using (holds_lt _ _ e).1 hn
  exact (holds_inst_numeral A e i).1 (h ⟨i, ib⟩)

/-- Every row choice of the encoded family lies in the fixed diagram's alphabet. -/
theorem encoded_marking_valid (D d count : PTm k) (e : Fin k → ℕ)
    (A : Fin (termValue count e) → Filling D d e) :
    naturalTerms.Holds (markedRowsValid D (fillingFamilyCode D d count e A) d count) e := by
  unfold markedRowsValid
  apply holds_bounded_all
  intro i
  simp only [subst_diagramRowValid, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  unfold diagramRowValid
  apply holds_bounded_all
  intro j
  simp only [subst_selectionIn, subst_entry, subst_height, subst_dimension, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift]
  unfold selectionIn
  apply holds_bounded_all
  intro r
  simp only [subst_lt, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  exact (holds_lt _ _ e).2 (read_marked_rows_lt D d count e A i j r)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingMarkingValidity
