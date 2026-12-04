import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingMarkingValidity

/-! # Validate the prefix selectors in the encoded source diagram -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramValidity

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalDiagramRadix (prove_filling_valid_at_numerals)
open TerminalFillingMarkingValidity (holds_bounded_all encoded_marking_valid)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingMinorAction (selectionIn)
open TerminalFillingProductAction (dimension height columnValid fillingValid subst_columnValid)
open TerminalSourceDiagram
  (PrefixDiagram Assignment sourceDiagramCode coded_height_at coded_dimension_at coded_row_prefix_at coded_column_prefix_at)
open TerminalSourceDiagramLayout (sourceColumn sourceCodeLayout)
open TerminalFillingSourceBasis (SourceFilling sourceFamilyCode sourceFillingRows)

open scoped Fm

set_option autoImplicit false

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

private theorem prefix_selection_valid (P h dim : PTm 0) (H N : ℕ)
    (hr : termValue h Assignment = H) (dr : termValue dim Assignment = N) (le : H ≤ N)
    (lookup : ∀ r : Fin H, ([] : List (Fm PTm 0)) ⊢[PRAAx] entry P (num r.val) ≐ num r.val) :
    naturalTerms.Holds (selectionIn P h dim) Assignment := by
  unfold selectionIn
  apply holds_bounded_all
  intro r
  simp only [subst_lt, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  have read : termValue (entry P (num r.val)) Assignment = r.val :=
    (StandardArithmetic.eval_eq Assignment (lookup (r.cast hr))).trans (eval_numeral _ _)
  apply (holds_lt _ _ _).2
  rw [read, dr]
  exact Nat.lt_of_lt_of_le (r.cast hr).isLt le

/-- Both prefix selections are in range in the literal encoded diagram. -/
theorem source_code_valid (A : PrefixDiagram Row Colour n m colour colourAt) :
    naturalTerms.Holds (fillingValid (sourceDiagramCode A) (num m)) Assignment := by
  unfold fillingValid
  apply holds_bounded_all
  intro j
  simp only [subst_columnValid, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
  let a := entry (sourceDiagramCode A) (num j.val)
  let j' := sourceColumn j
  have hr : termValue (height a) Assignment = A.heights j' :=
    (StandardArithmetic.eval_eq Assignment (coded_height_at A j')).trans (eval_numeral _ _)
  have dr : termValue (dimension a) Assignment = A.dimensions j' :=
    (StandardArithmetic.eval_eq Assignment (coded_dimension_at A j')).trans (eval_numeral _ _)
  exact ⟨prefix_selection_valid _ _ _ _ _ hr dr (A.height_le j') (coded_row_prefix_at A j'),
    prefix_selection_valid _ _ _ _ _ hr dr (A.height_le j') (coded_column_prefix_at A j')⟩

/-- The exact source diagram also has a closed object proof of the filling guard. -/
theorem prove_source_code_valid (A : PrefixDiagram Row Colour n m colour colourAt) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] fillingValid (sourceDiagramCode A) (num m) := by
  have h := prove_filling_valid_at_numerals (sourceDiagramCode A) (num m) Assignment (source_code_valid A)
  have id : (fun i : Fin 0 => (num (Assignment i) : PTm 0)) = var := by
    funext i
    exact i.elim0
  simpa only [id, Fm.subst_id] using h

/-- Every supplied finite family of source fillings is a valid marking
of the diagram constructed from the shared array. -/
theorem source_code_marking_valid (A : PrefixDiagram Row Colour n m colour colourAt)
    (count : PTm 0)
    (T : Fin (termValue count Assignment) →
      SourceFilling (sourceDiagramCode A) (num m) Assignment colour (fun j => colourAt (sourceColumn j))) :
    naturalTerms.Holds (markedRowsValid (sourceDiagramCode A)
      (sourceFamilyCode (sourceCodeLayout A) count T) (num m) count) Assignment :=
  encoded_marking_valid (sourceDiagramCode A) (num m) count Assignment
    (fun i => sourceFillingRows (sourceCodeLayout A) (T i))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramValidity
