import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceBasis

/-!
# Read the finite source layout of the coded diagram

The same global row number is used in every colour-fibre enumeration.
The two projections of the paired label recover the source variable at
every prefix position, including when other labels go unused.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramLayout

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarFields)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open TerminalDiagramRadix (diagramLabelCount)
open TerminalFillingMarkingReading (Columns Height Rows originalLabel)
open TerminalFillingProductAction (dimension height)
open TerminalFillingSourceBasis (SourceLayout)
open TerminalSourceDiagram
  (PrefixDiagram Assignment sourceDiagramCode labelTerm pairLabel source_pair_lt_cap coded_height_at
    coded_dimension_at coded_column_prefix_at coded_label_at)
open StandardArithmetic (eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped Fm

set_option autoImplicit false

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

private theorem eval_inst1_congr (β : PTm 1) (p q : PTm 0)
    (h : termValue p Assignment = termValue q Assignment) :
    termValue (inst1 β p) Assignment = termValue (inst1 β q) Assignment := by
  simp only [inst1, term_subst]
  apply congrArg (termValue β)
  funext j
  have e : j = 0 := Subsingleton.elim _ _
  subst j
  simpa only [Matrix.cons_val_zero] using h

private theorem read_pairLabel (r c : ℕ) :
    termValue (fstT (num (pairLabel r c))) Assignment = r ∧
      termValue (sndT (num (pairLabel r c))) Assignment = c := by
  have paired : termValue (num (pairLabel r c)) Assignment = termValue (labelTerm r c) Assignment :=
    eval_numeral _ _
  constructor
  · have h := eval_inst1_congr (fstT (var 0)) _ _ paired
    have h' : termValue (fstT (num (pairLabel r c))) Assignment =
        termValue (fstT (labelTerm r c)) Assignment := by
      simpa only [inst1, subst_fstT, Syn.subst_var, Matrix.cons_val_zero] using h
    exact h'.trans ((StandardArithmetic.eval_eq Assignment (fst_pair (num r) (num c))).trans
      (eval_numeral r _))
  · have h := eval_inst1_congr (sndT (var 0)) _ _ paired
    have h' : termValue (sndT (num (pairLabel r c))) Assignment =
        termValue (sndT (labelTerm r c)) Assignment := by
      simpa only [inst1, subst_sndT, Syn.subst_var, Matrix.cons_val_zero] using h
    exact h'.trans ((StandardArithmetic.eval_eq Assignment (snd_pair (num r) (num c))).trans
      (eval_numeral c _))

abbrev CodeColumns (m : ℕ) := Columns (num m : PTm 0) Assignment

/-- Relate the diagram's decoded column ordinal to the original one. -/
def sourceColumn (j : CodeColumns m) : Fin m := j.cast (eval_numeral m _)

private theorem read_dimension (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : CodeColumns m) :
    termValue (dimension (entry (sourceDiagramCode A) (num j.val))) Assignment =
      A.dimensions (sourceColumn j) :=
  (StandardArithmetic.eval_eq Assignment (coded_dimension_at A (sourceColumn j))).trans
    (eval_numeral _ _)

private theorem read_height (A : PrefixDiagram Row Colour n m colour colourAt) (j : CodeColumns m) :
    termValue (height (entry (sourceDiagramCode A) (num j.val))) Assignment =
      A.heights (sourceColumn j) :=
  (StandardArithmetic.eval_eq Assignment (coded_height_at A (sourceColumn j))).trans
    (eval_numeral _ _)

private def sourceRows (A : PrefixDiagram Row Colour n m colour colourAt) (j : CodeColumns m) :
    Rows (sourceDiagramCode A) (num m) Assignment j ≃ {a // colour a = colourAt (sourceColumn j)} :=
  (finCongr (read_dimension A j)).trans (A.fibre (sourceColumn j))

private abbrev LabelBound (A : PrefixDiagram Row Colour n m colour colourAt) :=
  termValue (diagramLabelCount (sourceDiagramCode A)) Assignment

private theorem labelBound_pos (A : PrefixDiagram Row Colour n m colour colourAt) : 0 < LabelBound A := by
  simp only [LabelBound, diagramLabelCount, eval_succ, Nat.zero_lt_succ]

private def encodeLabel (A : PrefixDiagram Row Colour n m colour colourAt) (v : Row × ℕ) :
    Fin (LabelBound A) :=
  let label := pairLabel (A.enumeration v.1).val v.2
  if h : label < LabelBound A then ⟨label, h⟩ else ⟨0, labelBound_pos A⟩

private def decodeLabel (A : PrefixDiagram Row Colour n m colour colourAt)
    (v : Fin (LabelBound A)) : Option (Row × ℕ) :=
  let r := termValue (fstT (num v.val)) Assignment
  let c := termValue (sndT (num v.val)) Assignment
  if h : r < n then some (A.enumeration.symm ⟨r, h⟩, c) else none

private theorem decode_encode (A : PrefixDiagram Row Colour n m colour colourAt)
    (v : Row × ℕ) (h : pairLabel (A.enumeration v.1).val v.2 < LabelBound A) :
    decodeLabel A (encodeLabel A v) = some v := by
  rcases v with ⟨r, c⟩
  have read := read_pairLabel (A.enumeration r).val c
  simp only [encodeLabel, dif_pos h, decodeLabel, read.1, read.2,
    dif_pos (A.enumeration r).isLt, Fin.eta, Equiv.symm_apply_apply]

set_option maxHeartbeats 350000 in
private theorem read_source_cell (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : CodeColumns m) (r : Rows (sourceDiagramCode A) (num m) Assignment j)
    (c : Height (sourceDiagramCode A) (num m) Assignment j) :
    originalLabel (sourceDiagramCode A) (num m) Assignment j r c =
      pairLabel (A.enumeration (sourceRows A j r).val).val c.val := by
  let C := entry (sourceDiagramCode A) (num j.val)
  let E := scalarFields (fstT C) 0
  let c' := c.cast (read_height A j)
  let p := c'.castLE (A.height_le (sourceColumn j))
  have q : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      entry (scalarFields (fstT C) 3) (num c.val) ≐ num c.val :=
    coded_column_prefix_at A (sourceColumn j) c'
  have h : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      cell E (num r.val) (entry (scalarFields (fstT C) 3) (num c.val)) ≐ cell E (num r.val) (num c.val) :=
    entry_congr (.eqRefl _) q
  have label := coded_label_at (Γ := []) A (sourceColumn j) (r.cast (read_dimension A j)) p
  exact StandardArithmetic.eval_eq Assignment (h.eqTrans label)

private theorem used_label_lt_bound (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : CodeColumns m) (r : Rows (sourceDiagramCode A) (num m) Assignment j)
    (c : Height (sourceDiagramCode A) (num m) Assignment j) :
    pairLabel (A.enumeration (sourceRows A j r).val).val c.val < LabelBound A :=
  source_pair_lt_cap A (sourceColumn j) (r.cast (read_dimension A j))
    ((c.cast (read_height A j)).castLE (A.height_le (sourceColumn j)))

/-- The literal coded diagram admits the source layout prescribed by the finite array. -/
def sourceCodeLayout (A : PrefixDiagram Row Colour n m colour colourAt) :
    SourceLayout (sourceDiagramCode A) (num m) Assignment colour (fun j => colourAt (sourceColumn j)) where
  rows := sourceRows A
  encode := encodeLabel A
  decode := decodeLabel A
  cell j r c := by
    rw [read_source_cell A j r c]
    simp only [encodeLabel, dif_pos (used_label_lt_bound A j r c)]
  faithful j r c := decode_encode A ((sourceRows A j r).val, c.val) (used_label_lt_bound A j r c)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramLayout
