import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading

/-!
# Encode the source diagram with shared paired labels

Each column takes its rows from one colour fibre. Its matrix labels
pair a global source row number with the column number in the common
variable array. Both selections use the initial ordinal positions.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagram

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarData scalarFields scalar_fields_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open TerminalDiagramRadix (diagramLabelCount entry_le_code first_projection_le)
open TerminalFillingProductAction (columnData dimension height fillingValid)
open TerminalSignedTableReading (vectorCode vector_entry)
open StandardArithmetic (holds_lt)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 220000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {Γ : List (Fm PTm 0)}

/-- A finite presentation of the shared source variable array and its column prefixes. -/
structure PrefixDiagram (Row Colour : Type) (n m : ℕ)
    (colour : Row → Colour) (colourAt : Fin m → Colour) where
  enumeration : Row ≃ Fin n
  dimensions : Fin m → ℕ
  heights : Fin m → ℕ
  fibre (j : Fin m) : Fin (dimensions j) ≃ {a // colour a = colourAt j}
  height_le (j : Fin m) : heights j ≤ dimensions j

abbrev Assignment : Fin 0 → ℕ := Fin.elim0

private def prefixOrdinals (h : ℕ) : PTm 0 := vectorCode fun i : Fin h => num i.val

/-- The literal pair term used for every variable label of the shared array. -/
def labelTerm (r c : ℕ) : PTm 0 := pairT (num r) (num c)

private def labelMatrix (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) : PTm 0 :=
  vectorCode fun r : Fin (A.dimensions j) =>
    vectorCode fun c : Fin (A.dimensions j) =>
      labelTerm (A.enumeration (A.fibre j r).val).val c.val

private def codedFactor (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) : PTm 0 :=
  columnData (labelMatrix A j) zero (prefixOrdinals (A.heights j)) (prefixOrdinals (A.heights j))
    (num (A.dimensions j)) (num (A.heights j))

/-- The actual list of diagram columns consumed by the filling compiler. -/
def sourceDiagramCode (A : PrefixDiagram Row Colour n m colour colourAt) : PTm 0 :=
  vectorCode (codedFactor A)

private theorem column_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    Γ ⊢[PRAAx] entry (sourceDiagramCode A) (num j.val) ≐ codedFactor A j :=
  vector_entry _ j

private theorem shape_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    Γ ⊢[PRAAx] sndT (entry (sourceDiagramCode A) (num j.val)) ≐
      pairT (num (A.dimensions j)) (num (A.heights j)) :=
  (congrSnd (column_at A j)).eqTrans (by unfold codedFactor columnData; exact snd_pair _ _)

/-- The literal object readback of the colour fibre size. -/
theorem coded_dimension_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    Γ ⊢[PRAAx] dimension (entry (sourceDiagramCode A) (num j.val)) ≐ num (A.dimensions j) :=
  (shape_at A j).fstE

/-- The literal object readback of the requested prefix length. -/
theorem coded_height_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    Γ ⊢[PRAAx] height (entry (sourceDiagramCode A) (num j.val)) ≐ num (A.heights j) :=
  (shape_at A j).sndE

private theorem scalar_data_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m) :
    Γ ⊢[PRAAx] fstT (entry (sourceDiagramCode A) (num j.val)) ≐
      scalarData (labelMatrix A j) zero (prefixOrdinals (A.heights j)) (prefixOrdinals (A.heights j)) :=
  (congrFst (column_at A j)).eqTrans (by unfold codedFactor columnData; exact fst_pair _ _)

private theorem scalar_field_at (A : PrefixDiagram Row Colour n m colour colourAt) (j : Fin m)
    (i : Fin 4) :
    Γ ⊢[PRAAx] scalarFields (fstT (entry (sourceDiagramCode A) (num j.val))) i ≐
      (![labelMatrix A j, zero, prefixOrdinals (A.heights j), prefixOrdinals (A.heights j)] : Fin 4 → PTm 0) i := by
  refine Prf.eqTrans ?_ (scalar_fields_at _ _ _ _ i)
  ipra_congr (scalarFields (var 0) i : PTm 1) with [scalar_data_at A j]

/-- Each selected row is the corresponding prefix ordinal. -/
theorem coded_row_prefix_at (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : Fin m) (r : Fin (A.heights j)) :
    Γ ⊢[PRAAx] entry (scalarFields (fstT (entry (sourceDiagramCode A) (num j.val))) 2)
      (num r.val) ≐ num r.val :=
  (entry_congr (scalar_field_at A j 2) (.eqRefl _)).eqTrans (vector_entry _ r)

/-- Each selected column is the corresponding prefix ordinal. -/
theorem coded_column_prefix_at (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : Fin m) (c : Fin (A.heights j)) :
    Γ ⊢[PRAAx] entry (scalarFields (fstT (entry (sourceDiagramCode A) (num j.val))) 3)
      (num c.val) ≐ num c.val :=
  (entry_congr (scalar_field_at A j 3) (.eqRefl _)).eqTrans (vector_entry _ c)

/-- Reading a matrix cell returns the global source row number paired with its column number. -/
theorem coded_label_at (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : Fin m) (r c : Fin (A.dimensions j)) :
    Γ ⊢[PRAAx] cell (scalarFields (fstT (entry (sourceDiagramCode A) (num j.val))) 0)
      (num r.val) (num c.val) ≐ labelTerm (A.enumeration (A.fibre j r).val).val c.val := by
  have matrixEq := scalar_field_at (Γ := Γ) A j 0
  have cellEq := entry_congr (entry_congr matrixEq (.eqRefl (num r.val))) (.eqRefl (num c.val))
  exact cellEq.eqTrans ((entry_congr (vector_entry _ r) (.eqRefl _)).eqTrans (vector_entry _ c))

private theorem raw_label_lt_cap (D j r c : PTm 0) :
    Γ ⊢[PRAAx] lt (cell (scalarFields (fstT (entry D j)) 0) r c) (diagramLabelCount D) := by
  let C := entry D j
  let E := scalarFields (fstT C) 0
  have bound : Γ ⊢[PRAAx] le E D := by
    change Γ ⊢[PRAAx] le (fstT (fstT C)) D
    exact le_trans (first_projection_le _) (le_trans (first_projection_le _) (entry_le_code D j))
  exact Order.lt_succ_of_le
    (le_trans (entry_le_code (entry E r) c) (le_trans (entry_le_code E r) bound))

def pairLabel (r c : ℕ) : ℕ := termValue (labelTerm r c) Assignment

theorem source_pair_lt_cap (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : Fin m) (r c : Fin (A.dimensions j)) :
    pairLabel (A.enumeration (A.fibre j r).val).val c.val <
      termValue (diagramLabelCount (sourceDiagramCode A)) Assignment := by
  have h := naturalTerms_sound (raw_label_lt_cap (Γ := []) (sourceDiagramCode A) (num j.val)
    (num r.val) (num c.val)) Assignment (by simp)
  have less := (holds_lt _ _ Assignment).1 h
  rw [StandardArithmetic.eval_eq Assignment (coded_label_at A j r c)] at less
  exact less

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagram
