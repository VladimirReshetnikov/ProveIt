import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotActionReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotSelection

/-!
# The action and determinant of the selected carrying table

The pivot and every quotient come from the bounded programs on the
same source column. Their natural-model readback uses the supplied
residue tensor and unit.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotColumnReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthQuotientSearch (quotientBound)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthResidueDeterminant (residueMatrix residueDeterminant)
open HeckeColengthPivotMatrix (unitVector rowQuotient sourceColumn source_column_at)
open HeckeColengthPivotMatrixReading (read_pivot_determinant)
open HeckeColengthPivotActionReading (read_pivot_action)
open HeckeColengthPivotSelection (choosePivot choose_pivot_eligible eligible_quotient_at carryColumn)
open StandardArithmetic (eval_eq_single holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {k : ℕ}

private theorem read_chosen_quotient_lt (P C F n : PTm k) (e : Fin k → ℕ)
    (hp : termValue (choosePivot P C F n) e < termValue n e) (i : Fin (termValue n e)) :
    termValue (rowQuotient P C F (choosePivot P C F n) (num i.val)) e < termValue (quotientBound P) e := by
  let p := choosePivot P C F n
  let j : PTm k := num i.val
  let Δ := [lt j n, lt p n]
  have hpH := (holds_lt p n e).2 hp
  have hiH := (holds_lt j n e).2 (by simpa only [j, eval_numeral] using i.isLt)
  have hh := choose_pivot_eligible (Γ := Δ) P C F n Prf.hyp0.wk
  apply (holds_lt _ _ e).1
  exact naturalTerms_sound (eligible_quotient_at (Γ := Δ) P C F n p j hh Prf.hyp0) e
    (by simp [Δ, hpH, hiH])

/-- The carrying matrix selected by the object search clears every
nonpivot entry of the actual source column. -/
theorem read_carry_column_action {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C A a n c : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (unitVector P) (width P) basis = 1)
    (hp : termValue (choosePivot P C (sourceColumn A n c) n) e < termValue n e)
    (i : Fin (termValue n e)) :
    let p := choosePivot P C (sourceColumn A n c) n
    (residueMatrix φ (carryColumn P C A a n c) n (width P) basis).mulVec
      (fun j ↦ readResidueVector φ (cell A (num j.val) c) (width P) basis) i =
      if i.val = termValue p e then φ (termValue a e) * readResidueVector φ (cell A p c) (width P) basis
      else 0 := by
  let F := sourceColumn A n c
  let p := choosePivot P C F n
  have readColumn (j : PTm k) (hj : termValue j e < termValue n e) :
      readResidueVector φ (entry F j) (width P) basis =
        readResidueVector φ (cell A j c) (width P) basis :=
    read_residue_vector_of_value_eq φ _ basis
      (eval_eq_single e ((holds_lt j n e).2 hj) (source_column_at A n c j Prf.hyp0))
  have columns : (fun j : Fin (termValue n e) ↦ readResidueVector φ (entry F (num j.val)) (width P) basis) =
      (fun j ↦ readResidueVector φ (cell A (num j.val) c) (width P) basis) := by
    funext j
    exact readColumn (num j.val) (by simpa only [eval_numeral] using j.isLt)
  dsimp only
  rw [← columns, ← readColumn p hp]
  exact read_pivot_action φ C F a p n hq basis hTable hUnit hp
    (fun j _ ↦ read_chosen_quotient_lt P C F n e hp j) i

/-- The determinant of the same selected carrying matrix reads as the
prescribed scalar. -/
theorem read_carry_column_determinant {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C A a n c : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (unitVector P) (width P) basis = 1)
    (hp : termValue (choosePivot P C (sourceColumn A n c) n) e < termValue n e) :
    readResidueVector φ (residueDeterminant (modulus P) (productTable P C) (width P) (unitVector P)
      (carryColumn P C A a n c) n) (width P) basis = φ (termValue a e) :=
  read_pivot_determinant φ C (sourceColumn A n c) a _ n hq basis hTable hUnit hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthPivotColumnReading
