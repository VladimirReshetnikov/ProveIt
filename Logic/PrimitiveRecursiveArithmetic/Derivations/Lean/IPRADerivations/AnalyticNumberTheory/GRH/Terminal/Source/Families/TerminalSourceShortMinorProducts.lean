import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceFibreRowAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraDeterminant

/-!
# The selected source minors of the short-basis product array

Use the original filling, fibre ordinals and prefix selectors to select
each minor. Its entries come from the same coded short-basis row action.
Compute the determinants and their finite product in the same algebra.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortMinorProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraDeterminant (basisDeterminant embeddedMatrix basis_determinant_reads_det)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraProducts (basisProductFold basis_product_fold_reads_prod read_basis_vector_of_value_eq)
open TerminalSignedTableReading (vectorCode vector_entry)
open TerminalSourceDiagram (PrefixDiagram Assignment)
open TerminalSourceDiagramProducts (PrefixFilling)
open TerminalSourceFibreRowAction (sourceRowAction)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

private def selectedRow (A : PrefixDiagram Row Colour n m colour colourAt)
    (F : PrefixFilling A) (j : Fin m) (r : Fin (A.heights j)) : Fin (A.dimensions j) :=
  (A.fibre j).symm (F j r)

private def selectedColumn (A : PrefixDiagram Row Colour n m colour colourAt)
    (j : Fin m) (c : Fin (A.heights j)) : Fin (A.dimensions j) :=
  c.castLE (A.height_le j)

/-- The matrix of the actual computed short-basis entries selected by an
original marked source minor. -/
def shortMinorMatrix (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (T D Y V : PTm 0) (j : Fin m) : PTm 0 :=
  vectorCode fun r : Fin (A.heights j) =>
    vectorCode fun c : Fin (A.heights j) =>
      sourceRowAction A T D Y V j (selectedRow A F j r) (selectedColumn A j c)

private theorem short_minor_matrix_at (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (T D Y V : PTm 0) (j : Fin m) (r c : Fin (A.heights j)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] cell (shortMinorMatrix A F T D Y V j) (num r.val) (num c.val) ≐
      sourceRowAction A T D Y V j (selectedRow A F j r) (selectedColumn A j c) := by
  unfold shortMinorMatrix
  exact (entry_congr (vector_entry _ r) (.eqRefl (num c.val))).eqTrans (vector_entry _ c)

/-- The computed determinant of a selected original minor of the short array. -/
def shortMinor (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (T D U Y V : PTm 0) (j : Fin m) : PTm 0 :=
  basisDeterminant T D U (shortMinorMatrix A F T D Y V j) (num (A.heights j))

private def minorFactor : PTm 2 := entry (var 1) (var 0)

private def minorList (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (T D U Y V : PTm 0) : PTm 0 :=
  vectorCode fun j => shortMinor A F T D U Y V j

/-- The full original product of selected minor codes from the same transformed array. -/
def shortMinorProduct (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (T D U Y V : PTm 0) : PTm 0 :=
  basisProductFold minorFactor T D U (num m) (minorList A F T D U Y V)

/-- The computed selected minor reads as the original determinant at the given
embedded product array. This condition can be discharged with the exact row
action from the source weight matrices and unit sample. -/
theorem read_short_minor {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (T D U Y V : PTm 0) (j : Fin m) (basis : Fin (termValue D Assignment) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D Assignment),
      φ (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) Assignment) * basis l)
    (hU : readBasisVector φ U D Assignment basis = 1)
    (y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → K)
    (hY : ∀ j r c, readBasisVector φ (sourceRowAction A T D Y V j r c) D Assignment basis = y j r c) :
    readBasisVector φ (shortMinor A F T D U Y V j) D Assignment basis =
      (Matrix.of (fun (r c : Fin (A.heights j)) => y j (selectedRow A F j r) (selectedColumn A j c))).det := by
  unfold shortMinor
  rw [basis_determinant_reads_det φ _ _ _ _ _ Assignment basis h hU]
  let C : Matrix (Fin (A.heights j)) (Fin (A.heights j)) K :=
    Matrix.of (fun r c => y j (selectedRow A F j r) (selectedColumn A j c))
  let ix : Fin (termValue (num (A.heights j) : PTm 0) Assignment) ≃ Fin (A.heights j) :=
    finCongr (eval_numeral _ _)
  have eq : embeddedMatrix φ (shortMinorMatrix A F T D Y V j) (num (A.heights j)) D Assignment basis =
      C.submatrix ix ix := by
    ext r c
    let R := ix r
    let C' := ix c
    have hr : R.val = r.val := rfl
    have hc : C'.val = c.val := rfl
    change readBasisVector φ (cell (shortMinorMatrix A F T D Y V j) (num r.val) (num c.val)) D Assignment basis =
      y j (selectedRow A F j R) (selectedColumn A j C')
    rw [← hr, ← hc, read_basis_vector_of_value_eq φ D Assignment basis
      (StandardArithmetic.eval_eq Assignment (short_minor_matrix_at A F T D Y V j R C')), hY]
  rw [eq, Matrix.det_submatrix_equiv_self]

/-- The determinant product is taken over the exact same original column
selectors, with each determinant evaluated at the same transformed array. -/
theorem read_short_minor_product {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (T D U Y V : PTm 0) (basis : Fin (termValue D Assignment) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D Assignment),
      φ (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) Assignment) * basis l)
    (hU : readBasisVector φ U D Assignment basis = 1)
    (y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → K)
    (hY : ∀ j r c, readBasisVector φ (sourceRowAction A T D Y V j r c) D Assignment basis = y j r c) :
    readBasisVector φ (shortMinorProduct A F T D U Y V) D Assignment basis =
      ∏ j : Fin m,
        (Matrix.of (fun (r c : Fin (A.heights j)) => y j (selectedRow A F j r) (selectedColumn A j c))).det := by
  unfold shortMinorProduct
  rw [basis_product_fold_reads_prod φ _ _ _ _ _ _ Assignment basis h hU, eval_numeral, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j _
  have atTerm : ([] : List (Fm PTm 0)) ⊢[PRAAx] inst2 minorFactor (num j.val) (minorList A F T D U Y V) ≐
      shortMinor A F T D U Y V j := by
    unfold minorList
    simpa only [minorFactor, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
      vector_entry (fun i => shortMinor A F T D U Y V i) j
  rw [read_basis_vector_of_value_eq φ D Assignment basis (StandardArithmetic.eval_eq Assignment atTerm),
    read_short_minor φ A F T D U Y V j basis h hU y hY]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortMinorProducts
