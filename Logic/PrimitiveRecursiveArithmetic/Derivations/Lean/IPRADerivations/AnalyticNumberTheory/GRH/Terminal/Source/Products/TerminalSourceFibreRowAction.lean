import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraRowAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramPairedRows

/-!
# The finite short-basis row action on the original paired labels

The source diagram stores one global row word for each local fibre. Gather
the coefficient vectors of the sample at the labels of a fixed column and
apply the local short-basis row. The standard reading uses the very row and
column labels from the original coded diagram.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFibreRowAction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open StandardGaussian (readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraRowAction (basisDotVector basis_dot_reads_sum_mul)
open TerminalSourceDiagram (PrefixDiagram Assignment labelTerm sourceDiagramCode coded_label_at)
open TerminalSourceDiagramPairedRows (sourceFibreRows source_fibre_row_at)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def sampleCell (V U c i : PTm k) : PTm k := entry V (pairT (entry U i) c)
ipra_subst sampleCell [subst_entry, subst_pairT]

private def sampleData (V U c : PTm k) : PTm k := pairT V (pairT U c)
ipra_subst sampleData [subst_pairT]

private def sampleBody : PTm 2 :=
  sampleCell (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Gather one sample column in the original local fibre order. Each entry in
the shared table is itself a vector of finite-algebra coefficients. -/
def fibreSample (V U c N : PTm k) : PTm k := sequence sampleBody N (sampleData V U c)
ipra_subst fibreSample [subst_sequence, subst_sampleData]

theorem fibre_sample_length (V U c N : PTm k) : Γ ⊢[PRAAx] length (fibreSample V U c N) ≐ N :=
  sequence_length _ _ _

/-- Open-index reading from the shared paired-label source table. -/
theorem fibre_sample_at (V U c N i : PTm k) (h : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (fibreSample V U c N) i ≐ entry V (pairT (entry U i) c) := by
  refine (sequence_decode sampleBody h).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 sampleBody i (sampleData V U c) ≐ sampleCell V U c i
  simp only [sampleBody, sampleData, inst2, subst_sampleCell, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) V (pairT U c)
  ipra_congr (sampleCell (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair V (pairT U c), (congrFst tail).eqTrans (fst_pair U c),
      (congrSnd tail).eqTrans (snd_pair U c), .eqRefl i]

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

/-- The literal gather at an original fibre ordinal reads the corresponding
diagram entry, with its fixed global row code and the original column code. -/
theorem source_fibre_sample_at (A : PrefixDiagram Row Colour n m colour colourAt)
    (V : PTm 0) (j : Fin m) (a c : Fin (A.dimensions j)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      entry (fibreSample V (entry (sourceFibreRows A) (num j.val)) (num c.val) (num (A.dimensions j)))
        (num a.val) ≐ entry V
        (cell (LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums.scalarFields
          (fstT (entry (sourceDiagramCode A) (num j.val))) 0) (num a.val) (num c.val)) := by
  refine (fibre_sample_at _ _ _ _ _ (num_lt a.isLt)).eqTrans (entry_congr (.eqRefl V) ?_)
  exact (congrPairT (source_fibre_row_at A j a) (.eqRefl _)).eqTrans (coded_label_at A j a c).eqSymm

private theorem source_fibre_sample_label_at (A : PrefixDiagram Row Colour n m colour colourAt)
    (V : PTm 0) (j : Fin m) (a c : Fin (A.dimensions j)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      entry (fibreSample V (entry (sourceFibreRows A) (num j.val)) (num c.val) (num (A.dimensions j)))
        (num a.val) ≐ entry V (labelTerm (A.enumeration (A.fibre j a).val).val c.val) :=
  (source_fibre_sample_at A V j a c).eqTrans (entry_congr (.eqRefl V) (coded_label_at A j a c))

/-- Compute the source-transformed variable for one diagram column, a specified
short-basis row, and a shared sample column. -/
def sourceRowAction (A : PrefixDiagram Row Colour n m colour colourAt) (T D Y V : PTm 0)
    (j : Fin m) (r c : Fin (A.dimensions j)) : PTm 0 :=
  basisDotVector T D (num (A.dimensions j)) (entry (entry Y (num j.val)) (num r.val))
    (fibreSample V (entry (sourceFibreRows A) (num j.val)) (num c.val) (num (A.dimensions j)))

private theorem read_basis_vector_congr {K : Type*} [CommRing K] (φ : ℂ →+* K) (A B D : PTm 0)
    (basis : Fin (termValue D Assignment) → K) (h : ([] : List (Fm PTm 0)) ⊢[PRAAx] A ≐ B) :
    readBasisVector φ A D Assignment basis = readBasisVector φ B D Assignment basis := by
  unfold readBasisVector
  apply Finset.sum_congr rfl
  intro i _
  rw [readGaussian_congr Assignment (entry_congr h (.eqRefl (num i.val)))]

/-- The coded action reads the short-basis row of the source matrix times
the original variable column from the same shared sample table. -/
theorem read_source_row_action {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (A : PrefixDiagram Row Colour n m colour colourAt) (T D Y V : PTm 0)
    (j : Fin m) (r c : Fin (A.dimensions j)) (basis : Fin (termValue D Assignment) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D Assignment),
      φ (StandardGaussian.readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) Assignment) *
        basis l) :
    readBasisVector φ (sourceRowAction A T D Y V j r c) D Assignment basis =
      ∑ a : Fin (A.dimensions j),
        readBasisVector φ (entry (entry (entry Y (num j.val)) (num r.val)) (num a.val)) D Assignment basis *
        readBasisVector φ (entry V (labelTerm (A.enumeration (A.fibre j a).val).val c.val)) D Assignment basis := by
  unfold sourceRowAction
  rw [basis_dot_reads_sum_mul φ _ _ _ _ _ _ basis h]
  let e : Fin (termValue (num (A.dimensions j)) Assignment) ≃ Fin (A.dimensions j) :=
    finCongr (eval_numeral _ _)
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  have hv : (e.symm a).val = a.val := rfl
  rw [hv]
  rw [read_basis_vector_congr φ _ _ D basis (source_fibre_sample_label_at A V j a c)]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceFibreRowAction
