import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraEmbedding

/-!
# Finite coefficient vectors for the source row action

The source applies a short-basis matrix within each colour fibre of the
variables of its products of minors. Fixing one matrix row and one variable
column gives a dot product in the same finite algebra. The two supplied
lists contain finite-algebra coordinate vectors. The output is read by
the same embedding as both inputs.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraRowAction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_lt eval_eq_single)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral read_sum read_eq_of_value_eq)
open TerminalFiniteAlgebraEmbedding (basisProductVector basisProductEntry readBasisVector basis_product_reads_mul)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def dotFactor (T D A B j l : PTm n) : PTm n :=
  entry (basisProductVector T D (entry A j) (entry B j)) l

ipra_subst dotFactor [subst_entry, TerminalFiniteAlgebraEmbedding.subst_basisProductVector]

private def dotData (T D A B l : PTm n) : PTm n := pairT (pairT T D) (pairT (pairT A B) l)

ipra_subst dotData [subst_pairT]

private def dotBody : PTm 2 := dotFactor (fstT (fstT (var 1))) (sndT (fstT (var 1)))
  (fstT (fstT (sndT (var 1)))) (sndT (fstT (sndT (var 1)))) (var 0) (sndT (sndT (var 1)))

/-- The exact output coefficient of the row times column within a single fibre. -/
def basisDotCoordinate (T D N A B l : PTm n) : PTm n := sum dotBody N (dotData T D A B l)

ipra_subst basisDotCoordinate [subst_dotData]

private def vectorData (T D N A B : PTm n) : PTm n := pairT (pairT T D) (pairT N (pairT A B))

ipra_subst vectorData [subst_pairT]

private def vectorBody : PTm 2 := basisDotCoordinate (fstT (fstT (var 1))) (sndT (fstT (var 1)))
  (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- Compute the coded row-column dot product, where the fibre has size `N`. -/
def basisDotVector (T D N A B : PTm n) : PTm n := sequence vectorBody D (vectorData T D N A B)

ipra_subst basisDotVector [subst_sequence, subst_vectorData]

theorem basis_dot_vector_length (T D N A B : PTm n) :
    Γ ⊢[PRAAx] length (basisDotVector T D N A B) ≐ D :=
  sequence_length _ _ _

/-- Object readback with both the fibre size and the coefficient index open. -/
theorem basis_dot_vector_at (T D N A B l : PTm n) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (basisDotVector T D N A B) l ≐ basisDotCoordinate T D N A B l := by
  refine (sequence_decode vectorBody hl).eqTrans ?_
  simp only [vectorBody, vectorData, inst2, subst_basisDotCoordinate,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hTD := fst_pair (Γ := Γ) (pairT T D) (pairT N (pairT A B))
  have hNAB := snd_pair (Γ := Γ) (pairT T D) (pairT N (pairT A B))
  have hAB := (congrSnd hNAB).eqTrans (snd_pair N (pairT A B))
  ipra_congr (basisDotCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst hTD).eqTrans (fst_pair T D), (congrSnd hTD).eqTrans (snd_pair T D),
      (congrFst hNAB).eqTrans (fst_pair N (pairT A B)), (congrFst hAB).eqTrans (fst_pair A B),
      (congrSnd hAB).eqTrans (snd_pair A B), .eqRefl l]

private theorem dot_body_at (T D A B j l : PTm n) :
    Γ ⊢[PRAAx] inst2 dotBody j (dotData T D A B l) ≐ dotFactor T D A B j l := by
  simp only [dotBody, dotData, inst2, subst_dotFactor,
    subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hTD := fst_pair (Γ := Γ) (pairT T D) (pairT (pairT A B) l)
  have hABl := snd_pair (Γ := Γ) (pairT T D) (pairT (pairT A B) l)
  have hAB := (congrFst hABl).eqTrans (fst_pair (pairT A B) l)
  ipra_congr (dotFactor (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst hTD).eqTrans (fst_pair T D), (congrSnd hTD).eqTrans (snd_pair T D),
      (congrFst hAB).eqTrans (fst_pair A B), (congrSnd hAB).eqTrans (snd_pair A B),
      .eqRefl j, (congrSnd hABl).eqTrans (snd_pair (pairT A B) l)]

private theorem read_basis_dot_coordinate (T D N A B l : PTm n) (e : Fin n → ℕ) :
    readGaussian (basisDotCoordinate T D N A B l) e =
      ∑ j : Fin (termValue N e),
        readGaussian (entry (basisProductVector T D (entry A (num j.val)) (entry B (num j.val))) l) e := by
  unfold basisDotCoordinate
  rw [read_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ readGaussian_congr e (dot_body_at T D A B (num j.val) l)

private theorem read_basis_dot_entry (T D N A B : PTm n) (e : Fin n → ℕ)
    (l : Fin (termValue D e)) :
    readGaussian (entry (basisDotVector T D N A B) (num l.val)) e =
      readGaussian (basisDotCoordinate T D N A B (num l.val)) e := by
  have h : naturalTerms.Holds (lt (num l.val) D) e := (holds_lt _ _ e).mpr
    (by simpa only [eval_numeral] using l.isLt)
  exact read_eq_of_value_eq e (eval_eq_single e h (basis_dot_vector_at T D N A B (num l.val) Prf.hyp0))

/-- The literal output interprets as the row action in each finite embedding.
Taking the input lists from a single source fibre gives the transformed variable
passed to the original product of minors. -/
theorem basis_dot_reads_sum_mul {K : Type*} [CommRing K] (φ : ℂ →+* K)
    (T D N A B : PTm n) (e : Fin n → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      φ (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readBasisVector φ (basisDotVector T D N A B) D e basis =
      ∑ j : Fin (termValue N e), readBasisVector φ (entry A (num j.val)) D e basis *
        readBasisVector φ (entry B (num j.val)) D e basis := by
  simp_rw [← basis_product_reads_mul φ T D _ _ e basis h]
  unfold readBasisVector
  simp_rw [read_basis_dot_entry, read_basis_dot_coordinate, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteAlgebraRowAction
