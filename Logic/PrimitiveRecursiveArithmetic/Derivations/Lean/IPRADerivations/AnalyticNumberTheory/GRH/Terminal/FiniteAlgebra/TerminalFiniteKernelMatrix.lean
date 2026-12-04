import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraRowAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraProducts

/-!
# One finite matrix action along an original kernel path

The source jet maps act linearly between Weyl spaces whose widths may
change at each stage. Compile their supplied matrix entries and the
incoming value vector in one common finite algebra. Every outgoing row
uses the same incoming vector.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteKernelMatrix

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate
  (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_eq_single holds_lt)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraProducts (read_basis_vector_of_value_eq)
open TerminalFiniteAlgebraRowAction (basisDotVector subst_basisDotVector basis_dot_reads_sum_mul)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- One row of the matrix action over the same incoming finite-algebra vector. -/
def basisKernelRow (T D N A V i : PTm k) : PTm k := basisDotVector T D N (entry A i) V

ipra_subst basisKernelRow [subst_basisDotVector, subst_entry]

private def matrixData (T D N A V : PTm k) : PTm k := pairT (pairT T D) (pairT N (pairT A V))

ipra_subst matrixData [subst_pairT]

private def matrixBody : PTm 2 :=
  basisKernelRow (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- Compute the whole outgoing vector of a rectangular original kernel matrix. -/
def basisKernelMatrix (T D N M A V : PTm k) : PTm k :=
  sequence matrixBody M (matrixData T D N A V)

ipra_subst basisKernelMatrix [subst_sequence, subst_matrixData]

theorem basis_kernel_matrix_length (T D N M A V : PTm k) :
    Γ ⊢[PRAAx] length (basisKernelMatrix T D N M A V) ≐ M := sequence_length _ _ _

/-- The output array at an open row index is the actual computed row action. -/
theorem basis_kernel_matrix_at (T D N M A V i : PTm k) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] entry (basisKernelMatrix T D N M A V) i ≐ basisKernelRow T D N A V i := by
  refine (sequence_decode matrixBody hi).eqTrans ?_
  simp only [matrixBody, matrixData, inst2, subst_basisKernelRow, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have td := fst_pair (Γ := Γ) (pairT T D) (pairT N (pairT A V))
  have nv := snd_pair (Γ := Γ) (pairT T D) (pairT N (pairT A V))
  have av := (congrSnd nv).eqTrans (snd_pair N (pairT A V))
  ipra_congr (basisKernelRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst td).eqTrans (fst_pair T D), (congrSnd td).eqTrans (snd_pair T D),
      (congrFst nv).eqTrans (fst_pair N (pairT A V)), (congrFst av).eqTrans (fst_pair A V),
      (congrSnd av).eqTrans (snd_pair A V), .eqRefl i]

/-- The literal outgoing row reads as the corresponding original jet-map row
whenever its input matrix and vector read as the source ones. -/
theorem read_basis_kernel_matrix {K : Type*} [CommRing K] (f : ℂ →+* K)
    (T D N M A V : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (i : Fin (termValue M e)) :
    readBasisVector f (entry (basisKernelMatrix T D N M A V) (num i.val)) D e basis =
      ∑ j : Fin (termValue N e),
        readBasisVector f (entry (entry A (num i.val)) (num j.val)) D e basis *
          readBasisVector f (entry V (num j.val)) D e basis := by
  have hi : naturalTerms.Holds (lt (num i.val) M) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using i.isLt)
  have eq := eval_eq_single e hi (basis_kernel_matrix_at T D N M A V (num i.val) Prf.hyp0)
  rw [read_basis_vector_of_value_eq f D e basis eq, basisKernelRow, basis_dot_reads_sum_mul f _ _ _ _ _ e basis h]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteKernelMatrix
