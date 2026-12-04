import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraRowAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraProducts

/-!
# Two finite weighted sums for a lifted target coordinate

For a chosen value coordinate at a class representative, the original
good projection gives a finite sum over the chosen finite group. Its inputs
are values of the composite lower lift at the actual right-translated
representatives. Each of those values comes from the finite support sum of
the original chain datum. This program computes the two sums in one
common algebra from the supplied responses to individual glued vacua.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaCoordinateSum

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_lt eval_eq_single)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraProducts (read_basis_vector_of_value_eq)
open TerminalFiniteAlgebraRowAction (basisDotVector subst_basisDotVector basis_dot_reads_sum_mul)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Compute the chain support sum for one translated representative. The row
of `P` indexed by `i` contains its response on each individual support point. -/
def chainCoordinate (T D X Ψ P i : PTm k) : PTm k :=
  basisDotVector T D X Ψ (entry P i)

ipra_subst chainCoordinate [subst_basisDotVector, subst_entry]

private def chainData (T D X Ψ P : PTm k) : PTm k :=
  pairT (pairT T D) (pairT X (pairT Ψ P))

ipra_subst chainData [subst_pairT]

private def chainBody : PTm 2 :=
  chainCoordinate (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1)))
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- Compute the chain values at exactly the supplied list of translated representatives. -/
def chainCoordinates (T D G X Ψ P : PTm k) : PTm k :=
  sequence chainBody G (chainData T D X Ψ P)

ipra_subst chainCoordinates [subst_sequence, subst_chainData]

theorem chain_coordinates_length (T D G X Ψ P : PTm k) :
    Γ ⊢[PRAAx] length (chainCoordinates T D G X Ψ P) ≐ G := sequence_length _ _ _

/-- Read an open group index of the actual list of chain values. -/
theorem chain_coordinates_at (T D G X Ψ P i : PTm k) (hi : Γ ⊢[PRAAx] lt i G) :
    Γ ⊢[PRAAx] entry (chainCoordinates T D G X Ψ P) i ≐ chainCoordinate T D X Ψ P i := by
  refine (sequence_decode chainBody hi).eqTrans ?_
  simp only [chainBody, chainData, inst2, subst_chainCoordinate, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have td := fst_pair (Γ := Γ) (pairT T D) (pairT X (pairT Ψ P))
  have xp := snd_pair (Γ := Γ) (pairT T D) (pairT X (pairT Ψ P))
  have pp := (congrSnd xp).eqTrans (snd_pair X (pairT Ψ P))
  ipra_congr (chainCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [(congrFst td).eqTrans (fst_pair T D), (congrSnd td).eqTrans (snd_pair T D),
      (congrFst xp).eqTrans (fst_pair X (pairT Ψ P)), (congrFst pp).eqTrans (fst_pair Ψ P),
      (congrSnd pp).eqTrans (snd_pair Ψ P), .eqRefl i]

/-- Compute one lifted value coordinate from the weights of the source good
projection and the finite chain datum. `C` contains the source coefficients
`|chosenGL| * e₀(t)`, with every `P[t][x]` at the translate prescribed by that
same group element and the specified `s`. -/
def thetaCoordinate (T D G X C Ψ P : PTm k) : PTm k :=
  basisDotVector T D G C (chainCoordinates T D G X Ψ P)

ipra_subst thetaCoordinate [subst_basisDotVector, subst_chainCoordinates]

/-- The literal finite code reads the two source sums in the same embedding.
The response table is indexed by actual translated arguments, so this
statement also applies when quotient representatives change. -/
theorem read_theta_coordinate {K : Type*} [CommRing K] (f : ℂ →+* K)
    (T D G X C Ψ P : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readBasisVector f (thetaCoordinate T D G X C Ψ P) D e basis =
      ∑ t : Fin (termValue G e), readBasisVector f (entry C (num t.val)) D e basis *
        ∑ x : Fin (termValue X e), readBasisVector f (entry Ψ (num x.val)) D e basis *
          readBasisVector f (entry (entry P (num t.val)) (num x.val)) D e basis := by
  unfold thetaCoordinate
  rw [basis_dot_reads_sum_mul f _ _ _ _ _ e basis h]
  apply Finset.sum_congr rfl
  intro t _
  have ht : naturalTerms.Holds (lt (num t.val) G) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using t.isLt)
  have eq := eval_eq_single e ht (chain_coordinates_at T D G X Ψ P (num t.val) Prf.hyp0)
  rw [read_basis_vector_of_value_eq f D e basis eq, chainCoordinate, basis_dot_reads_sum_mul f _ _ _ _ _ e basis h]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaCoordinateSum
