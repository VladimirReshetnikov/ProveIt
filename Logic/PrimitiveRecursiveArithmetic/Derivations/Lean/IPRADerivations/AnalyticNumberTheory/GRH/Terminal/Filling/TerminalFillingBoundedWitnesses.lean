import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardIntegralWitnessBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingForwardExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading

/-!
# Finite bounds for the original integral filling witnesses

At a fixed valuation, a common bound on both integer coefficient
tables gives a bound on the entries of both witnesses and on their
literal signed codes. The witness equations are preserved when the
unbounded inverse is replaced by the bounded inverse.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingBoundedWitnesses

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardIntegralWitnessBounds (rightInverseEntryBound exists_bounded_witness_matrices)
open TerminalDiagramRadix (diagramRadix diagram_labels_in)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials increasingFillings)
open TerminalFillingForwardExpansion (diagramIntegerSpan diagramMarkingsIndependent integer_expansion)
open TerminalFillingIntegralReading (coefficientIntegers diagram_integer_right_inverse)
open TerminalFillingPolynomialRows (commonHorizon)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalSignedTableReading (signedTable signedTableSearchBound signed_table_lt_search_bound)

set_option autoImplicit false

variable {k : ℕ}

/-- The two original coefficient equations admit witnesses below explicit bounds
on their signed codes. The bound uses a common cap for the actual table entries. -/
theorem diagram_bounded_signed_witnesses (D P d count : PTm k) (e : Fin k → ℕ)
    (M : ℕ) (positive : 0 < M)
    (independent : diagramMarkingsIndependent D P d count e) (span : diagramIntegerSpan D P d count e) :
    let F := increasingPolynomials D d
    let B := diagramPolynomials D P d count
    let r := retainedFillingCount D d
    let b := diagramRadix D d
    let H := commonHorizon F B b d r count
    let rows := termValue r e
    let marks := termValue count e
    let cols := termValue H e + 1
    let CI := coefficientIntegers F b d r H e
      (diagram_labels_in D (increasingFillings D d) d r e)
    let CB := coefficientIntegers B b d count H e (diagram_labels_in D P d count e)
    let Ucap := rightInverseEntryBound marks cols M
    let Zcap := (cols : ℤ) * ((M : ℤ) * Ucap)
    (∀ i j, |CB i j| ≤ (M : ℤ)) → (∀ i j, |CI i j| ≤ (M : ℤ)) →
    ∃ (U : Matrix (Fin cols) (Fin marks) ℤ) (Z : Matrix (Fin rows) (Fin marks) ℤ),
      CB * U = 1 ∧ Z * CB = CI ∧
      (([] : List (Fm PTm k)) ⊢[PRAAx]
        lt (signedTable U) (signedTableSearchBound (num cols) (num marks) (num Ucap.toNat))) ∧
      (([] : List (Fm PTm k)) ⊢[PRAAx]
        lt (signedTable Z) (signedTableSearchBound (num rows) (num marks) (num Zcap.toNat))) := by
  intro F B r b H rows marks cols CI CB Ucap Zcap hB hF
  have hM : (1 : ℤ) ≤ M := by omega
  obtain ⟨U₀, inverse⟩ := diagram_integer_right_inverse D P d count e independent
  obtain ⟨Z₀, expansion⟩ := integer_expansion F B b d r count H e
    (diagram_labels_in D (increasingFillings D d) d r e) (diagram_labels_in D P d count e) span
  obtain ⟨U, Z, hU, hZ, boundU, boundZ⟩ :=
    exists_bounded_witness_matrices CB CI M hM hB hF U₀ Z₀ inverse expansion
  refine ⟨U, Z, hU, hZ, signed_table_lt_search_bound U Ucap.toNat ?_,
    signed_table_lt_search_bound Z Zcap.toNat ?_⟩
  · intro i j
    have h := boundU i j
    change |U i j| ≤ Ucap at h
    omega
  · intro i j
    have h := boundZ i j
    change |Z i j| ≤ Zcap at h
    omega

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingBoundedWitnesses
