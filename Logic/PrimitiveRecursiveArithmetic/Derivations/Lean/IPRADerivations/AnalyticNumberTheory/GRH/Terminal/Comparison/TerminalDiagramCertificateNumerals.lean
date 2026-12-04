import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingForwardExpansion
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCertificateAcceptance

/-!
# A closed integral filling certificate at fixed numerals

The source independence and span supply two signed witnesses on the
common horizon. Evaluate their certificate and construct the closed
object proof of acceptance. The existing coordinate theorem then
returns the exact signed coordinates from the same witness table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDiagramCertificateNumerals

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingForwardExpansion
  (diagramMarkingsIndependent diagramIntegerSpan diagram_integral_witness_equations)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalIntegralCertificateAcceptance (accepts_signed_witnesses)
open TerminalIntegralCoefficientCertificate
  (diagramCertificateBit subst_diagramCertificateBit diagram_coordinate integerScalar)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)
open TerminalSignedTableReading (signedTable)
open TerminalWeylCoefficientSplit (fillingCoordinates)

set_option autoImplicit false

variable {k : ℕ}

/-- The source marking hypotheses supply a passing diagram certificate in the standard model. -/
theorem diagram_certificate_accepted (D P d count : PTm k) (e : Fin k → ℕ)
    (independent : diagramMarkingsIndependent D P d count e) (span : diagramIntegerSpan D P d count e) :
    ∃ U Z : PTm k,
      termValue (diagramCertificateBit D P (diagramRadix D d) d count U Z) e = 1 := by
  obtain ⟨U, Z, hU, hZ⟩ := diagram_integral_witness_equations D P d count e independent span
  exact ⟨signedTable U, signedTable Z, accepts_signed_witnesses _ _ _ _ _ e U Z hU hZ⟩

/-- Construct a closed object proof of acceptance for the original diagram at these numerals. -/
theorem prove_diagram_certificate_at_numerals (D P d count : PTm k) (e : Fin k → ℕ)
    (independent : diagramMarkingsIndependent D P d count e) (span : diagramIntegerSpan D P d count e) :
    let σ : Fin k → PTm 0 := fun i => num (e i)
    let D' := Syn.subst σ D
    let d' := Syn.subst σ d
    ∃ U Z : PTm 0, ([] : List (Fm PTm 0)) ⊢[PRAAx]
      diagramCertificateBit D' (Syn.subst σ P) (diagramRadix D' d') d' (Syn.subst σ count) U Z ≐ one := by
  let σ : Fin k → PTm 0 := fun i => num (e i)
  obtain ⟨U, Z, accepted⟩ := diagram_certificate_accepted D P d count e independent span
  let test := diagramCertificateBit D P (diagramRadix D d) d count U Z
  have eval : termValue test e = termValue (one : PTm k) e :=
    accepted.trans (eval_numeral 1 e).symm
  refine ⟨Syn.subst σ U, Syn.subst σ Z, ?_⟩
  simpa only [test, σ, subst_diagramCertificateBit, subst_diagramRadix,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using prove_eq_at_numerals test one e eval

/-- The closed accepted witness supplies the original integral coordinate formula
at every in-range pair of indices of the specified diagram. -/
theorem prove_diagram_coordinates_at_numerals (D P d count : PTm k) (e : Fin k → ℕ)
    (independent : diagramMarkingsIndependent D P d count e) (span : diagramIntegerSpan D P d count e) :
    let σ : Fin k → PTm 0 := fun i => num (e i)
    let D' := Syn.subst σ D
    let P' := Syn.subst σ P
    let d' := Syn.subst σ d
    let N := Syn.subst σ count
    let b := diagramRadix D' d'
    let R := retainedFillingCount D' d'
    let F := increasingPolynomials D' d'
    let B := diagramPolynomials D' P' d' N
    let H := commonHorizon F B b d' R N
    ∃ Z : PTm 0, ∀ (i j : PTm 0)
      (_ : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt i R)
      (_ : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt j N),
      ([] : List (Fm PTm 0)) ⊢[PRAAx]
        cell (fillingCoordinates (coefficientTable F b d' R H) (coefficientTable B b d' N H)
          R N (succ H)) i j ≐ integerScalar (cell Z i j) := by
  obtain ⟨U, Z, accepted⟩ := prove_diagram_certificate_at_numerals D P d count e independent span
  exact ⟨Z, fun i j hi hj => diagram_coordinate _ _ _ _ _ U Z i j accepted hi hj⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDiagramCertificateNumerals
