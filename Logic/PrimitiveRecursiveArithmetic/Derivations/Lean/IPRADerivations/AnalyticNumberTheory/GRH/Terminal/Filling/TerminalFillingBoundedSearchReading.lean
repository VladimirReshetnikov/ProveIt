import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingBoundedWitnesses
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingCoefficientCap
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCertificateAcceptance
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalIntegralCertificateSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMarkedRankNumerals

/-!
# Closed success of the bounded search for an original marking

Use the source independence and integer span to produce bounded signed
witnesses, then evaluate the certificate at the specified numerals.
Apply the object search theorem to obtain a passing result of the
literal search from the explicit signed-code bounds.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingBoundedSearchReading

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.BoundedPairSearch (limit)
open StandardArithmetic (eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardIntegralWitnessBounds (rightInverseEntryBound)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagram_labels_in)
open TerminalFillingBoundedWitnesses (diagram_bounded_signed_witnesses)
open TerminalFillingCoefficientCap (diagramCoefficientCap diagram_coefficient_cap)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials increasingFillings)
open TerminalFillingForwardExpansion
  (diagramIntegerSpan diagramMarkingsIndependent read_integral_witness_matrices)
open TerminalFillingIntegralReading (coefficientIntegers)
open TerminalFillingPolynomialRows (coefficientTable commonHorizon)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalIntegralCertificateAcceptance (accepts_signed_witnesses)
open TerminalIntegralCertificateSearch (diagramSearch diagram_search_of_witness diagram_search_accepted)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit subst_diagramCertificateBit)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)
open TerminalSignedTableReading (signedTable signedTableSearchBound)

set_option autoImplicit false

variable {k : ℕ}

/-- A common entry cap for the two integer tables at the actual diagram horizon. -/
def diagramCoefficientEntriesBounded (D P d count : PTm k) (e : Fin k → ℕ) (M : ℕ) : Prop :=
  let F := increasingPolynomials D d
  let B := diagramPolynomials D P d count
  let r := retainedFillingCount D d
  let b := diagramRadix D d
  let H := commonHorizon F B b d r count
  let CI := coefficientIntegers F b d r H e
    (diagram_labels_in D (increasingFillings D d) d r e)
  let CB := coefficientIntegers B b d count H e (diagram_labels_in D P d count e)
  (∀ i j, |CB i j| ≤ (M : ℤ)) ∧ (∀ i j, |CI i j| ≤ (M : ℤ))

private theorem signed_table_cast_rows {r s c : ℕ} (h : r = s) (U : Fin s → Fin c → ℤ) :
    (signedTable (fun i j => U (finCongr h i) j) : PTm k) = signedTable U := by
  subst s
  rfl

/-- The exact object result of the bounded search with the specified integer entry cap. -/
def boundedDiagramSearchResult (D P d count : PTm k) (e : Fin k → ℕ) (M : ℕ) : Fm PTm 0 :=
  let F := increasingPolynomials D d
  let B := diagramPolynomials D P d count
  let r := retainedFillingCount D d
  let b := diagramRadix D d
  let H := commonHorizon F B b d r count
  let rows := termValue r e
  let marks := termValue count e
  let cols := termValue H e + 1
  let Ucap := rightInverseEntryBound marks cols M
  let Zcap := (cols : ℤ) * ((M : ℤ) * Ucap)
  let σ : Fin k → PTm 0 := fun i => num (e i)
  let D' := Syn.subst σ D
  let P' := Syn.subst σ P
  let d' := Syn.subst σ d
  let b' := diagramRadix D' d'
  let count' := Syn.subst σ count
  let A := Syn.subst σ (signedTableSearchBound (num cols) (num marks) (num Ucap.toNat))
  let C := Syn.subst σ (signedTableSearchBound (num rows) (num marks) (num Zcap.toNat))
  let w := diagramSearch D' P' b' d' count' A C
  lt w (limit A C) ⋏
    diagramCertificateBit D' P' b' d' count' (fstT w) (sndT w) ≐ one

/-- At fixed numeral inputs, the computed bounded search returns a passing pair. -/
theorem prove_bounded_diagram_search_at_numerals (D P d count : PTm k) (e : Fin k → ℕ)
    (M : ℕ) (positive : 0 < M)
    (independent : diagramMarkingsIndependent D P d count e) (span : diagramIntegerSpan D P d count e)
    (bounded : diagramCoefficientEntriesBounded D P d count e M) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] boundedDiagramSearchResult D P d count e M := by
  let F := increasingPolynomials D d
  let B := diagramPolynomials D P d count
  let r := retainedFillingCount D d
  let b := diagramRadix D d
  let H := commonHorizon F B b d r count
  let rows := termValue r e
  let marks := termValue count e
  let cols := termValue H e + 1
  let Ucap := rightInverseEntryBound marks cols M
  let Zcap := (cols : ℤ) * ((M : ℤ) * Ucap)
  let σ : Fin k → PTm 0 := fun i => num (e i)
  let D' := Syn.subst σ D
  let P' := Syn.subst σ P
  let d' := Syn.subst σ d
  let b' := diagramRadix D' d'
  let count' := Syn.subst σ count
  let A := Syn.subst σ (signedTableSearchBound (num cols) (num marks) (num Ucap.toNat))
  let C := Syn.subst σ (signedTableSearchBound (num rows) (num marks) (num Zcap.toNat))
  let w := diagramSearch D' P' b' d' count' A C
  obtain ⟨U, Z, inverse, expansion, boundU, boundZ⟩ :=
    diagram_bounded_signed_witnesses D P d count e M positive independent span
      bounded.1 bounded.2
  let width := finCongr (eval_succ H e)
  let U' : Fin (termValue (succ H) e) → Fin marks → ℤ := fun i j => U (width i) j
  have hEq := read_integral_witness_matrices F B b d r count H e
    (diagram_labels_in D (increasingFillings D d) d r e) (diagram_labels_in D P d count e)
    U Z inverse expansion
  have accepted : termValue (diagramCertificateBit D P b d count (signedTable U') (signedTable Z)) e = 1 :=
    accepts_signed_witnesses (coefficientTable F b d r H) (coefficientTable B b d count H)
      r count (succ H) e U' Z hEq.1 hEq.2
  let u := Syn.subst σ (signedTable U')
  let z := Syn.subst σ (signedTable Z)
  have test : ([] : List (Fm PTm 0)) ⊢[PRAAx]
      diagramCertificateBit D' P' b' d' count' u z ≐ one := by
    have proof := prove_eq_at_numerals _ (one : PTm k) e (accepted.trans (eval_numeral 1 e).symm)
    simpa only [u,z,σ,D',P',b',d',count',b,subst_diagramCertificateBit,subst_diagramRadix,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using proof
  have leU : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt u A := by
    have sameTable : (signedTable U' : PTm k) = signedTable U :=
      signed_table_cast_rows (eval_succ H e) U
    simpa only [subst_lt,u,sameTable,A] using inst (Γ := ([] : List (Fm PTm 0))) boundU σ
  have leZ : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt z C := by
    simpa only [subst_lt,z,C] using inst (Γ := ([] : List (Fm PTm 0))) boundZ σ
  have success := diagram_search_of_witness D' P' b' d' count' A C u z leU leZ test
  exact .andI success (diagram_search_accepted D' P' b' d' count' A C success).andE₂.andE₂

/-- The original compiled table codes bound all of their signed coefficient entries. -/
theorem diagram_coefficients_bounded_by_code (D P d count : PTm k) (e : Fin k → ℕ) :
    diagramCoefficientEntriesBounded D P d count e (termValue (diagramCoefficientCap D P d count) e) := by
  obtain ⟨_, increasing, marked⟩ := diagram_coefficient_cap D P d count e
  constructor
  · intro i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast marked i j
  · intro i j
    rw [Int.abs_eq_natAbs]
    exact_mod_cast increasing i j

/-- At the actual table-code cap, the original search succeeds at fixed numerals. -/
theorem prove_diagram_search_at_numerals (D P d count : PTm k) (e : Fin k → ℕ)
    (independent : diagramMarkingsIndependent D P d count e) (span : diagramIntegerSpan D P d count e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      boundedDiagramSearchResult D P d count e (termValue (diagramCoefficientCap D P d count) e) :=
  prove_bounded_diagram_search_at_numerals D P d count e (termValue (diagramCoefficientCap D P d count) e)
    (diagram_coefficient_cap D P d count e).1 independent span
    (diagram_coefficients_bounded_by_code D P d count e)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingBoundedSearchReading
