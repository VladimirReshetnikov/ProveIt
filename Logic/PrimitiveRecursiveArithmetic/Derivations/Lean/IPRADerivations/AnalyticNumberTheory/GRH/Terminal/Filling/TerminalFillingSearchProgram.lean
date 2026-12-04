import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingBoundedSearchReading

/-!
# Computed search bounds for the integral filling certificate

Compile the two signed-code bounds from the actual dimensions and
coefficient table cap before running the bounded witness search.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSearchProgram

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.BoundedPairSearch (limit subst_limit)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial subst_factorial)
open StandardArithmetic (eval_add eval_mul eval_pw eval_succ eval_ap2 eval_factF)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardIntegralWitnessBounds (determinantBound rightInverseEntryBound)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingBoundedSearchReading (boundedDiagramSearchResult prove_diagram_search_at_numerals)
open TerminalFillingForwardExpansion (diagramMarkingsIndependent diagramIntegerSpan)
open TerminalFillingCoefficientCap (diagramCoefficientCap subst_diagramCoefficientCap)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingPolynomialRows (commonHorizon subst_commonHorizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalIntegralCertificateSearch (diagramSearch subst_diagramSearch diagram_search_accepted)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)
open TerminalMarkedRankNumerals (prove_eq_at_numerals)
open TerminalSignedTableReading (signedTableSearchBound subst_signedTableSearchBound)

set_option autoImplicit false

variable {k : ℕ}

/-- The explicit adjugate bound, calculated in natural-number arithmetic. -/
def inverseEntryCap (marks cols M : PTm k) : PTm k :=
  let E := factorial marks * pw M marks
  E + marks * (marks * (E * (one + cols * (M * E))))

/-- The expansion is the increasing matrix times the bounded inverse. -/
def expansionEntryCap (marks cols M : PTm k) : PTm k :=
  cols * (M * inverseEntryCap marks cols M)

/-- The computed inverse code bound uses the native signed sequence format. -/
def inverseCodeBound (marks cols M : PTm k) : PTm k :=
  signedTableSearchBound cols marks (inverseEntryCap marks cols M)

/-- The computed expansion code bound includes the number of increasing fillings. -/
def expansionCodeBound (rows marks cols M : PTm k) : PTm k :=
  signedTableSearchBound rows marks (expansionEntryCap marks cols M)

ipra_subst inverseEntryCap [subst_factorial,pw,subst_ap2]
ipra_subst expansionEntryCap [subst_inverseEntryCap]
ipra_subst inverseCodeBound [subst_signedTableSearchBound,subst_inverseEntryCap]
ipra_subst expansionCodeBound [subst_signedTableSearchBound,subst_expansionEntryCap]

theorem read_inverse_entry_cap (r c M : PTm k) (e : Fin k → ℕ) :
    (termValue (inverseEntryCap r c M) e : ℤ) =
      rightInverseEntryBound (termValue r e) (termValue c e) (termValue M e) := by
  have oneE : termValue (one : PTm k) e = 1 := eval_numeral 1 e
  simp only [inverseEntryCap, rightInverseEntryBound, determinantBound, factorial,
    eval_add, eval_mul, oneE, eval_pw, eval_factF, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow]

private theorem read_signed_bound (r c M : PTm k) (e : Fin k → ℕ) :
    termValue (signedTableSearchBound r c M) e =
      termValue (signedTableSearchBound (num (termValue r e)) (num (termValue c e)) (num (termValue M e))) e := by
  simp only [signedTableSearchBound, Foundations.MasterCertificate.sequence, pairT, eval_succ, eval_add, eval_mul, eval_ap2, eval_numeral]

theorem read_inverse_code_bound (r c M : PTm k) (e : Fin k → ℕ) :
    termValue (inverseCodeBound r c M) e =
      termValue (signedTableSearchBound (num (termValue c e)) (num (termValue r e))
        (num (rightInverseEntryBound (termValue r e) (termValue c e) (termValue M e)).toNat)) e := by
  unfold inverseCodeBound
  rw [read_signed_bound]
  have read := congrArg Int.toNat (read_inverse_entry_cap r c M e)
  simpa only [Int.toNat_natCast] using congrArg
    (fun n => termValue (signedTableSearchBound (num (termValue c e)) (num (termValue r e)) (num n)) e) read

theorem read_expansion_code_bound (s r c M : PTm k) (e : Fin k → ℕ) :
    termValue (expansionCodeBound s r c M) e =
      termValue (signedTableSearchBound (num (termValue s e)) (num (termValue r e))
        (num (((termValue c e : ℤ) * ((termValue M e : ℤ) *
          rightInverseEntryBound (termValue r e) (termValue c e) (termValue M e))).toNat))) e := by
  unfold expansionCodeBound
  rw [read_signed_bound]
  have eq : (termValue (expansionEntryCap r c M) e : ℤ) =
      (termValue c e : ℤ) * ((termValue M e : ℤ) *
        rightInverseEntryBound (termValue r e) (termValue c e) (termValue M e)) := by
    simp only [expansionEntryCap, eval_mul, Nat.cast_mul, read_inverse_entry_cap]
  have read := congrArg Int.toNat eq
  simpa only [Int.toNat_natCast] using congrArg
    (fun n => termValue (signedTableSearchBound (num (termValue s e)) (num (termValue r e)) (num n)) e) read

/-- The original diagram computes the exclusive inverse-code bound. -/
def diagramInverseSearchBound (D P d count : PTm k) : PTm k :=
  let H := commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count)
    (diagramRadix D d) d (retainedFillingCount D d) count
  inverseCodeBound count (succ H) (diagramCoefficientCap D P d count)

/-- The original diagram computes the exclusive expansion-code bound. -/
def diagramExpansionSearchBound (D P d count : PTm k) : PTm k :=
  let r := retainedFillingCount D d
  let H := commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count)
    (diagramRadix D d) d r count
  expansionCodeBound r count (succ H) (diagramCoefficientCap D P d count)

/-- Run the original bounded diagram search with bounds computed from the diagram. -/
def diagramSearchWithComputedBounds (D P d count : PTm k) : PTm k :=
  diagramSearch D P (diagramRadix D d) d count (diagramInverseSearchBound D P d count)
    (diagramExpansionSearchBound D P d count)

ipra_subst diagramInverseSearchBound [subst_inverseCodeBound,subst_commonHorizon,subst_increasingPolynomials,
  subst_diagramPolynomials,subst_diagramRadix,subst_retainedFillingCount,subst_diagramCoefficientCap,
  ConciseIPRA.PTm.subst_succ]
ipra_subst diagramExpansionSearchBound [subst_expansionCodeBound,subst_commonHorizon,
  subst_increasingPolynomials,subst_diagramPolynomials,subst_diagramRadix,subst_retainedFillingCount,
  subst_diagramCoefficientCap,ConciseIPRA.PTm.subst_succ]
ipra_subst diagramSearchWithComputedBounds [subst_diagramSearch,subst_diagramRadix,
  subst_diagramInverseSearchBound,subst_diagramExpansionSearchBound]

/-- The closed success and acceptance formula for the literal search program. -/
def computedDiagramSearchResult (D P d count : PTm k) (e : Fin k → ℕ) : Fm PTm 0 :=
  let σ : Fin k → PTm 0 := fun i => num (e i)
  let D' := Syn.subst σ D
  let P' := Syn.subst σ P
  let d' := Syn.subst σ d
  let count' := Syn.subst σ count
  let A := Syn.subst σ (diagramInverseSearchBound D P d count)
  let C := Syn.subst σ (diagramExpansionSearchBound D P d count)
  let w := Syn.subst σ (diagramSearchWithComputedBounds D P d count)
  lt w (limit A C) ⋏
    diagramCertificateBit D' P' (diagramRadix D' d') d' count' (fstT w) (sndT w) ≐ one

/-- The literal program computes an accepted pair at the supplied numeral inputs. -/
theorem prove_computed_diagram_search_at_numerals (D P d count : PTm k) (e : Fin k → ℕ)
    (independent : diagramMarkingsIndependent D P d count e) (span : diagramIntegerSpan D P d count e) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] computedDiagramSearchResult D P d count e := by
  let σ : Fin k → PTm 0 := fun i => num (e i)
  let D' := Syn.subst σ D
  let P' := Syn.subst σ P
  let d' := Syn.subst σ d
  let count' := Syn.subst σ count
  let A := Syn.subst σ (diagramInverseSearchBound D P d count)
  let C := Syn.subst σ (diagramExpansionSearchBound D P d count)
  let w := Syn.subst σ (diagramSearchWithComputedBounds D P d count)
  let b' := diagramRadix D' d'
  let r := retainedFillingCount D d
  let H := commonHorizon (increasingPolynomials D d) (diagramPolynomials D P d count)
    (diagramRadix D d) d r count
  let M := diagramCoefficientCap D P d count
  let m := termValue M e
  let cols := termValue H e + 1
  let marks := termValue count e
  let Ucap := rightInverseEntryBound marks cols m
  let Zcap := (cols : ℤ) * ((m : ℤ) * Ucap)
  let oldA : PTm k := signedTableSearchBound (num cols) (num marks) (num Ucap.toNat)
  let oldC : PTm k := signedTableSearchBound (num (termValue r e)) (num marks) (num Zcap.toNat)
  let A₀ := Syn.subst σ oldA
  let C₀ := Syn.subst σ oldC
  let w₀ := diagramSearch D' P' b' d' count' A₀ C₀
  let w' := diagramSearch D' P' b' d' count' A C
  have old : ([] : List (Fm PTm 0)) ⊢[PRAAx] lt w₀ (limit A₀ C₀) :=
    (prove_diagram_search_at_numerals D P d count e independent span).andE₁
  have sameA : ([] : List (Fm PTm 0)) ⊢[PRAAx] A₀ ≐ A := by
    apply prove_eq_at_numerals _ _ e
    symm
    simpa only [diagramInverseSearchBound, H, r, M, eval_succ] using read_inverse_code_bound count (succ H) M e
  have sameC : ([] : List (Fm PTm 0)) ⊢[PRAAx] C₀ ≐ C := by
    apply prove_eq_at_numerals _ _ e
    symm
    simpa only [diagramExpansionSearchBound, H, r, M, eval_succ] using
      read_expansion_code_bound r count (succ H) M e
  have sameSearch : ([] : List (Fm PTm 0)) ⊢[PRAAx] w₀ ≐ w' := by
    ipra_congr (diagramSearch (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [.eqRefl D', .eqRefl P', .eqRefl b', .eqRefl d', .eqRefl count', sameA, sameC]
      using [subst_diagramSearch]
  have sameLimit : ([] : List (Fm PTm 0)) ⊢[PRAAx] limit A₀ C₀ ≐ limit A C := by
    ipra_congr (limit (var 0) (var 1) : PTm 2) with [sameA, sameC] using [subst_limit]
  have success := lt_congr sameSearch sameLimit old
  have computed : w = w' := by
    simp only [w,w',diagramSearchWithComputedBounds,subst_diagramSearch,subst_diagramRadix,b',D',P',d',count',A,C]
  change ([] : List (Fm PTm 0)) ⊢[PRAAx] lt w (limit A C) ⋏
    diagramCertificateBit D' P' b' d' count' (fstT w) (sndT w) ≐ one
  rw [computed]
  exact .andI success (diagram_search_accepted D' P' b' d' count' A C success).andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSearchProgram
