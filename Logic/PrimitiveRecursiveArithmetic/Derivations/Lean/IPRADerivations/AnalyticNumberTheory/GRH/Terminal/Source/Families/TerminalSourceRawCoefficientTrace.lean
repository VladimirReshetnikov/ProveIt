import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawBranchTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPaddedCoefficients

/-!
# Receive the raw branch laws at actual marked coefficient cells

The marked coefficient reader and the trace support test read the
same specialized buffer. The diagram supplies its original label cap
and radix, so the supported Kronecker digits read the multiplicities
in the same retained determinant words.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawCoefficientTrace

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalBorderingColumns (columnCount exponentRadix subst_columnCount)
open TerminalBorderingProjectedExponent (upperRowCode topChoices)
open TerminalDiagramRadix (diagramDegree diagramRadix diagramLabelCount subst_diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingPaddedCoefficients (fillingGrid interpolationMatrix coefficients_from_grid_at)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at commonHorizon subst_commonHorizon degree_le_common_right)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalFillingRowProjection (degreeRowProjection)
open TerminalFillingSourceRowProjection (traceOrdinals)
open TerminalFillingSupportTrace (coefficientSupported subst_coefficientSupported)
open TerminalFillingTraceDiagram (marking_trace_labels_bound marking_trace_radix_bound)
open TerminalFillingTraceLabelCounts (traceCounts trace_digit_of_supported_degree)
open TerminalSourceFamilyTable (profile familyAt subst_profile)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)
open TerminalSourceRawBranchLayout (rawBranchWord)
open TerminalSourceRawBranchTrace (rawBranchTraceLawsAt)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each Kronecker digit in the original label alphabet reads the
corresponding multiplicity of the selected determinant words. -/
def markedKroneckerDigits (A b d e N : PTm n) : Fm PTm n :=
  let A' := Syn.shift A
  let b' := Syn.shift b
  let d' := Syn.shift d
  let e' := Syn.shift e
  let N' := Syn.shift N
  let l : PTm (n+1) := var 0
  .all (lt l N' ⟶ dg b' l e' ≐ entry (traceCounts A' b' d' e' N' d') l)

private theorem marked_digits_at_supported_degree (D P d C i e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C)
    (support : Γ ⊢[PRAAx] coefficientSupported (entry (diagramPolynomials D P d C) i) (diagramRadix D d) d e) :
    Γ ⊢[PRAAx] markedKroneckerDigits (entry (diagramPolynomials D P d C) i) (diagramRadix D d) d e
      (diagramLabelCount D) := by
  unfold markedKroneckerDigits
  refine .allI (.impI ?_)
  let D' := Syn.shift D
  let P' := Syn.shift P
  let d' := Syn.shift d
  let C' := Syn.shift C
  let i' := Syn.shift i
  let e' := Syn.shift e
  let l : PTm (n+1) := var 0
  let A := entry (diagramPolynomials D P d C) i
  let A' := entry (diagramPolynomials D' P' d' C') i'
  let b' := diagramRadix D' d'
  let N' := diagramLabelCount D'
  let Δ := lt l (Syn.shift (diagramLabelCount D)) :: Γ.map Fm.shift
  have support' : Δ ⊢[PRAAx] coefficientSupported A' b' d' e' := by
    have h : Δ ⊢[PRAAx] (coefficientSupported A (diagramRadix D d) d e).shift := support.shift.wk
    simpa only [A, A', b', D', P', d', C', i', e', Fm.shift, Syn.shift, subst_coefficientSupported,
      subst_entry, subst_diagramPolynomials, subst_diagramRadix] using h
  have hi' : Δ ⊢[PRAAx] lt i' C' := (Order.shift_lt hi).wk
  have label : Δ ⊢[PRAAx] lt l N' := by
    have h : Δ ⊢[PRAAx] lt l (Syn.shift (diagramLabelCount D)) := Prf.hyp0
    simpa only [N', D', Syn.shift, TerminalDiagramRadix.subst_diagramLabelCount] using h
  have read := trace_digit_of_supported_degree A' d' e' N' (succ (diagramDegree D' d')) l support'
    (marking_trace_labels_bound D' P' d' C' i' b' e' hi')
    (marking_trace_radix_bound D' P' d' C' i' hi') label
  simp only [Syn.shift, subst_entry, subst_diagramPolynomials, subst_diagramRadix,
    TerminalDiagramRadix.subst_diagramLabelCount]
  exact read

/-- Exact coefficient comparison, branch support, and digit readback
at the actual raw-marked coefficient table. -/
def rawCoefficientTraceAt (D U S r c H i e : PTm n) : Fm PTm n :=
  let p := profile S r c
  let d := columnCount p
  let F := familyAt S (succ r) c
  let P := rawFibreMarking D U F d
  let G := diagramPolynomials D P d (length F)
  let A := entry G i
  let b := diagramRadix D d
  let N := diagramLabelCount D
  let w := rawBranchWord S r c i
  let coeff := cell (coefficientTable G b d (length F) H) i e
  let projected := degreeRowProjection b e N r (exponentRadix p)
  let upper := upperRowCode p w
  (coeff ≐ exponentCoefficient (fillingPolynomial A b d) (fillingHorizon A b d) e) ⋏
    ((neg (coeff ≐ qzero) ⟶ (projected ≐ upper) ⟶ topChoices p w (traceOrdinals A b d e)) ⋏
      ((lt upper projected ⟶ coeff ≐ qzero) ⋏
        (neg (coeff ≐ qzero) ⟶ markedKroneckerDigits A b d e N)))

/-- The trace-law receiver uses open raw index and degree and reads
the actual cell of the marked coefficient table at its given horizon. -/
theorem raw_coefficient_trace_at (D U S r c H i e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c))) (he : Γ ⊢[PRAAx] le e H)
    (trace : Γ ⊢[PRAAx] rawBranchTraceLawsAt D U S r c i e) :
    Γ ⊢[PRAAx] rawCoefficientTraceAt D U S r c H i e := by
  let p := profile S r c
  let d := columnCount p
  let F := familyAt S (succ r) c
  let P := rawFibreMarking D U F d
  let G := diagramPolynomials D P d (length F)
  let A := entry G i
  let b := diagramRadix D d
  let C := fillingPolynomial A b d
  let coefficient := exponentCoefficient C (fillingHorizon A b d) e
  let coeff := cell (coefficientTable G b d (length F) H) i e
  have read : Γ ⊢[PRAAx] coeff ≐ coefficient := coefficient_table_at G b d (length F) H i e hi he
  have supported : Γ ⊢[PRAAx] neg (coeff ≐ qzero) ⟶ coefficientSupported A b d e :=
    .impI (.impI (.impE Prf.hyp1 (read.wk.wk.eqTrans Prf.hyp0)))
  refine read.andI (.andI (.impI ?_) (.andI (.impI ?_) (.impI ?_)))
  · exact .impE trace.andE₁.wk (.impE supported.wk Prf.hyp0)
  · exact read.wk.eqTrans (.impE trace.andE₂.wk Prf.hyp0)
  · exact marked_digits_at_supported_degree D P d (length F) i e hi.wk (.impE supported.wk Prf.hyp0)

/-- The common coefficient horizon of the actual increasing and
raw-marked tables for the source cell. -/
def rawCoefficientHorizon (D U S r c : PTm n) : PTm n :=
  let d := columnCount (profile S r c)
  let F := familyAt S (succ r) c
  let G := diagramPolynomials D (rawFibreMarking D U F d) d (length F)
  commonHorizon (increasingPolynomials D d) G (diagramRadix D d) d (retainedFillingCount D d) (length F)

ipra_subst rawCoefficientHorizon [subst_profile, subst_columnCount, subst_familyAt, ConciseIPRA.PTm.subst_succ,
  subst_diagramPolynomials, subst_rawFibreMarking, subst_length, subst_commonHorizon, subst_increasingPolynomials,
  subst_diagramRadix, subst_retainedFillingCount]

/-- The recoded coefficient at the selected raw index and degree
equals the corresponding interpolation cell of the actual marked grid. -/
def rawGridCoefficientAgreement (D U S r c H i e : PTm n) : Fm PTm n :=
  let d := columnCount (profile S r c)
  let F := familyAt S (succ r) c
  let G := diagramPolynomials D (rawFibreMarking D U F d) d (length F)
  let b := diagramRadix D d
  let N := length F
  recode (cell (coefficientTable G b d N H) i e) ≐
    cell (rightMap (fillingGrid G b d N H) (interpolationMatrix H) N (succ H) (succ H)) i e

/-- The exact shared horizon covers the actual marked buffer.
Interpolation recovers the same selected coefficient cell. -/
theorem raw_grid_coefficient_at (D U S r c i e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c))) (he : Γ ⊢[PRAAx] le e (rawCoefficientHorizon D U S r c)) :
    Γ ⊢[PRAAx] rawGridCoefficientAgreement D U S r c (rawCoefficientHorizon D U S r c) i e := by
  let d := columnCount (profile S r c)
  let F := familyAt S (succ r) c
  let G := diagramPolynomials D (rawFibreMarking D U F d) d (length F)
  let b := diagramRadix D d
  let H := rawCoefficientHorizon D U S r c
  have bound := degree_le_common_right (increasingPolynomials D d) G b d (retainedFillingCount D d) (length F) i hi
  exact coefficients_from_grid_at G b d (length F) H i e hi he bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawCoefficientTrace
