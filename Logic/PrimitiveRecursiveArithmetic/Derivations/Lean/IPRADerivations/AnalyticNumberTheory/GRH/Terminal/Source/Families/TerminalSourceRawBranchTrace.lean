import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawBranchLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceDiagram

/-!
# Open-index trace laws for the raw source marking

The same actual branch and diagram product determine both the attained
top choices and the coefficients above the branch bound.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawBranchTrace

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalBorderingColumns (columnCount exponentRadix)
open TerminalBorderingProjectedExponent (topChoices upperRowCode)
open TerminalDiagramRadix (diagramRadix diagramLabelCount)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingProductAction (fillingValid)
open TerminalFillingRowProjection (degreeRowProjection)
open TerminalFillingSourceRowProjection (traceOrdinals)
open TerminalFillingSupportTrace (coefficientSupported)
open TerminalFillingTraceDiagram (marked_degree_top_choices marked_coefficient_above_projection_zero)
open TerminalSourceFamilyTable (tableSize profile familyAt)
open TerminalSourceRawFibreMarking (rawFibreMarking)
open TerminalSourceRawFibreCoverage (rawFibreCoverage)
open TerminalSourceRawBranchLayout (tableDiagramShape rawBranchWord raw_branch_layout)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 320000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two trace claims for an actual raw member and coefficient degree. -/
def rawBranchTraceLawsAt (D U S r c i e : PTm n) : Fm PTm n :=
  let p := profile S r c
  let d := columnCount p
  let F := familyAt S (succ r) c
  let P := rawFibreMarking D U F d
  let A := entry (diagramPolynomials D P d (length F)) i
  let b := diagramRadix D d
  let w := rawBranchWord S r c i
  let project := degreeRowProjection b e (diagramLabelCount D) r (exponentRadix p)
  let upper := upperRowCode p w
  ((coefficientSupported A b d e ⟶ (project ≐ upper) ⟶ topChoices p w (traceOrdinals A b d e)) ⋏
    (lt upper project ⟶ exponentCoefficient (fillingPolynomial A b d) (fillingHorizon A b d) e ≐ qzero))

/-- At any open raw member and degree, a supported top projection
chooses the last position of each restored row. Above that projection,
the actual marked product's coefficient vanishes. -/
theorem raw_branch_trace_laws_at (D U S r c i e : PTm n)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (shape : Γ ⊢[PRAAx] tableDiagramShape D U (profile S r c))
    (coverage : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c))) :
    Γ ⊢[PRAAx] rawBranchTraceLawsAt D U S r c i e := by
  let p := profile S r c
  let d := columnCount p
  let F := familyAt S (succ r) c
  let P := rawFibreMarking D U F d
  let w := rawBranchWord S r c i
  let R := markedSourceRows D P U d i
  have layout := raw_branch_layout D U S r c i hc hi valid shape coverage
  refine .andI (.impI (.impI ?_)) (.impI ?_)
  · exact marked_degree_top_choices D P (length F) i R p w r e
      hi.wk.wk Prf.hyp0.wk layout.wk.wk Prf.hyp0
  · exact marked_coefficient_above_projection_zero D P (length F) i R p w r e
      hi.wk layout.wk Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawBranchTrace
