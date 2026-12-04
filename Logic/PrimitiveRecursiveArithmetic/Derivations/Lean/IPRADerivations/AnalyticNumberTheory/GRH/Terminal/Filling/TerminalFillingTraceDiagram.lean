import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceRowProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramRadix

/-!
# Numerical trace bounds from the actual diagram compiler

The compiler fixes a common variable-label bound and derives a radix
from the original column heights. Every retained trace of a selected
filling uses those bounds, independently of the selected degree.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingTraceDiagram

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open TerminalFillingProductAction (height)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalDiagramRadix (diagramDegree diagramRadix diagramLabelCount subst_diagramLabelCount
  marked_column_height marked_degree_eq marked_label_lt_count)
open TerminalFillingPolynomialMinor (selectedLabelWord selected_label_at)
open TerminalFillingSupportTrace (traceWord coefficientSupported)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (factorLabels subst_factorLabels factorHeight subst_factorHeight
  traceLabelsBound traceHeightSum full_trace_height_sum)
open TerminalFillingRowProjection (degreeRowProjection)
open TerminalFillingSourceRowProjection (sourceRowLayout traceOrdinals supported_degree_is_projected_row_code supported_degree_top_choices
  coefficient_above_row_projection_zero)
open TerminalBorderingColumns (columnCount exponentRadix)
open TerminalBorderingProjectedExponent (projectedRowCode upperRowCode topChoices)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 240000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The trace total height of the actual marked filling is the
original diagram degree. -/
theorem marking_trace_height (D P d C i : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] traceHeightSum (entry (diagramPolynomials D P d C) i) d d ≐ diagramDegree D d :=
  (full_trace_height_sum _ _).eqTrans (marked_degree_eq D P d C i hi)

/-- The common diagram radix exceeds the number of entries of the
marked filling's trace. -/
theorem marking_trace_radix_bound (D P d C i : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] le (traceHeightSum (entry (diagramPolynomials D P d C) i) d d) (succ (diagramDegree D d)) :=
  le_congr (marking_trace_height D P d C i hi).eqSymm (.eqRefl _) (le_succ_self _)

private theorem marked_factor_labels_bound (D P d C i b e k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C) (hk : Γ ⊢[PRAAx] lt k d) :
    let F := entry (diagramPolynomials D P d C) i
    Γ ⊢[PRAAx] labelRange (factorLabels F b d e k) (factorHeight F d k) (diagramLabelCount D) := by
  intro F
  unfold labelRange
  refine .allI (.impI ?_)
  let D' := Syn.shift D
  let P' := Syn.shift P
  let d' := Syn.shift d
  let C' := Syn.shift C
  let i' := Syn.shift i
  let b' := Syn.shift b
  let e' := Syn.shift e
  let k' := Syn.shift k
  let F' := entry (diagramPolynomials D' P' d' C') i'
  let j := monus d' (succ k')
  let E := fstT (entry F' j)
  let m := sndT (entry F' j)
  let W := wordCode m (traceWord F' b' d' e' k')
  let c : PTm (n+1) := var 0
  let Δ := lt c m :: Γ.map Fm.shift
  have hks : Δ ⊢[PRAAx] lt k' d' := (Order.shift_lt (Γ := Γ) hk).wk
  have his : Δ ⊢[PRAAx] lt i' C' := (Order.shift_lt (Γ := Γ) hi).wk
  have hj : Δ ⊢[PRAAx] lt j d' := Common.monus_succ_lt d' k' hks
  have hc : Δ ⊢[PRAAx] lt c m := Prf.hyp0
  have hr := digit_bound m W c hc
  have heights : Δ ⊢[PRAAx] m ≐ height (entry D' j) := marked_column_height D' P' d' C' i' j his hj
  have bound := marked_label_lt_count D' P' d' C' i' j (digit m W c) c his hj
    (lt_congr (.eqRefl _) heights hr) (lt_congr (.eqRefl _) heights hc)
  have code := selected_label_at E m W m c hc
  simp only [F, Syn.shift, subst_diagramPolynomials, subst_entry, subst_factorLabels,
    subst_factorHeight, subst_diagramLabelCount]
  change Δ ⊢[PRAAx] lt (entry (selectedLabelWord E m W m) c) (diagramLabelCount D')
  exact lt_congr code.eqSymm (.eqRefl (diagramLabelCount D')) bound

/-- All selected labels in every trace of the actual marked filling
lie below the diagram's original label cap. -/
theorem marking_trace_labels_bound (D P d C i b e : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] traceLabelsBound (entry (diagramPolynomials D P d C) i) b d e (diagramLabelCount D) := by
  unfold traceLabelsBound
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  simpa only [Δ, Syn.shift, subst_diagramPolynomials, subst_entry, subst_diagramLabelCount] using
    marked_factor_labels_bound (Γ := Δ) (Syn.shift D) (Syn.shift P) (Syn.shift d) (Syn.shift C) (Syn.shift i)
      (Syn.shift b) (Syn.shift e) (var 0) (Order.shift_lt hi).wk Prf.hyp0

/-- For an actual compiled marking, the diagram code supplies the
radix bound and the label range used in the row-projection identity. -/
theorem marked_degree_is_projected_row_code (D P C i R p w u e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C)
    (support : Γ ⊢[PRAAx] coefficientSupported (entry (diagramPolynomials D P (columnCount p) C) i)
      (diagramRadix D (columnCount p)) (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P (columnCount p) C) i) R p w u) :
    let d := columnCount p
    let F := entry (diagramPolynomials D P d C) i
    let b := diagramRadix D d
    Γ ⊢[PRAAx] degreeRowProjection b e (diagramLabelCount D) u (exponentRadix p) ≐
      projectedRowCode p w (traceOrdinals F b d e) := by
  intro d F b
  let T := succ (diagramDegree D d)
  have range := marking_trace_labels_bound D P d C i b e hi
  exact supported_degree_is_projected_row_code F R p w u e (diagramLabelCount D) T support layout range
    (marking_trace_radix_bound D P d C i hi)

/-- At the interlacing upper exponent, the retained words found in a
compiled marking choose the last position of each restored row. -/
theorem marked_degree_top_choices (D P C i R p w u e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C)
    (support : Γ ⊢[PRAAx] coefficientSupported (entry (diagramPolynomials D P (columnCount p) C) i)
      (diagramRadix D (columnCount p)) (columnCount p) e)
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P (columnCount p) C) i) R p w u)
    (atTop : Γ ⊢[PRAAx] degreeRowProjection (diagramRadix D (columnCount p)) e (diagramLabelCount D)
      u (exponentRadix p) ≐ upperRowCode p w) :
    Γ ⊢[PRAAx] topChoices p w (traceOrdinals (entry (diagramPolynomials D P (columnCount p) C) i)
      (diagramRadix D (columnCount p)) (columnCount p) e) :=
  supported_degree_top_choices _ R p w u e (diagramLabelCount D) (succ (diagramDegree D (columnCount p)))
    support layout (marking_trace_labels_bound D P (columnCount p) C i _ e hi)
    (marking_trace_radix_bound D P (columnCount p) C i hi) atTop

/-- A coefficient of the actual compiled marking vanishes whenever
its row projection exceeds the interlacing bound. -/
theorem marked_coefficient_above_projection_zero (D P C i R p w u e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i C)
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P (columnCount p) C) i) R p w u)
    (above : Γ ⊢[PRAAx] lt (upperRowCode p w) (degreeRowProjection (diagramRadix D (columnCount p)) e
      (diagramLabelCount D) u (exponentRadix p))) :
    let d := columnCount p
    let F := entry (diagramPolynomials D P d C) i
    let b := diagramRadix D d
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e ≐ qzero :=
  coefficient_above_row_projection_zero _ R p w u e (diagramLabelCount D) (succ (diagramDegree D (columnCount p)))
    layout (marking_trace_labels_bound D P (columnCount p) C i _ e hi)
    (marking_trace_radix_bound D P (columnCount p) C i hi) above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingTraceDiagram
