import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceComputedMarkingTableLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceDiagram

/-!
# Trace laws of the selected computed source marking

Transfer the literal diagram width to the object profile's column
count. One decoded table branch supplies both trace laws, in each
case with the degree quantified inside iPRA.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingTrace

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open TerminalBorderingColumns (columnCount exponentRadix)
open TerminalBorderingProjectedExponent (topChoices upperRowCode)
open TerminalDiagramRadix (diagramRadix diagramLabelCount)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingMarkedPairedRows (markedSourceRows subst_markedSourceRows)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)
open TerminalFillingRowProjection (degreeRowProjection)
open TerminalFillingSourceRowProjection (sourceRowLayout subst_sourceRowLayout traceOrdinals)
open TerminalFillingSupportTrace (coefficientSupported)
open TerminalFillingTraceDiagram (marked_degree_top_choices marked_coefficient_above_projection_zero)
open TerminalInterlacingWords (interlacingWords)
open TerminalSourceDiagram (PrefixDiagram sourceDiagramCode)
open TerminalSourceDiagramPairedRows (sourceFibreRows)
open TerminalSourceDiagramComputedRows (CertifiedProfile computedFamily)
open TerminalSourceDiagramComputedBasis (computedCodes computedPrefixMarking)
open TerminalSourceComputedMarkingLayout (computedMarkingProfile computed_marking_column_count)
open TerminalSourceComputedMarkingTableLayout (computed_marking_layout_at_table_branch)
open TerminalSourceFamilyTable (restoreRows familyTable childTable)
open TerminalSourceFamilyBranchLookup (memberBranch)
open TerminalSourceFamilyShapeReading (packedShape)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n k : ℕ} {Γ : List (Fm PTm k)}
variable {Row Colour : Type} {m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

/-- Move the compiled polynomial and global row tables together along
an object equality of diagram widths. -/
theorem marked_source_layout_width (D P U d d' C i p w u : PTm k)
    (width : Γ ⊢[PRAAx] d ≐ d')
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P d C) i)
      (markedSourceRows D P U d i) p w u) :
    Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P d' C) i)
      (markedSourceRows D P U d' i) p w u := by
  let F : Fm PTm (k+1) :=
    sourceRowLayout (entry (diagramPolynomials (Syn.shift D) (Syn.shift P) (var 0) (Syn.shift C)) (Syn.shift i))
      (markedSourceRows (Syn.shift D) (Syn.shift P) (Syn.shift U) (var 0) (Syn.shift i))
      (Syn.shift p) (Syn.shift w) (Syn.shift u)
  have old : Γ ⊢[PRAAx] F.subst (Syn.inst d) := by
    ipra_simpa_inst [F, subst_sourceRowLayout, subst_entry, subst_markedSourceRows, subst_diagramPolynomials] using layout
  have same (a : Fin (k+1)) : Γ ⊢[PRAAx] Syn.inst d a ≐ Syn.inst d' a := by
    refine Fin.cases ?_ (fun b => ?_) a
    · simpa only [Syn.inst_zero] using width
    · simp only [Syn.inst_succ]
      exact .eqRefl _
  have result := Prf.eqSubst F (Syn.inst d) (Syn.inst d') same old
  ipra_simpa_inst [F, subst_sourceRowLayout, subst_entry, subst_markedSourceRows, subst_diagramPolynomials] using result

/-- Both trace conclusions at each possible coefficient degree of
the actual diagram product for one chosen branch. -/
def markingTraceLaws (D P C i p w u : PTm k) : Fm PTm k :=
  let D' := Syn.shift D
  let P' := Syn.shift P
  let C' := Syn.shift C
  let i' := Syn.shift i
  let p' := Syn.shift p
  let w' := Syn.shift w
  let u' := Syn.shift u
  let e : PTm (k+1) := var 0
  let d := columnCount p'
  let F := entry (diagramPolynomials D' P' d C') i'
  let b := diagramRadix D' d
  let projected := degreeRowProjection b e (diagramLabelCount D') u' (exponentRadix p')
  let upper := upperRowCode p' w'
  .all ((coefficientSupported F b d e ⟶ (projected ≐ upper) ⟶ topChoices p' w' (traceOrdinals F b d e)) ⋏
    (lt upper projected ⟶ exponentCoefficient (fillingPolynomial F b d) (fillingHorizon F b d) e ≐ qzero))

/-- A source layout gives the two object trace conclusions uniformly
in the degree, with the actual diagram compiler supplying the radix
and the label bound. -/
theorem marked_trace_laws (D P C i R p w u : PTm k)
    (hi : Γ ⊢[PRAAx] lt i C)
    (layout : Γ ⊢[PRAAx] sourceRowLayout (entry (diagramPolynomials D P (columnCount p) C) i) R p w u) :
    Γ ⊢[PRAAx] markingTraceLaws D P C i p w u := by
  unfold markingTraceLaws
  refine .allI ?_
  have hi' := Order.shift_lt hi
  have layout' : Γ.map Fm.shift ⊢[PRAAx] sourceRowLayout
      (entry (diagramPolynomials (Syn.shift D) (Syn.shift P) (columnCount (Syn.shift p)) (Syn.shift C)) (Syn.shift i))
      (Syn.shift R) (Syn.shift p) (Syn.shift w) (Syn.shift u) := by
    simpa only [Fm.shift, Syn.shift, subst_sourceRowLayout, subst_diagramPolynomials, subst_entry,
      TerminalBorderingColumns.subst_columnCount] using layout.shift
  refine .andI (.impI (.impI ?_)) (.impI ?_)
  · exact marked_degree_top_choices (Syn.shift D) (Syn.shift P) (Syn.shift C) (Syn.shift i) (Syn.shift R)
      (Syn.shift p) (Syn.shift w) (Syn.shift u) (var 0) hi'.wk.wk Prf.hyp0.wk layout'.wk.wk Prf.hyp0
  · exact marked_coefficient_above_projection_zero (Syn.shift D) (Syn.shift P) (Syn.shift C) (Syn.shift i) (Syn.shift R)
      (Syn.shift p) (Syn.shift w) (Syn.shift u) (var 0) hi'.wk layout'.wk Prf.hyp0

/-- The actual selected marking has both object trace laws for all
degrees at the same live raw table index and its computed branch. -/
theorem computed_marking_trace_laws_at_table_branch
    {A : PrefixDiagram Row Colour (n+1) m colour colourAt} (B : CertifiedProfile A)
    (i : Fin (computedCodes B).card) :
    ∃ t : ℕ,
      let S := packedShape B.shape
      let p := computedMarkingProfile B n
      let w := entry (interlacingWords p) (memberBranch p (restoreRows S (num n))
        (childTable (familyTable S (num n)) p) (num t))
      (([] : List (Fm PTm 0)) ⊢[PRAAx] lt (num t) (length (computedFamily B))) ∧
      (([] : List (Fm PTm 0)) ⊢[PRAAx] markingTraceLaws (sourceDiagramCode A) (computedPrefixMarking B)
        (num (computedCodes B).card) (num i.val) p w (num n)) := by
  obtain ⟨t, live, layout⟩ := computed_marking_layout_at_table_branch B i
  refine ⟨t, live, ?_⟩
  let S := packedShape B.shape
  let p := computedMarkingProfile B n
  let w := entry (interlacingWords p) (memberBranch p (restoreRows S (num n))
    (childTable (familyTable S (num n)) p) (num t))
  have compiled := marked_source_layout_width (sourceDiagramCode A) (computedPrefixMarking B) (sourceFibreRows A) (num m)
    (columnCount p) (num (computedCodes B).card) (num i.val) p w (num n)
    (computed_marking_column_count B n).eqSymm layout
  exact marked_trace_laws (sourceDiagramCode A) (computedPrefixMarking B) (num (computedCodes B).card) (num i.val)
    (markedSourceRows (sourceDiagramCode A) (computedPrefixMarking B) (sourceFibreRows A) (columnCount p) (num i.val))
    p w (num n) (num_lt i.isLt) compiled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceComputedMarkingTrace
