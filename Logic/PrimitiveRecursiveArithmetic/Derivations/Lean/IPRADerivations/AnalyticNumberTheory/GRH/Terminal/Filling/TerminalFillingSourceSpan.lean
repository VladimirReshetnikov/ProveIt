import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalDiagramCertificateNumerals

/-!
# Transfer the source span to the original increasing fillings

Decode each retained filling and read it as one of the source fillings
in the prescribed variable array. Renaming the source integer expansion
then gives the actual expansion needed by the coefficient certificate.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceSpan

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open StandardArithmetic (holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalDiagramRadix (diagramRadix)
open TerminalDiagramCertificateNumerals (prove_diagram_certificate_at_numerals)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)
open TerminalFillingDiagramRows
  (diagram_row_at increasingFillings decodedFilling decoded_valid increasing_filling_at)
open TerminalFillingForwardExpansion (diagramIntegerSpan diagramMarkingsIndependent)
open TerminalFillingIntegralReading (markingOver)
open TerminalFillingMarkingReading (Columns Height Rows Filling)
open TerminalFillingMinorAction (selection_in_at)
open TerminalFillingProductAction (fillingValid dimension height retainedFillingCount)
open TerminalFillingSourceBasis
  (SourceLayout SourceFilling sourceFillingRows sourceFamilyCode sourceMinorProduct read_source_marking
    read_source_marking_from_rows source_marking_independent)

open scoped Fm BigOperators

set_option autoImplicit false

variable {k : ℕ} {Row Colour : Type} {D d : PTm k} {e : Fin k → ℕ}
    {colour : Row → Colour} {colourAt : Columns d e → Colour}

private theorem retained_row_in_range (valid : naturalTerms.Holds (fillingValid D d) e)
    (i : Fin (termValue (retainedFillingCount D d) e)) (j : Columns d e) (r : Height D d e j) :
    termValue (entry (entry (entry (increasingFillings D d) (num i.val)) (num j.val)) (num r.val)) e <
      termValue (dimension (entry D (num j.val))) e := by
  have q : ([] : List (Fm PTm k)) ⊢[PRAAx]
      fillingValid D d ⟶ lt (num i.val) (retainedFillingCount D d) ⟶ lt (num j.val) d ⟶
        lt (num r.val) (height (entry D (num j.val))) ⟶
        lt (entry (entry (entry (increasingFillings D d) (num i.val)) (num j.val)) (num r.val))
          (dimension (entry D (num j.val))) := by
    refine .impI (.impI (.impI (.impI ?_)))
    let Γ : List (Fm PTm k) := [lt (num r.val) (height (entry D (num j.val))), lt (num j.val) d,
      lt (num i.val) (retainedFillingCount D d), fillingValid D d]
    have eq := increasing_filling_at (Γ := Γ) D d (num i.val) Prf.hyp1.wk
    have hx := decoded_valid (Γ := Γ) D d (num i.val) Prf.hyp1.wk.wk
    have hy := diagram_row_at D (decodedFilling D d (num i.val)) d (num j.val) hx Prf.hyp1
    have hz := selection_in_at hy Prf.hyp0
    exact lt_congr (entry_congr (entry_congr eq (.eqRefl _)) (.eqRefl _)).eqSymm (.eqRefl _) hz
  have h (a : PTm k) (x : Fin (termValue a e)) : naturalTerms.Holds (lt (num x.val) a) e :=
    (holds_lt _ _ e).2 (by simpa only [eval_numeral] using x.isLt)
  exact (holds_lt _ _ e).1 (naturalTerms_sound q e (by simp) valid (h (retainedFillingCount D d) i)
    (h d j) (h (height (entry D (num j.val))) r))

/-- Regard each actual retained increasing row as a filling of the source shape. -/
def retainedSourceFilling (layout : SourceLayout D d e colour colourAt)
    (valid : naturalTerms.Holds (fillingValid D d) e)
    (i : Fin (termValue (retainedFillingCount D d) e)) : SourceFilling D d e colour colourAt :=
  fun j r => layout.rows j
    ⟨termValue (entry (entry (entry (increasingFillings D d) (num i.val)) (num j.val)) (num r.val)) e,
      retained_row_in_range valid i j r⟩

set_option maxHeartbeats 350000 in
/-- The integer span of the source basis supplies the exact compiled span for the retained rows. -/
theorem source_marking_integer_span (layout : SourceLayout D d e colour colourAt)
    (valid : naturalTerms.Holds (fillingValid D d) e)
    (count : PTm k) (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (span : ∀ A : SourceFilling D d e colour colourAt, ∃ c : Fin (termValue count e) → ℤ,
      ∑ i, c i • sourceMinorProduct ℤ D d e (T i) = sourceMinorProduct ℤ D d e A) :
    diagramIntegerSpan D (sourceFamilyCode layout count T) d count e := by
  classical
  intro i
  let F := retainedSourceFilling layout valid
  obtain ⟨c, hc⟩ := span (F i)
  refine ⟨c, ?_⟩
  simp_rw [read_source_marking ℤ layout count T]
  have hRows (j : Fin (termValue (retainedFillingCount D d) e)) (x : Columns d e) (r : Height D d e x) :
      termValue (entry (entry (entry (increasingFillings D d) (num j.val)) (num x.val)) (num r.val)) e =
        (sourceFillingRows layout (F j) x r).val := by
    simp only [F, retainedSourceFilling, sourceFillingRows, Equiv.symm_apply_apply]
  change _ = markingOver ℤ (entry (TerminalFillingDiagramRows.diagramPolynomials D
      (increasingFillings D d) d (retainedFillingCount D d)) (num i.val)) d e _
  rw [read_source_marking_from_rows ℤ layout (increasingFillings D d) (retainedFillingCount D d)
    F hRows i]
  simpa only [map_sum, map_smul, AlgHom.toLinearMap_apply] using
    congrArg (MvPolynomial.rename layout.encode).toLinearMap hc

/-- A source basis in the compatible layout supplies both hypotheses of
the existing integral diagram certificate construction. -/
theorem source_basis_hypotheses (layout : SourceLayout D d e colour colourAt)
    (valid : naturalTerms.Holds (fillingValid D d) e)
    (count : PTm k) (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i => sourceMinorProduct R D d e (T i)))
    (span : ∀ A : SourceFilling D d e colour colourAt, ∃ c : Fin (termValue count e) → ℤ,
      ∑ i, c i • sourceMinorProduct ℤ D d e (T i) = sourceMinorProduct ℤ D d e A) :
    diagramMarkingsIndependent D (sourceFamilyCode layout count T) d count e ∧
      diagramIntegerSpan D (sourceFamilyCode layout count T) d count e :=
  ⟨fun R _ => source_marking_independent R layout count T (independent R),
    source_marking_integer_span layout valid count T span⟩

/-- A supplied source basis yields a closed accepted certificate for the
encoded diagram and marking at the fixed numerical assignment. -/
theorem prove_source_basis_certificate_at_numerals (layout : SourceLayout D d e colour colourAt)
    (valid : naturalTerms.Holds (fillingValid D d) e)
    (count : PTm k) (T : Fin (termValue count e) → SourceFilling D d e colour colourAt)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i => sourceMinorProduct R D d e (T i)))
    (span : ∀ A : SourceFilling D d e colour colourAt, ∃ c : Fin (termValue count e) → ℤ,
      ∑ i, c i • sourceMinorProduct ℤ D d e (T i) = sourceMinorProduct ℤ D d e A) :
    let σ : Fin k → PTm 0 := fun i => num (e i)
    let D' := Syn.subst σ D
    let d' := Syn.subst σ d
    let P' := Syn.subst σ (sourceFamilyCode layout count T)
    ∃ U Z : PTm 0, ([] : List (Fm PTm 0)) ⊢[PRAAx]
      diagramCertificateBit D' P' (diagramRadix D' d') d' (Syn.subst σ count) U Z ≐ one := by
  obtain ⟨hI, hS⟩ := source_basis_hypotheses layout valid count T independent span
  exact prove_diagram_certificate_at_numerals D (sourceFamilyCode layout count T) d count e hI hS

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingSourceSpan
