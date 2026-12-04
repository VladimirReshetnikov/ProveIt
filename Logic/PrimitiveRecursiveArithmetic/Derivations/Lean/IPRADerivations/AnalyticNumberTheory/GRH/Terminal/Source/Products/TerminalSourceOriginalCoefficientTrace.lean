import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceOriginalRawTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawCoefficientTrace
import IPRADerivations.Foundations.StructuralRules

/-!
# Original diagram coefficient and digit receiver

Instantiate the original trace theorem at the same object index and
degree used by the literal coefficient table. Both stay quantified
in the final derivation, as does each label digit in the digit law.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceOriginalCoefficientTrace

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ subst_succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (subst_exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalBorderingColumns (columnCount exponentRadix subst_columnCount subst_exponentRadix)
open TerminalBorderingProjectedExponent (subst_topChoices subst_upperRowCode)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix subst_diagramLabelCount)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials)
open TerminalFillingKronecker (subst_weightedCounts)
open TerminalFillingPolynomialProduct (subst_fillingPolynomial subst_fillingHorizon)
open TerminalFillingRowProjection (degreeRowProjection)
open TerminalFillingSourceRowProjection (subst_traceOrdinals)
open TerminalFillingSupportTrace (subst_coefficientSupported)
open TerminalFillingTraceLabelCounts (subst_degreeCounts)
open TerminalSourceDiagram (PrefixDiagram sourceDiagramCode)
open TerminalSourceDiagramComputedRows (CertifiedProfile computedFamily)
open TerminalSourceDiagramComputedSearch (originalCertifiedProfile)
open TerminalSourceDiagramPairedRows (sourceFibreRows)
open TerminalSourceFamilyShapeReading (packedShape packedHeight)
open TerminalSourceFamilyTable (profile familyAt subst_profile)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceOriginalRawTrace (originalRawTrace original_prefix_diagram_raw_trace)
open TerminalSourceRawBranchLayout (subst_rawBranchWord)
open TerminalSourceRawBranchTrace (rawBranchTraceLawsAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientTraceAt raw_coefficient_trace_at rawCoefficientHorizon
  subst_rawCoefficientHorizon rawGridCoefficientAgreement raw_grid_coefficient_at)
open TerminalSourceRawFibreMarking (rawFibreMarking subst_rawFibreMarking)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n m k : ℕ} {Γ : List (Fm PTm k)}
variable {Row Colour : Type} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {A : PrefixDiagram Row Colour (n+1) m colour colourAt}

ipra_subst degreeRowProjection [subst_weightedCounts, subst_degreeCounts, subst_pairT]
ipra_subst rawBranchTraceLawsAt [subst_profile, subst_columnCount, subst_familyAt, subst_succ,
  subst_rawFibreMarking, subst_diagramPolynomials, subst_length, subst_entry, subst_diagramRadix,
  subst_rawBranchWord, subst_degreeRowProjection, subst_diagramLabelCount, subst_exponentRadix,
  subst_upperRowCode, subst_coefficientSupported, subst_topChoices, subst_traceOrdinals,
  subst_exponentCoefficient, subst_fillingPolynomial, subst_fillingHorizon, subst_qzero, subst_lt]

private def liftClosed (t : PTm 0) : PTm k := Syn.subst Fin.elim0 t

private theorem subst_shift_closed (t : PTm 0) {j : ℕ} (σ : Fin 1 → PTm j) :
    Syn.subst σ (Syn.shift t) = liftClosed t := by
  unfold liftClosed Syn.shift
  rw [Syn.subst_subst]
  congr 1
  funext a
  exact a.elim0

private theorem subst_shift_twice_closed (t : PTm 0) {j : ℕ} (σ : Fin 2 → PTm j) :
    Syn.subst σ (Syn.shift (Syn.shift t)) = liftClosed t := by
  rw [Syn.subst_shift]
  exact subst_shift_closed t _

private theorem lift_closed_shift (t : PTm 0) : liftClosed (k := 2) t = Syn.shift (Syn.shift t) := by
  unfold liftClosed Syn.shift
  rw [Syn.subst_subst]
  congr 1
  funext a
  exact a.elim0

private theorem close_index_and_degree (b : PTm 0) (F : Fm PTm 2) (i e : PTm k)
    (h : ([] : List (Fm PTm 0)) ⊢[PRAAx] .all (lt (var 0) (Syn.shift b) ⟶ .all F))
    (hi : Γ ⊢[PRAAx] lt i (liftClosed b)) : Γ ⊢[PRAAx] F.subst ![e,i] := by
  let σ : Fin 0 → PTm k := Fin.elim0
  let atIndex : Fin 1 → PTm k := fun _ => i
  have lifted : Γ ⊢[PRAAx] .all ((lt (var 0) (Syn.shift b) ⟶ .all F).subst (Syn.up σ)) := by
    have p := (h.subst σ).weaken (List.nil_subset Γ)
    simpa only [Fm.subst_all] using p
  have before := lifted.allE i
  have indexMap : (fun a => Syn.subst (Syn.inst i) (Syn.up σ a)) = atIndex := by
    funext a
    fin_cases a
    rfl
  have atI : Γ ⊢[PRAAx] (lt (var 0) (Syn.shift b) ⟶ .all F).subst atIndex := by
    simpa only [Fm.subst_subst, indexMap] using before
  have gate : Γ ⊢[PRAAx] lt i (liftClosed b) ⟶ .all (F.subst (Syn.up atIndex)) := by
    simpa only [Fm.subst_imp, subst_lt, Syn.subst_var, atIndex, subst_shift_closed, Fm.subst_all] using atI
  have read := (.impE gate hi : Γ ⊢[PRAAx] .all (F.subst (Syn.up atIndex))).allE e
  have evalMap : (fun a => Syn.subst (Syn.inst e) (Syn.up atIndex a)) = ![e,i] := by
    funext a
    fin_cases a
    · rfl
    · change Syn.subst (Syn.inst e) (Syn.shift i) = i
      simp only [Syn.subst_inst_shift]
  simpa only [Fm.subst_subst, evalMap] using read

/-- Read the original object trace theorem at arbitrary object terms,
preserving the same lifted diagram and the same shared table. -/
private theorem original_raw_trace_at (B : CertifiedProfile A)
    (certificate : ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawTrace B) (i e : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (liftClosed (length (computedFamily B)))) :
    Γ ⊢[PRAAx] rawBranchTraceLawsAt (liftClosed (sourceDiagramCode A)) (liftClosed (sourceFibreRows A))
      (liftClosed (packedShape B.shape)) (num n) (liftClosed (packedHeight B.shape B.heights)) i e := by
  let F : Fm PTm 2 := rawBranchTraceLawsAt (Syn.shift (Syn.shift (sourceDiagramCode A)))
    (Syn.shift (Syn.shift (sourceFibreRows A))) (Syn.shift (Syn.shift (packedShape B.shape)))
    (num n) (Syn.shift (Syn.shift (packedHeight B.shape B.heights))) (var 1) (var 0)
  have h := close_index_and_degree (length (computedFamily B)) F i e certificate hi
  simpa only [F, subst_rawBranchTraceLawsAt, subst_shift_twice_closed, PTm.subst_num, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- The literal common horizon of the increasing and raw-marked
coefficient tables of the original source diagram. -/
def originalRawCoefficientHorizon (B : CertifiedProfile A) : PTm 0 :=
  rawCoefficientHorizon (sourceDiagramCode A) (sourceFibreRows A) (packedShape B.shape)
    (num n) (packedHeight B.shape B.heights)

/-- At every selected raw table index and coefficient degree in the
common horizon, the actual marked coefficient and all its Kronecker
digits obey the original branch trace comparison. -/
def originalRawCoefficientTrace (B : CertifiedProfile A) : Fm PTm 0 :=
  let D := liftClosed (k := 2) (sourceDiagramCode A)
  let U := liftClosed (k := 2) (sourceFibreRows A)
  let S := liftClosed (k := 2) (packedShape B.shape)
  let c := liftClosed (k := 2) (packedHeight B.shape B.heights)
  let H := liftClosed (k := 2) (originalRawCoefficientHorizon B)
  .all (lt (var 0) (Syn.shift (length (computedFamily B))) ⟶
    .all (le (var 0) H ⟶ rawCoefficientTraceAt D U S (num n) c H (var 1) (var 0)))

theorem original_raw_coefficient_trace (B : CertifiedProfile A)
    (certificate : ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawTrace B) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawCoefficientTrace B := by
  unfold originalRawCoefficientTrace
  refine .allI (.impI (.allI (.impI ?_)))
  let D := liftClosed (k := 2) (sourceDiagramCode A)
  let U := liftClosed (k := 2) (sourceFibreRows A)
  let S := liftClosed (k := 2) (packedShape B.shape)
  let c := liftClosed (k := 2) (packedHeight B.shape B.heights)
  let H := liftClosed (k := 2) (originalRawCoefficientHorizon B)
  let Δ : List (Fm PTm 2) :=
    [le (var 0) H, (lt (var 0) (Syn.shift (length (computedFamily B)))).shift]
  have hi : Δ ⊢[PRAAx] lt (var 1) (liftClosed (length (computedFamily B))) := by
    have h : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift (length (computedFamily B)))).shift := Prf.hyp1
    simpa only [lift_closed_shift, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one] using h
  have live : Δ ⊢[PRAAx] lt (var 1) (length (familyAt S (succ (num n)) c)) := by
    simp only [S, c, lift_closed_shift, computedFamily, Syn.shift, subst_length, subst_familyAt, PTm.subst_num] at hi ⊢
    exact hi
  exact raw_coefficient_trace_at D U S (num n) c H (var 1) (var 0) live Prf.hyp0
    (original_raw_trace_at B certificate (var 1) (var 0) hi)

/-- The original diagram alone supplies the quantified comparison
for its actual shared marked coefficient table. -/
theorem original_prefix_diagram_raw_coefficient_trace (A : PrefixDiagram Row Colour (n+1) m colour colourAt) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawCoefficientTrace (originalCertifiedProfile A) :=
  original_raw_coefficient_trace (originalCertifiedProfile A) (original_prefix_diagram_raw_trace A)

/-- The original trace laws and the determinant-grid comparison hold
at the same selected index and degree in the literal common horizon. -/
def originalRawGridCoefficientTrace (B : CertifiedProfile A) : Fm PTm 0 :=
  let D := liftClosed (k := 2) (sourceDiagramCode A)
  let U := liftClosed (k := 2) (sourceFibreRows A)
  let S := liftClosed (k := 2) (packedShape B.shape)
  let c := liftClosed (k := 2) (packedHeight B.shape B.heights)
  let H := liftClosed (k := 2) (originalRawCoefficientHorizon B)
  .all (lt (var 0) (Syn.shift (length (computedFamily B))) ⟶
    .all (le (var 0) H ⟶
      (rawCoefficientTraceAt D U S (num n) c H (var 1) (var 0) ⋏
        rawGridCoefficientAgreement D U S (num n) c H (var 1) (var 0))))

theorem original_raw_grid_coefficient_trace (B : CertifiedProfile A)
    (certificate : ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawCoefficientTrace B) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawGridCoefficientTrace B := by
  unfold originalRawGridCoefficientTrace
  unfold originalRawCoefficientTrace at certificate
  refine .allI (.impI (.allI (.impI ?_)))
  let D := liftClosed (k := 2) (sourceDiagramCode A)
  let U := liftClosed (k := 2) (sourceFibreRows A)
  let S := liftClosed (k := 2) (packedShape B.shape)
  let c := liftClosed (k := 2) (packedHeight B.shape B.heights)
  let H := liftClosed (k := 2) (originalRawCoefficientHorizon B)
  let index := lt (var 0) (Syn.shift (length (computedFamily B)))
  let Δ : List (Fm PTm 2) := [le (var 0) H, index.shift]
  have across : [index] ⊢[PRAAx] .all
      (le (var 0) H ⟶ rawCoefficientTraceAt D U S (num n) c H (var 1) (var 0)) :=
    .impE certificate.allOpen.wk Prf.hyp0
  have coefficient : Δ ⊢[PRAAx] rawCoefficientTraceAt D U S (num n) c H (var 1) (var 0) :=
    .impE across.allOpen.wk Prf.hyp0
  refine coefficient.andI ?_
  have hi : Δ ⊢[PRAAx] lt (var 1) (length (familyAt S (succ (num n)) c)) := by
    have h : Δ ⊢[PRAAx] index.shift := Prf.hyp1
    simp only [index, S, c, lift_closed_shift, Fm.shift, subst_lt, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one,
      computedFamily, subst_length, subst_familyAt, PTm.subst_num] at h ⊢
    exact h
  have horizon : H = rawCoefficientHorizon D U S (num n) c := by
    simp only [D, U, S, c, H, originalRawCoefficientHorizon, liftClosed, subst_rawCoefficientHorizon, PTm.subst_num]
  have he : Δ ⊢[PRAAx] le (var 0) H := Prf.hyp0
  change Δ ⊢[PRAAx] rawGridCoefficientAgreement D U S (num n) c H (var 1) (var 0)
  rw [horizon] at he ⊢
  exact raw_grid_coefficient_at D U S (num n) c (var 1) (var 0) hi he

/-- Interpolate the original marked determinant grid at the same
live raw index and degree as the original coefficient trace. -/
theorem original_prefix_diagram_raw_grid_coefficient_trace (A : PrefixDiagram Row Colour (n+1) m colour colourAt) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] originalRawGridCoefficientTrace (originalCertifiedProfile A) :=
  original_raw_grid_coefficient_trace (originalCertifiedProfile A) (original_prefix_diagram_raw_coefficient_trace A)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceOriginalCoefficientTrace
