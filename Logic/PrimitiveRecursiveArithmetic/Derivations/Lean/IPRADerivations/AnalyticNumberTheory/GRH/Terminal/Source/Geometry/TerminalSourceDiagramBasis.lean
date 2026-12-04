import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramValidity
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingSourceSpan

/-! # Read a supplied prefix basis in the literal diagram -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramBasis

open_ipra exports
open LeanProofs.ConciseIPRA (TermModel)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFillingDiagramGrid (markedRowsValid)
open TerminalFillingForwardExpansion (diagramMarkingsIndependent diagramIntegerSpan)
open TerminalFillingSourceBasis (SourceFilling sourceMinorProduct sourceFamilyCode)
open TerminalFillingSourceSpan (source_basis_hypotheses)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode)
open TerminalSourceDiagramLayout (sourceColumn sourceCodeLayout)
open TerminalSourceDiagramProducts (PrefixFilling prefixFillingEquiv prefixMinorProduct read_prefix_product)
open TerminalSourceDiagramValidity (source_code_valid source_code_marking_valid)

open scoped BigOperators Fm

set_option autoImplicit false

variable {Row Colour : Type} {n m s : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

/-- Reindex an ordinary finite prefix family at the coded numerical count. -/
def codedPrefixFamily (A : PrefixDiagram Row Colour n m colour colourAt) (T : Fin s → PrefixFilling A)
    (i : Fin (termValue (num s) Assignment)) :
    SourceFilling (sourceDiagramCode A) (num m) Assignment colour (fun j => colourAt (sourceColumn j)) :=
  prefixFillingEquiv A (T (i.cast (eval_numeral s _)))

/-- Code the indexed source basis using the literal diagram and the original count. -/
def prefixBasisCode (A : PrefixDiagram Row Colour n m colour colourAt) (T : Fin s → PrefixFilling A) : PTm 0 :=
  sourceFamilyCode (sourceCodeLayout A) (num s) (codedPrefixFamily A T)

/-- The source basis code passes the literal row guard. -/
theorem prefix_basis_valid (A : PrefixDiagram Row Colour n m colour colourAt) (T : Fin s → PrefixFilling A) :
    naturalTerms.Holds (markedRowsValid (sourceDiagramCode A) (prefixBasisCode A T) (num m) (num s))
      Assignment :=
  source_code_marking_valid A (num s) (codedPrefixFamily A T)

set_option maxHeartbeats 400000 in
/-- Transfer the basis properties through the exact source row and column reindexing. -/
theorem prefix_basis_source_hypotheses (A : PrefixDiagram Row Colour n m colour colourAt)
    (T : Fin s → PrefixFilling A)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i => prefixMinorProduct R A (T i)))
    (span : ∀ V : PrefixFilling A, ∃ a : Fin s → ℤ,
      ∑ i, a i • prefixMinorProduct ℤ A (T i) = prefixMinorProduct ℤ A V) :
    let D := sourceDiagramCode A
    let d : PTm 0 := num m
    let F := codedPrefixFamily A T
    (∀ (R : Type) [CommRing R], LinearIndependent R (fun i => sourceMinorProduct R D d Assignment (F i))) ∧
      (∀ V : SourceFilling D d Assignment colour (fun j => colourAt (sourceColumn j)),
        ∃ a : Fin (termValue (num s) Assignment) → ℤ,
          ∑ i, a i • sourceMinorProduct ℤ D d Assignment (F i) =
            sourceMinorProduct ℤ D d Assignment V) := by
  classical
  let count := finCongr (eval_numeral s Assignment)
  refine ⟨?_, ?_⟩
  · intro R _
    simp only [codedPrefixFamily, read_prefix_product]
    exact (independent R).comp count count.injective
  · intro V
    let U := (prefixFillingEquiv A).symm V
    obtain ⟨a, ha⟩ := span U
    refine ⟨fun i => a (count i), ?_⟩
    calc
      _ = ∑ i, a (count i) • prefixMinorProduct ℤ A (T (count i)) := by
        simp only [codedPrefixFamily, read_prefix_product, count, finCongr_apply]
      _ = prefixMinorProduct ℤ A U :=
        (count.sum_comp (fun i => a i • prefixMinorProduct ℤ A (T i))).trans ha
      _ = _ := by
        simpa only [U, Equiv.apply_symm_apply] using (read_prefix_product ℤ A U).symm

/-- Independence and integral spanning of the finite prefix basis give
exactly the two polynomial hypotheses for the coded certificate. -/
theorem prefix_basis_hypotheses (A : PrefixDiagram Row Colour n m colour colourAt)
    (T : Fin s → PrefixFilling A)
    (independent : ∀ (R : Type) [CommRing R], LinearIndependent R (fun i => prefixMinorProduct R A (T i)))
    (span : ∀ V : PrefixFilling A, ∃ a : Fin s → ℤ,
      ∑ i, a i • prefixMinorProduct ℤ A (T i) = prefixMinorProduct ℤ A V) :
    diagramMarkingsIndependent (sourceDiagramCode A) (prefixBasisCode A T) (num m) (num s) Assignment ∧
      diagramIntegerSpan (sourceDiagramCode A) (prefixBasisCode A T) (num m) (num s) Assignment := by
  obtain ⟨independent', span'⟩ := prefix_basis_source_hypotheses A T independent span
  exact source_basis_hypotheses (sourceCodeLayout A) (source_code_valid A) (num s)
    (codedPrefixFamily A T) independent' span'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramBasis
