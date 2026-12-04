import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagramLayout

/-! # Identify the indexed source products before and after diagram encoding -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramProducts

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFillingMarkingReading (Height)
open TerminalFillingProductAction (height)
open TerminalFillingSourceBasis (SourceFilling sourceMinorProduct)
open TerminalSourceDiagram (PrefixDiagram Assignment sourceDiagramCode coded_height_at)
open TerminalSourceDiagramLayout (CodeColumns sourceColumn)

open scoped BigOperators

set_option autoImplicit false

variable {Row Colour : Type} {n m : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}

/-- Source fillings with the original numerical column heights. -/
abbrev PrefixFilling (A : PrefixDiagram Row Colour n m colour colourAt) :=
  (j : Fin m) → Fin (A.heights j) → {a // colour a = colourAt j}

private def sourceColumnEquiv : CodeColumns m ≃ Fin m := finCongr (eval_numeral m _)

private theorem box_height (A : PrefixDiagram Row Colour n m colour colourAt) (j : CodeColumns m) :
    termValue (height (entry (sourceDiagramCode A) (num j.val))) Assignment =
      A.heights (sourceColumn j) :=
  (StandardArithmetic.eval_eq Assignment (coded_height_at A (sourceColumn j))).trans (eval_numeral _ _)

/-- Reindex precisely the columns and the box ordinals of a source filling. -/
def prefixFillingEquiv (A : PrefixDiagram Row Colour n m colour colourAt) :
    PrefixFilling A ≃ SourceFilling (sourceDiagramCode A) (num m) Assignment colour
      (fun j => colourAt (sourceColumn j)) :=
  (sourceColumnEquiv.piCongr fun j =>
    Equiv.arrowCongr (finCongr (box_height A j)) (Equiv.refl _)).symm

/-- The product of source prefix minors, using the heights in the input array. -/
noncomputable def prefixMinorProduct (R : Type) [CommRing R]
    (A : PrefixDiagram Row Colour n m colour colourAt) (T : PrefixFilling A) :
    MvPolynomial (Row × ℕ) R :=
  ∏ j : Fin m,
    Matrix.det (Matrix.of fun r (c : Fin (A.heights j)) =>
      MvPolynomial.X (R := R) ((T j r).val, c.val))

theorem prefixFillingEquiv_apply (A : PrefixDiagram Row Colour n m colour colourAt)
    (T : PrefixFilling A) (j : CodeColumns m) (r : Height (sourceDiagramCode A) (num m) Assignment j) :
    prefixFillingEquiv A T j r = T (sourceColumn j) (r.cast (box_height A j)) := by
  rw [prefixFillingEquiv, Equiv.piCongr_symm_apply]
  rfl

private theorem minor_cast (R : Type) [CommRing R] {h H : ℕ} (e : h = H) (T : Fin H → Row) :
    Matrix.det (Matrix.of fun (r c : Fin h) => MvPolynomial.X (R := R) (T (r.cast e), c.val)) =
      Matrix.det (Matrix.of fun (r c : Fin H) => MvPolynomial.X (R := R) (T r, c.val)) := by
  cases e
  rfl

/-- The source polynomial is unchanged by reindexing to the coded diagram. -/
theorem read_prefix_product (R : Type) [CommRing R]
    (A : PrefixDiagram Row Colour n m colour colourAt) (T : PrefixFilling A) :
    sourceMinorProduct R (sourceDiagramCode A) (num m) Assignment (prefixFillingEquiv A T) =
      prefixMinorProduct R A T := by
  classical
  unfold sourceMinorProduct prefixMinorProduct
  calc
    _ = ∏ j : CodeColumns m, Matrix.det (Matrix.of fun r (c : Fin (A.heights (sourceColumn j))) =>
        MvPolynomial.X (R := R) ((T (sourceColumn j) r).val, c.val)) := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [prefixFillingEquiv_apply]
      exact minor_cast R (box_height A j) fun r => (T (sourceColumn j) r).val
    _ = _ := sourceColumnEquiv.prod_comp (fun j : Fin m =>
      Matrix.det (Matrix.of fun r (c : Fin (A.heights j)) =>
        MvPolynomial.X (R := R) ((T j r).val, c.val)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceDiagramProducts
