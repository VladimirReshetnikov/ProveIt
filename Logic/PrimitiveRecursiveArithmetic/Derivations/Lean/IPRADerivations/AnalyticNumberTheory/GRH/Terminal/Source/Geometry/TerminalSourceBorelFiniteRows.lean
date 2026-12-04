import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceBorelCoefficient

/-!
# Identify the global row model with the original finite source module

The supported semi-invariants on global row ordinals are exactly the
renaming of the source semi-invariants on `Fin n`. Extending an array by
zero rows commutes with the original upper triangular column action.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelFiniteRows

open_ipra exports
open MvPolynomial
open TerminalSourceBorel (borelMul nabla mem_nabla)
open TerminalSourceBorelRows (eraseRows keptPolynomials mem_keptPolynomials rename_mem_nabla)
open TerminalSourceBorelCoefficient (sourceSpace compiled_family_span_eq_source_space)
open TerminalSourceBorelWeights (sourceWeight)
open TerminalRecursiveSourceFamily (SourceShape rowColour assignment)
open TerminalRecursiveSourceProducts (sourceProduct)
open TerminalSourceFamilyShapeReading (ProfileValid packedShape packedHeight)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceFamilyStageReading (WordMember)
open scoped BigOperators Fm

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 260000

variable {R : Type} [CommRing R]

/-- Use the original global row numeral for a finite row variable. -/
def finiteVariables (n : ℕ) (v : Fin n × ℕ) : ℕ × ℕ := (v.1.val, v.2)

private def extendRows (n : ℕ) {A : Type} [Zero A] (y : Fin n × ℕ → A) (v : ℕ × ℕ) : A :=
  if h : v.1 < n then y (⟨v.1, h⟩, v.2) else 0

private def restrictRows (n : ℕ) :
    MvPolynomial (ℕ × ℕ) R →ₐ[R] MvPolynomial (Fin n × ℕ) R :=
  aeval (extendRows n (MvPolynomial.X (R := R)))

private theorem rename_restrict (n : ℕ) :
    (rename (R := R) (finiteVariables n)).comp (restrictRows n) =
      eraseRows R (fun a : ℕ => a < n) := by
  apply algHom_ext
  rintro ⟨a, i⟩
  by_cases ha : a < n <;> simp [restrictRows, extendRows, finiteVariables, eraseRows, ha]

private theorem erase_finite_rename (n : ℕ) :
    (eraseRows R (fun a : ℕ => a < n)).comp (rename (R := R) (finiteVariables n)) =
      rename (finiteVariables n) := by
  apply algHom_ext
  rintro ⟨a, i⟩
  simp [finiteVariables, eraseRows, a.isLt]

private theorem restriction_eval (n : ℕ) {A : Type} [CommRing A] [Algebra R A]
    (y : Fin n × ℕ → A) (f : MvPolynomial (ℕ × ℕ) R) :
    aeval y (restrictRows n f) = aeval (extendRows n y) f := by
  have maps : (aeval (R := R) y).comp (restrictRows n) = aeval (R := R) (extendRows n y) := by
    apply algHom_ext
    rintro ⟨a, i⟩
    by_cases ha : a < n <;> simp [restrictRows, extendRows, ha]
  exact DFunLike.congr_fun maps f

private theorem restriction_nabla (S : SourceShape) (n : ℕ) (H : PTm 0)
    (f : MvPolynomial (ℕ × ℕ) R) (hf : f ∈ nabla R (rowColour S) (sourceWeight S H)) :
    restrictRows n f ∈ nabla R (rowColour S ∘ Fin.val : Fin n → ℕ) (sourceWeight S H) := by
  rw [mem_nabla] at hf ⊢
  intro A _ _ b y
  rw [restriction_eval, restriction_eval]
  have action :
      extendRows n (borelMul (rowColour S ∘ Fin.val) b y) =
        borelMul (rowColour S) b (extendRows n y) := by
    funext v
    rcases v with ⟨a, j⟩
    by_cases ha : a < n <;> simp [extendRows, borelMul, ha]
  rw [action]
  exact hf A b (extendRows n y)

/-- The original finite source submodule renames onto precisely the
supported global-row source submodule. -/
theorem source_space_eq_finite_nabla (S : SourceShape) (n : ℕ) (H : PTm 0) :
    sourceSpace R S n H =
      Submodule.map (rename (R := R) (finiteVariables n)).toLinearMap
        (nabla R (rowColour S ∘ Fin.val : Fin n → ℕ) (sourceWeight S H)) := by
  apply _root_.le_antisymm
  · intro f hf
    refine Submodule.mem_map.mpr ⟨restrictRows n f, restriction_nabla S n H f hf.1, ?_⟩
    change ((rename (finiteVariables n)).comp (restrictRows n)) f = f
    rw [rename_restrict]
    exact (mem_keptPolynomials _ _).1 hf.2
  · rintro f hf
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
    refine ⟨rename_mem_nabla (fun a : Fin n => a.val) (fun _ => rfl) hg, ?_⟩
    exact (mem_keptPolynomials _ _).2 (DFunLike.congr_fun (erase_finite_rename (R := R) n) g)

/-- The actual compiled family spans the renamed original finite source submodule. -/
theorem compiled_family_span_eq_finite_nabla (S : SourceShape) (n : ℕ) (H : PTm 0)
    (h : ProfileValid S H) :
    Submodule.span R (Set.range
      fun i : {v // WordMember assignment
        (familyAt (packedShape S) (num n) (packedHeight S H)) v} =>
        sourceProduct R S H (num i.val)) =
      Submodule.map (rename (R := R) (finiteVariables n)).toLinearMap
        (nabla R (rowColour S ∘ Fin.val : Fin n → ℕ) (sourceWeight S H)) :=
  (compiled_family_span_eq_source_space R S n H h).trans (source_space_eq_finite_nabla S n H)

end

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceBorelFiniteRows
