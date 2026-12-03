import New.UpperBound.Divisibility.HeckeCharacterPowerBounds
import New.UpperBound.Divisibility.ValuationAtNonSplitPrimes

/-!
# The algebraic source character as a marked local unit
-/

noncomputable section

open NumberField

namespace New.Data

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-- At the marked prime the literal transfer character is a local
unit and has the same finite algebraic relation over the embedding field. -/
theorem IsMarked.chainChar_atUniformizer_unit_and_monic (hΛ : D.IsMarked Λ) {l : FinPlace D.E}
    (hl : l ∈ Λ) (ϑ : D.TameChar) (j : ℕ) :
    let L := IntermediateField.normalClosure ℚ D.E ℂ
    let χ := (D.chainChar ϑ j).baseChange.atUniformizer l
    ‖ιₚ χ‖ = 1 ∧
      ∃ f : Polynomial L, f.Monic ∧ f.natDegree = D.chainHeckeCharacterExponent ϑ ∧
        Polynomial.aeval χ f = 0 :=
  ⟨hΛ.norm_baseChange_atUniformizer hl ϑ j, D.chainChar_atUniformizer_exists_monic ϑ j l⟩

end New.Data
