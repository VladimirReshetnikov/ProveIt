import Lib.General.NumberTheory.FinitePowerCoefficientField
import New.Derivatives.Vacuum.VacuumSampleResidueCode
import New.UpperBound.Divisibility.MarkedHeckeCharacterField

/-!
# One residue field and coordinate word for the marked transfer characters

The marked places and lift stages index the actual finite array of
uniformizer values. The common algebraic exponent bounds the field
for the whole array, and markedness gives local integrality.
-/

noncomputable section

open NumberField Module Padic

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The original finite character array, indexed by the marked place
and by the lift stage numbered from one. -/
def markedHeckeTransferCharacters (Λ : Finset (FinPlace D.E)) (ϑ : D.TameChar) :
    Fin (Fintype.card (Λ × Fin D.m)) → ℂ :=
  fun i ↦
    let t := (Fintype.equivFin (Λ × Fin D.m)).symm i
    (D.chainChar ϑ (t.2.val + 1)).baseChange.atUniformizer t.1.val

/-- The original values for all marked places and stages have one
rational coefficient field of the displayed bounded degree. -/
theorem exists_field_for_markedHeckeTransferCharacters (Λ : Finset (FinPlace D.E))
    (ϑ : D.TameChar) :
    let m := Fintype.card (Λ × Fin D.m)
    let B := 2 * D.f * D.chainHeckeCharacterExponentBound ϑ ^ m
    ∃ K : IntermediateField ℚ ℂ, Module.Finite ℚ K ∧
      finrank ℚ K ≤ B ∧ ∀ i, D.markedHeckeTransferCharacters Λ ϑ i ∈ K := by
  let L := IntermediateField.normalClosure ℚ D.E ℂ
  have hPow (i : Fin (Fintype.card (Λ × Fin D.m))) :
      (D.markedHeckeTransferCharacters Λ ϑ i) ^ D.chainHeckeCharacterExponent ϑ ∈ L :=
    D.chainChar_atUniformizer_pow_mem_normalClosure ϑ _ _
  obtain ⟨K, _, hFinite, hDegree, hMem⟩ :=
    IntermediateField.exists_finiteExtension_of_bounded_powers L
      (D.chainHeckeCharacterExponent_pos ϑ) (D.markedHeckeTransferCharacters Λ ϑ) hPow
  refine ⟨K, hFinite, ?_, hMem⟩
  rw [show Module.finrank ℚ L = 2 * D.f from D.chainHeckeEmbeddingField_finrank] at hDegree
  exact hDegree.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (D.chainHeckeCharacterExponent_le_bound ϑ) _))

variable {D} {p : ℕ} [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}

/-- All actual marked transfer characters have simultaneous integral
coordinates and finite residue readback in the multiplication-table
basis of one field. -/
theorem IsMarked.exists_residueCode_for_markedHeckeTransferCharacters (hΛ : D.IsMarked Λ)
    (ϑ : D.TameChar) (k : ℕ) (hk : 0 < k) :
    let m := Fintype.card (Λ × Fin D.m)
    let B := 2 * D.f * D.chainHeckeCharacterExponentBound ϑ ^ m
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ B ∧
      ∃ (a : Fin m → integralClosure ℤ_[p] L) (values products : ℕ),
        values < (p^k)^(m*B) ∧ products < (p^k)^(B^3) ∧
        products = padicResidueTableWord L k ∧
        (∀ i, (((a i : L) : PadicAlgCl p) : ℂ_[p]) = ιₚ (D.markedHeckeTransferCharacters Λ ϑ i)) ∧
        ∀ i (j : Fin (finrank ℚ_[p] L)),
          (values / (p^k)^(j.val + finrank ℚ_[p] L * i.val)) % p^k =
            (padicResidueCoordinates L k (a i) j).val := by
  let m := Fintype.card (Λ × Fin D.m)
  let B := 2 * D.f * D.chainHeckeCharacterExponentBound ϑ ^ m
  obtain ⟨K, hFinite, hDegree, hMem⟩ := D.exists_field_for_markedHeckeTransferCharacters Λ ϑ
  let y (i : Fin m) : K := ⟨D.markedHeckeTransferCharacters Λ ϑ i, hMem i⟩
  have hNorm (i : Fin m) : ‖(ιₚ.comp (algebraMap K ℂ)) (y i)‖ ≤ 1 := by
    let t := (Fintype.equivFin (Λ × Fin D.m)).symm i
    change ‖ιₚ ((D.chainChar ϑ (t.2.val + 1)).baseChange.atUniformizer t.1.val)‖ ≤ 1
    exact (hΛ.norm_baseChange_atUniformizer t.1.property ϑ (t.2.val + 1)).le
  obtain ⟨L, hFiniteL, hDegreeL, a, hRead⟩ :=
    exists_integral_local_field_repr (ιₚ.comp (algebraMap K ℂ)) y hNorm
  have hBound : finrank ℚ_[p] L ≤ B := hDegreeL.trans hDegree
  exact ⟨L, hFiniteL, hBound, a, vacuumSampleResidueWord L k a, padicResidueTableWord L k,
    vacuumSampleResidueWord_lt L k B hk hBound a, padicResidueTableWord_lt L k B hk hBound,
    rfl, hRead, vacuumSampleResidueWord_digit L k a⟩

end New.Data
