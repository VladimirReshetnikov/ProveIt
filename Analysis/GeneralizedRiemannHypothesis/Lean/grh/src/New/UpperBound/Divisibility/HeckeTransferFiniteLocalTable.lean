import New.UpperBound.Divisibility.HeckeTransferLocalPrefix
import New.UpperBound.Divisibility.MarkedHeckeCharacterResidueCode

/-!
# The exact composed transfer rows in one bounded integral field
-/

noncomputable section

open NumberField Padic Module

namespace New.Data

variable {P : Parameters} {D : Data P} {l : FinPlace D.E} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

/-- Read one marked place and one live stage in the prescribed
place-by-stage array order. The recurrence never consults overflow. -/
def markedHeckeTransferAtStage {A : Type*} [Zero A]
    (a : Fin (Fintype.card (Λ × Fin D.m)) → A) (hl : l ∈ Λ) (e : ℕ) : A :=
  if he : e < D.m then a (Fintype.equivFin (Λ × Fin D.m) (⟨l, hl⟩, ⟨e, he⟩)) else 0

def heckeTransferIntegralEmbedding (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    integralClosure ℤ_[p] L →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp
    (L.val.toRingHom.comp (integralClosure ℤ_[p] L).val.toRingHom)

/-- One bounded integral character array supplies all the original
scaled Hecke transfer rows for marked places and live stages. The same
input and multiplication words still have their exact residue digits, along
with the coordinates of the integral-ring unit. -/
theorem IsMarked.exists_finiteLocalHeckeTransfer (hΛ : D.IsMarked Λ)
    (ϑ : D.TameChar) (k : ℕ) (hk : 0 < k) :
    let m := Fintype.card (Λ × Fin D.m)
    let B := 2 * D.f * D.chainHeckeCharacterExponentBound ϑ ^ m
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ B ∧
      ∃ (a : Fin m → integralClosure ℤ_[p] L) (values products unit : ℕ),
        values < (p^k)^(m*B) ∧ unit < (p^k)^B ∧ products < (p^k)^(B^3) ∧
        products = padicResidueTableWord L k ∧
        (∀ t : Fin (finrank ℚ_[p] L),
          (unit / (p^k)^t.val) % p^k = (padicResidueCoordinates L k 1 t).val) ∧
        (∀ i (t : Fin (finrank ℚ_[p] L)),
          (values / (p^k)^(t.val + finrank ℚ_[p] L * i.val)) % p^k =
            (padicResidueCoordinates L k (a i) t).val) ∧
        ∀ (l : FinPlace D.E) (hl : l ∈ Λ) (halfDeg j : ℕ), j < D.m →
          (D.heckeTransferPrefixOver l p halfDeg (markedHeckeTransferAtStage a hl) j).map
              (heckeTransferIntegralEmbedding L) =
            (hΛ.heckeTransferCoefficientPrefix hl ϑ halfDeg j).map (fun (c : embValRing) ↦ ιₚ (c : ℂ)) := by
  obtain ⟨L, hFinite, hDegree, a, values, products, hValues, hProducts, hTable, hRead, hDigits⟩ :=
    hΛ.exists_residueCode_for_markedHeckeTransferCharacters ϑ k hk
  let one (_ : Fin 1) : integralClosure ℤ_[p] L := 1
  let unit := vacuumSampleResidueWord L k one
  let B := 2 * D.f * D.chainHeckeCharacterExponentBound ϑ ^ Fintype.card (Λ × Fin D.m)
  have hUnit : unit < (p^k)^B := by
    simpa only [unit, one_mul] using vacuumSampleResidueWord_lt L k B hk hDegree one
  have hUnitDigits (t : Fin (finrank ℚ_[p] L)) :
      (unit / (p^k)^t.val) % p^k = (padicResidueCoordinates L k 1 t).val := by
    simpa [unit, one] using vacuumSampleResidueWord_digit L k one 0 t
  refine ⟨L, hFinite, hDegree, a, values, products, unit, hValues, hUnit, hProducts, hTable,
    hUnitDigits, hDigits, ?_⟩
  intro l hl halfDeg j hj
  apply hΛ.map_heckeTransferPrefixOver_eq_original
  intro e he
  have hLive := he.trans_lt hj
  rw [markedHeckeTransferAtStage, dite_eq_left hLive]
  let i := Fintype.equivFin (Λ × Fin D.m) (⟨l, hl⟩, ⟨e, hLive⟩)
  change (((a i : L) : PadicAlgCl p) : ℂ_[p]) = _
  simpa only [i, markedHeckeTransferCharacters, Equiv.symm_apply_apply] using hRead i

end New.Data
