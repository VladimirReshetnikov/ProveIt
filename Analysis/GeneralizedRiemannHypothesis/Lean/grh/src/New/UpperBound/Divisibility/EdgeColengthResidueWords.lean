import New.UpperBound.Divisibility.EdgeColengthCoefficientRing
import New.Derivatives.Vacuum.VacuumSampleResidueCode

/-!
# Bounded residue words for the original edge matrix

Use the source embedding field for every coefficient and one integral
basis for the entire matrix. The matrix word is row-major, with the
basis index varying fastest. Its unit and multiplication words use
the same basis and precision.
-/

noncomputable section

namespace New.Data

open NumberField Module Padic

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {N k r n : ℕ} [NeZero N] {l : FinPlace D.E} {Q : D.Φ → Prop} [DecidablePred Q]
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- The original finite edge matrix has bounded residue words in one
local field of degree at most `2*f`, with exact row and column
readback under the original `p`-adic embedding. -/
theorem exists_edgeColengthResidueWords
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ))
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X
      (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)))
    (hField : ∀ x y : X × I, (T.edgeHeckeMatrix n J 𝓔 x y : ℂ) ∈
      IntermediateField.normalClosure ℚ D.E ℂ)
    (h : ℕ) (hh : 0 < h) :
    let m := Fintype.card (X × I)
    let e := Fintype.equivFin (X × I)
    let index : Fin m × Fin m ≃ Fin (m*m) := finProdFinEquiv
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ 2 * D.f ∧
      ∃ (a : Fin (m*m) → integralClosure ℤ_[p] L) (matrixWord unitWord products : ℕ),
        matrixWord < (p^h)^(m*m*(2*D.f)) ∧ unitWord < (p^h)^(2*D.f) ∧
        products < (p^h)^((2*D.f)^3) ∧ products = padicResidueTableWord L h ∧
        (∀ i j : Fin m, (((a (index (i,j)) : L) : PadicAlgCl p) : ℂ_[p]) =
          ιₚ (T.edgeHeckeMatrix n J 𝓔 (e.symm i) (e.symm j) : ℂ)) ∧
        (∀ (i j : Fin m) (u : Fin (finrank ℚ_[p] L)),
          (matrixWord / (p^h)^(u.val + finrank ℚ_[p] L * (j.val + m*i.val))) % p^h =
            (padicResidueCoordinates L h (a (index (i,j))) u).val) ∧
        ∀ u : Fin (finrank ℚ_[p] L),
          (unitWord / (p^h)^u.val) % p^h = (padicResidueCoordinates L h 1 u).val := by
  let m := Fintype.card (X × I)
  let e := Fintype.equivFin (X × I)
  let index : Fin m × Fin m ≃ Fin (m*m) := finProdFinEquiv
  let K := IntermediateField.normalClosure ℚ D.E ℂ
  let c (u : Fin (m*m)) : K :=
    let ij := index.symm u
    ⟨(T.edgeHeckeMatrix n J 𝓔 (e.symm ij.1) (e.symm ij.2) : ℂ), hField _ _⟩
  let emb := ιₚ.comp (algebraMap K ℂ)
  have hNorm (u : Fin (m*m)) : ‖emb (c u)‖ ≤ 1 :=
    (T.edgeHeckeMatrix n J 𝓔 (e.symm (index.symm u).1) (e.symm (index.symm u).2)).2
  obtain ⟨L, hFin, hDegree, a, hRead⟩ := exists_integral_local_field_repr emb c hNorm
  have hD : finrank ℚ_[p] L ≤ 2 * D.f := hDegree.trans_eq D.chainHeckeEmbeddingField_finrank
  let one (_ : Fin 1) : integralClosure ℤ_[p] L := 1
  refine ⟨L, hFin, hD, a, vacuumSampleResidueWord L h a, vacuumSampleResidueWord L h one,
    padicResidueTableWord L h, vacuumSampleResidueWord_lt L h _ hh hD a, ?_,
    padicResidueTableWord_lt L h _ hh hD, rfl, ?_, ?_, ?_⟩
  · simpa only [one_mul] using vacuumSampleResidueWord_lt L h _ hh hD one
  · intro i j
    simpa only [c, emb, e, index, RingHom.comp_apply, Equiv.symm_apply_apply,
      IntermediateField.algebraMap_apply] using hRead (index (i,j))
  · intro i j u
    exact vacuumSampleResidueWord_digit L h a (index (i,j)) u
  · intro u
    simpa [one] using vacuumSampleResidueWord_digit L h one 0 u

end New.Data
