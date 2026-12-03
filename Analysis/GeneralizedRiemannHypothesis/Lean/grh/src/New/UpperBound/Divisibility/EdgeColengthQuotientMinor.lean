import New.UpperBound.Divisibility.EdgeColengthQuotientReadback
import New.Derivatives.FormalGroup.FiniteJetValuationComparison

/-!
# The packed quotient minor of the original edge matrix

For every actual selection from the edge and scalar identity blocks,
read the literal selected determinant in the same local quotient.
-/

noncomputable section

namespace New

open NumberField Module Padic Matrix
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

/-- The selected matrix read directly from the two packed source
words, in source row order. -/
def packedPadicSelectedMatrix {m : ℕ} (h matrixWord unitWord j : ℕ)
    (s : Fin m → Fin m ⊕ Fin m) : Matrix (Fin m) (Fin m) (PadicResidueQuotient L h) :=
  fun i k => match s k with
    | .inl c => readPadicResidueWordRow L h matrixWord (finrank ℚ_[p] L*(c.val + m*i.val))
    | .inr l => if i = l then (p : PadicResidueQuotient L h)^j *
        readPadicResidueWordRow L h unitWord 0 else 0

theorem packedPadicSelectedMatrix_eq_map {m : ℕ} (h matrixWord unitWord j : ℕ)
    (B : Matrix (Fin m) (Fin m) (integralClosure ℤ_[p] L))
    (hMatrix : ∀ i c : Fin m, readPadicResidueWordRow L h matrixWord
      (finrank ℚ_[p] L*(c.val + m*i.val)) = Ideal.Quotient.mk (padicResidueIdeal L h) (B i c))
    (hUnit : readPadicResidueWordRow L h unitWord 0 = 1)
    (s : Fin m → Fin m ⊕ Fin m) :
    packedPadicSelectedMatrix L h matrixWord unitWord j s =
      ((colengthAugmentedMatrix B ((p : integralClosure ℤ_[p] L)^j)).submatrix id s).map
        (Ideal.Quotient.mk (padicResidueIdeal L h)) := by
  ext i k
  cases hs : s k with
  | inl c => simpa [packedPadicSelectedMatrix, submatrix, colengthAugmentedMatrix, hs] using hMatrix i c
  | inr l =>
    by_cases hEq : i = l
    · subst l
      simp [packedPadicSelectedMatrix, submatrix, colengthAugmentedMatrix, hs, hUnit, smul_eq_mul]
    · simp only [packedPadicSelectedMatrix, Matrix.map_apply, submatrix_apply, id_eq,
        colengthAugmentedMatrix, hs, Sum.elim_inr, ite_eq_right hEq, Matrix.smul_apply,
        Matrix.one_apply_ne hEq, smul_zero]
      exact ((Ideal.Quotient.mk (padicResidueIdeal L h)).map_zero).symm

namespace Data

variable {P : Parameters} {D : Data P} [PadicPlace p]
  {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {N k r n : ℕ} [NeZero N] {l : FinPlace D.E} {Q : D.Φ → Prop} [DecidablePred Q]
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- The exact original edge minor divides the original scalar if and
only if the packed selected quotient determinant divides its image.
The packet bounds and basis data refer to the same chosen field. -/
theorem exists_edgeColengthPackedMinorTest
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ))
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X
      (WeylIndex (D.X 0) (fun τ : {τ : D.Φ // ¬Q τ} ↦ D.columnCount τ)))
    (hField : ∀ x y : X × I, (T.edgeHeckeMatrix n J 𝓔 x y : ℂ) ∈
      IntermediateField.normalClosure ℚ D.E ℂ)
    (e : ℕ) :
    let m := Fintype.card (X × I)
    let f := Fintype.equivFin (X × I)
    let A := (T.edgeHeckeMatrix n J 𝓔).submatrix f.symm f.symm
    let h := e+1
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : Module.Finite ℚ_[p] L),
      finrank ℚ_[p] L ≤ 2 * D.f ∧
      ∃ matrixWord unitWord products : ℕ,
        matrixWord < (p^h)^(m*m*(2*D.f)) ∧ unitWord < (p^h)^(2*D.f) ∧
        products < (p^h)^((2*D.f)^3) ∧ readPadicResidueWordRow L h unitWord 0 = 1 ∧
        (∀ i j : Fin (finrank ℚ_[p] L),
          readPadicResidueWordRow L h products (finrank ℚ_[p] L*(j.val + finrank ℚ_[p] L*i.val)) =
            Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L i) *
              Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L j)) ∧
        ∀ (s : Fin m → Fin m ⊕ Fin m) (j : ℕ),
          ((colengthAugmentedMatrix A ((p : embValRing)^j)).submatrix id s).det ∣ (p : embValRing)^e ↔
            (packedPadicSelectedMatrix L h matrixWord unitWord j s).det ∣
              (p : PadicResidueQuotient L h)^e := by
  let m := Fintype.card (X × I)
  let f := Fintype.equivFin (X × I)
  let h := e+1
  obtain ⟨L, finite, hD, a, M, U, R, hM, hU, hR, hEdge, hRows, hUnit, hTable⟩ :=
    D.exists_edgeColengthQuotientReadback T J 𝓔 hField h (by simp [h])
  let B : Matrix (Fin m) (Fin m) (integralClosure ℤ_[p] L) :=
    fun i j => a (finProdFinEquiv (i,j))
  refine ⟨L, finite, hD, M, U, R, hM, hU, hR, hUnit, hTable, ?_⟩
  intro s j
  rw [packedPadicSelectedMatrix_eq_map L h M U j B hRows hUnit s]
  have hMatrix : ∀ i j, padicIntegralClosureMap L (B i j) =
      ιₚ ((((T.edgeHeckeMatrix n J 𝓔).submatrix f.symm f.symm) i j : embValRing) : ℂ) :=
    fun i j => hEdge i j
  simpa only [h, map_pow, map_natCast] using
    selected_minor_dvd_iff_local_quotient L ((T.edgeHeckeMatrix n J 𝓔).submatrix f.symm f.symm) B hMatrix s j e

end Data

end New

end
