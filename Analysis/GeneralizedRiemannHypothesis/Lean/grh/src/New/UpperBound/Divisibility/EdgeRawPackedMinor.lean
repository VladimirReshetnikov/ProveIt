import New.UpperBound.Divisibility.EdgeRawIntegralContraction

/-!
# Test the original minor from the raw source residue word

Compute the edge block directly in the same local quotient, using
the raw original inputs before taking symmetric powers. The exact
selected minor has the original valuation-divisibility test.
-/

noncomputable section

namespace New.FrobeniusCycle

open NumberField Module Padic Matrix

set_option autoImplicit false

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {X I H : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  {N k r n m M : ℕ} [NeZero N] {l : FinPlace D.E}
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- The exact selected minor can be checked in the local quotient
using any readback of the original integral raw inputs. -/
theorem raw_edge_minor_dvd_iff_quotient
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X H)
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]
    (matrixOrdinal : Fin m ≃ X × I) (e j : ℕ)
    (a : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k →
      integralClosure ℤ_[p] L)
    (read : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k →
      PadicResidueQuotient L (e+1))
    (hRaw : ∀ u, padicIntegralClosureMap L (a u) = ιₚ (T.edgeRawInput 𝓔 u : ℂ))
    (hRead : ∀ u, read u = Ideal.Quotient.mk (padicResidueIdeal L (e+1)) (a u))
    (s : Fin m → Fin m ⊕ Fin m) :
    let A := (T.edgeHeckeMatrix n J 𝓔).submatrix matrixOrdinal matrixOrdinal
    let B : Matrix (Fin m) (Fin m) (PadicResidueQuotient L (e+1)) := fun i j ↦
      let (x,u) := matrixOrdinal i
      let (y,v) := matrixOrdinal j
      rawEdgeContraction read 𝓔.origin T.p (T.depth k n r) x y (J u).1 (J v).1 (J u).2 (J v).2
    ((colengthAugmentedMatrix A ((p : embValRing)^j)).submatrix id s).det ∣ (p : embValRing)^e ↔
      ((colengthAugmentedMatrix B ((p : PadicResidueQuotient L (e+1))^j)).submatrix id s).det ∣
        (p : PadicResidueQuotient L (e+1))^e := by
  intro A B
  let Q := Ideal.Quotient.mk (padicResidueIdeal L (e+1))
  let C : Matrix (Fin m) (Fin m) (integralClosure ℤ_[p] L) := fun i j ↦
    let (x,u) := matrixOrdinal i
    let (y,v) := matrixOrdinal j
    rawEdgeContraction a 𝓔.origin T.p (T.depth k n r) x y (J u).1 (J v).1 (J u).2 (J v).2
  have hA (i j : Fin m) : padicIntegralClosureMap L (C i j) = ιₚ (A i j : ℂ) := by
    have h := T.rawEdgeContraction_lift J 𝓔 (ιₚ.comp embValRing.subtype) (padicIntegralClosureMap L)
      a hRaw (matrixOrdinal i).1 (matrixOrdinal j).1 (matrixOrdinal i).2 (matrixOrdinal j).2
    exact h
  have hB (i j : Fin m) : Q (C i j) = B i j := by
    have h := rawEdgeContraction_map (R := integralClosure ℤ_[p] L) (S := PadicResidueQuotient L (e+1))
      Q a 𝓔.origin T.p (T.depth k n r)
      (matrixOrdinal i).1 (matrixOrdinal j).1 (J (matrixOrdinal i).2).1
      (J (matrixOrdinal j).2).1 (J (matrixOrdinal i).2).2 (J (matrixOrdinal j).2).2
    rw [show Q ∘ a = read from funext fun u ↦ (hRead u).symm] at h
    exact h
  have hs :
      ((colengthAugmentedMatrix C ((p : integralClosure ℤ_[p] L)^j)).submatrix id s).map Q =
        (colengthAugmentedMatrix B ((p : PadicResidueQuotient L (e+1))^j)).submatrix id s := by
    ext i c
    cases hsc : s c with
    | inl b => simpa only [Matrix.map_apply, submatrix_apply, id_eq, colengthAugmentedMatrix,
        hsc, Sum.elim_inl] using hB i b
    | inr b =>
      by_cases hab : i = b
      · subst b
        simp [submatrix, colengthAugmentedMatrix, hsc, smul_eq_mul, Q]
      · change Q (((colengthAugmentedMatrix C ((p : integralClosure ℤ_[p] L)^j)).submatrix id s) i c) = _
        simpa only [submatrix_apply, id_eq, colengthAugmentedMatrix, hsc, Sum.elim_inr, Matrix.smul_apply,
          Matrix.one_apply_ne hab, smul_eq_mul, mul_zero] using Q.map_zero
  have hTarget : Q ((p : integralClosure ℤ_[p] L)^e) = (p : PadicResidueQuotient L (e+1))^e := by
    rw [map_pow, map_natCast]
  have test := selected_minor_dvd_iff_local_quotient L A C hA s j e
  change _ ↔ (((colengthAugmentedMatrix C ((p : integralClosure ℤ_[p] L)^j)).submatrix id s).map Q).det ∣
    Q ((p : integralClosure ℤ_[p] L)^e) at test
  rw [hs, hTarget] at test
  exact test

/-- The division test for the precise source selected determinant
holds exactly in the finite quotient on the raw source word. -/
theorem raw_edge_packed_minor_dvd_iff
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X H)
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]
    (rawOrdinal : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k ≃ Fin M)
    (matrixOrdinal : Fin m ≃ X × I) (a : Fin M → integralClosure ℤ_[p] L) (rawWord e j : ℕ)
    (hRaw : ∀ u, padicIntegralClosureMap L (a (rawOrdinal u)) = ιₚ (T.edgeRawInput 𝓔 u : ℂ))
    (hRows : ∀ u, readPadicResidueWordRow L (e+1) rawWord (finrank ℚ_[p] L*(rawOrdinal u).val) =
      Ideal.Quotient.mk (padicResidueIdeal L (e+1)) (a (rawOrdinal u)))
    (s : Fin m → Fin m ⊕ Fin m) :
    let A := (T.edgeHeckeMatrix n J 𝓔).submatrix matrixOrdinal matrixOrdinal
    let read := fun u ↦ readPadicResidueWordRow L (e+1) rawWord (finrank ℚ_[p] L*(rawOrdinal u).val)
    let B : Matrix (Fin m) (Fin m) (PadicResidueQuotient L (e+1)) := fun i j ↦
      let (x,u) := matrixOrdinal i
      let (y,v) := matrixOrdinal j
      rawEdgeContraction read 𝓔.origin T.p (T.depth k n r) x y (J u).1 (J v).1 (J u).2 (J v).2
    ((colengthAugmentedMatrix A ((p : embValRing)^j)).submatrix id s).det ∣ (p : embValRing)^e ↔
      ((colengthAugmentedMatrix B ((p : PadicResidueQuotient L (e+1))^j)).submatrix id s).det ∣
        (p : PadicResidueQuotient L (e+1))^e :=
  T.raw_edge_minor_dvd_iff_quotient J 𝓔 L matrixOrdinal e j (a ∘ rawOrdinal) _ hRaw hRows s

end New.FrobeniusCycle

end
