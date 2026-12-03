import New.UpperBound.Divisibility.EdgeColengthResidueWords
import New.Derivatives.FormalGroup.FiniteJetResidueQuotient

/-!
# Native quotient readback of the original edge words

Interpret each of the three words from the original edge matrix in
the same local prime-power quotient and the same integral basis.
-/

noncomputable section

namespace New

open NumberField Module Padic
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]
  (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [Module.Finite ℚ_[p] L]

/-- The basis row beginning at the designated least-significant digit
offset in a native residue word. -/
def readPadicResidueWordRow (h W offset : ℕ) : PadicResidueQuotient L h :=
  ∑ l : Fin (finrank ℚ_[p] L),
    padicResidueQuotientScalar L h
      ((((W / (p^h)^(l.val+offset)) % p^h) : ℕ) : ZMod (p^h)) *
      Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L l)

/-- The exact natural digits of a packed integral row reconstruct its
actual class in the same prime-power quotient. -/
theorem readPadicResidueWordRow_eq (h W offset : ℕ) (x : integralClosure ℤ_[p] L)
    (hDigit : ∀ l : Fin (finrank ℚ_[p] L),
      (W / (p^h)^(l.val+offset)) % p^h = (padicResidueCoordinates L h x l).val) :
    readPadicResidueWordRow L h W offset = Ideal.Quotient.mk (padicResidueIdeal L h) x := by
  have : NeZero (p^h) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold readPadicResidueWordRow
  simp_rw [hDigit, ZMod.natCast_zmod_val]
  exact (padicResidueQuotient_expansion L h x).symm

/-- Every row of the literal native multiplication word reconstructs
the product of the corresponding basis vectors in the quotient. -/
theorem readPadicResidueTableWord_product (h : ℕ) (i j : Fin (finrank ℚ_[p] L)) :
    let d := finrank ℚ_[p] L
    readPadicResidueWordRow L h (padicResidueTableWord L h) (d*(j.val + d*i.val)) =
      Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L i) *
        Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L j) := by
  dsimp only
  rw [← map_mul]
  apply readPadicResidueWordRow_eq
  intro l
  let d := finrank ℚ_[p] L
  have read := padicResidueTableWord_digit L h i j l
  change (padicResidueTableWord L h / (p^h)^(l.val + d*j.val + (d*d)*i.val)) % p^h = _ at read
  rw [show l.val + d*(j.val + d*i.val) = l.val + d*j.val + (d*d)*i.val by ring]
  exact read

namespace Data

variable {P : Parameters} {D : Data P} [PadicPlace p]
  {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {N k r n : ℕ} [NeZero N] {l : FinPlace D.E} {Q : D.Φ → Prop} [DecidablePred Q]
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- The bounded words from the exact edge package realize the same
unit, multiplication and matrix in an actual prime-power quotient. -/
theorem exists_edgeColengthQuotientReadback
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
        products < (p^h)^((2*D.f)^3) ∧
        (∀ i j : Fin m, (((a (index (i,j)) : L) : PadicAlgCl p) : ℂ_[p]) =
          ιₚ (T.edgeHeckeMatrix n J 𝓔 (e.symm i) (e.symm j) : ℂ)) ∧
        (∀ i j : Fin m, readPadicResidueWordRow L h matrixWord
          (finrank ℚ_[p] L * (j.val + m*i.val)) =
            Ideal.Quotient.mk (padicResidueIdeal L h) (a (index (i,j)))) ∧
        readPadicResidueWordRow L h unitWord 0 = 1 ∧
        ∀ i j : Fin (finrank ℚ_[p] L),
          readPadicResidueWordRow L h products (finrank ℚ_[p] L*(j.val + finrank ℚ_[p] L*i.val)) =
            Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L i) *
              Ideal.Quotient.mk (padicResidueIdeal L h) (padicResidueBasis L j) := by
  obtain ⟨L, finite, hDegree, a, matrixWord, unitWord, products, hW, hU, hP, rfl, hEdge, hMatrix, hUnit⟩ :=
    D.exists_edgeColengthResidueWords T J 𝓔 hField h hh
  refine ⟨L, finite, hDegree, a, matrixWord, unitWord, padicResidueTableWord L h, hW, hU, hP,
    hEdge, ?_, ?_, readPadicResidueTableWord_product L h⟩
  · intro i j
    exact readPadicResidueWordRow_eq L h _ _ _ (hMatrix i j)
  · rw [← (Ideal.Quotient.mk (padicResidueIdeal L h)).map_one]
    exact readPadicResidueWordRow_eq L h _ _ _ (by simpa only [Nat.add_zero] using hUnit)

end Data

end New

end
