import New.UpperBound.Divisibility.MarkedEdgeMonicWords
import New.UpperBound.Divisibility.EdgeRawPackedMinor
import New.UpperBound.Divisibility.MarkedPadicLocalDegree
import New.UpperBound.Divisibility.PadicResiduePrescribedDigits

/-!
# The original colength minor on the marked monic raw word
-/

noncomputable section

namespace New.Data

open NumberField Module Padic Matrix IntermediateField
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {X I H : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  {N k r n m M : ℕ} [NeZero N] {l : FinPlace D.E}
  [Fintype (ParahoricCosets (l.valuationSubringAtPrime D.E) k r)]

/-- Evaluate the original selected colength minor using the word
made from its literal raw inputs in the specified monic basis. -/
theorem marked_edge_monic_minor_dvd_iff (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ))) F)
    (T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing)
    (J : I ≃ Exponents N k n × H)
    (𝓔 : EdgeCoordinates (l.valuationSubringAtPrime D.E) embValRing k r X H)
    (hLetter : ∀ s x, T.embedding s x ∈ D.integralSourceCoefficients (p := p))
    (hTransition : ∀ e i j, 𝓔.transition e i j ∈ D.integralSourceCoefficients (p := p))
    (rawOrdinal : RawEdgeInput X (ParahoricCosets (l.valuationSubringAtPrime D.E) k r) H N k ≃ Fin M)
    (matrixOrdinal : Fin m ≃ X × I) (e j : ℕ) (s : Fin m → Fin m ⊕ Fin m) :
    let L := adjoin ℚ_[p] (Set.range σ)
    let a := markedEdgeRawIntegrals τ σ hσ T 𝓔 hLetter hTransition
    let W := padicMonicRawWord L basis (e+1) (a ∘ rawOrdinal.symm)
    let read := fun u ↦ readPadicMonicWordRow L basis (e+1) W (F.natDegree*(rawOrdinal u).val)
    let A := (T.edgeHeckeMatrix n J 𝓔).submatrix matrixOrdinal matrixOrdinal
    let B : Matrix (Fin m) (Fin m) (PadicResidueQuotient L (e+1)) := fun i j ↦
      let (x,u) := matrixOrdinal i
      let (y,v) := matrixOrdinal j
      rawEdgeContraction read 𝓔.origin T.p (T.depth k n r) x y (J u).1 (J v).1 (J u).2 (J v).2
    W < (p^(e+1))^(M*F.natDegree) ∧
      (((colengthAugmentedMatrix A ((p : embValRing)^j)).submatrix id s).det ∣ (p : embValRing)^e ↔
        ((colengthAugmentedMatrix B ((p : PadicResidueQuotient L (e+1))^j)).submatrix id s).det ∣
          (p : PadicResidueQuotient L (e+1))^e) := by
  dsimp only
  obtain ⟨bound, rows⟩ :=
    marked_edge_raw_monic_word_reads τ σ hσ basis T 𝓔 hLetter hTransition rawOrdinal (e+1) (Nat.succ_pos _)
  exact ⟨bound, T.raw_edge_minor_dvd_iff_quotient J 𝓔 _ matrixOrdinal e j _ _
    (markedEdgeRawIntegrals_apply τ σ hσ T 𝓔 hLetter hTransition) rows s⟩

/-- Realize the irreducible word selected at the actual conductor
degree in the same marked embedding used to pack the raw inputs. -/
theorem IsMarked.exists_conductor_monic_power_basis {Λ : Finset (FinPlace D.E)}
    (mark : D.IsMarked Λ) (hl : l ∈ Λ) (W : ℕ)
    (irred : let d := orderOf (D.placeOfInt (-p))
      Irreducible (Polynomial.X^d + ∑ i ∈ Finset.range d,
        Polynomial.monomial i (((W / p^i) % p : ℕ) : ZMod p))) :
    ∃ (τ : D.Φ) (σ : D.E →+* PadicAlgCl p),
      placeOfEmb σ = l ∧
      (∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x)) ∧
      Nonempty (IsAdjoinRootMonic (integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ)))
        (padicDigitMonicPolynomial (p := p) (orderOf (D.placeOfInt (-p))) W)) := by
  obtain ⟨τ, σ, hPlace, hσ⟩ := mark.exists_algebraic_marked_embedding hl
  refine ⟨τ, σ, hPlace, hσ, ?_⟩
  have d := mark.finrank_generated_padic_field hl σ hPlace
  rw [← d]
  exact mark.padicDigitMonicPresentation hl σ hPlace W (by simpa only [d] using irred)

end New.Data

end
