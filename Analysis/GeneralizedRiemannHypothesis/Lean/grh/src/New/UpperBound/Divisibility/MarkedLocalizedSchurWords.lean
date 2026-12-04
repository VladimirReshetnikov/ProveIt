import New.UpperBound.Divisibility.LocalizedSchurPacket
import New.UpperBound.Divisibility.MarkedSourceValuationMap
import New.UpperBound.Divisibility.LocalizedFamilyGlobalMonic

/-!
# Global coordinate words for the exact marked Schur inputs
-/

noncomputable section

namespace New.Columns

open ComplexConjugate Data Gf IntermediateField Matrix Module NumberField Padic
open scoped Polynomial

set_option autoImplicit false
set_option maxHeartbeats 620000

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {l : FinPlace D.E} {k r n : ℕ} {hl : l.IsSplit}
  {K : Subgroup (Gf D.E (D.X 0))} [IsLevel K]

/-- At each active off-orbit place the original edge entries have
global numerator words, one global denominator word and one shared
basis-image word in the prescribed marked power basis. Evaluation
recovers the exact original complex embedding after the marked map,
and the residue quotient equation uses those same representatives. -/
theorem HeckeEdges.exists_marked_localized_schur_words (C : HeckeEdges k p r K hl)
    (e : ClassEdges K l k r) (η : D.Φ)
    (hne : inducedPlace η ≠ l) (hneStar : inducedPlace η ≠ star l)
    (τ : D.Φ) (σ : D.E →+* PadicAlgCl p)
    (hσ : ∀ x : D.E, (σ x : ℂ_[p]) = ιₚ ((Φ τ) x))
    (b : Basis (Fin n) ℤ (𝓞 D.E)) {F : ℤ_[p][X]}
    (basis : IsAdjoinRootMonic (integralClosure ℤ_[p] (adjoin ℚ_[p] (Set.range σ))) F)
    (h : ℕ) (hh : 0 < h) :
    let q := p^h
    let L := adjoin ℚ_[p] (Set.range σ)
    let Q := Ideal.Quotient.mk (padicResidueIdeal L h)
    ∃ (G : Matrix (D.X 0) (D.X 0) (integralClosure ℤ_[p] L)) (B den : ℕ)
      (num : Matrix (D.X 0) (D.X 0) ℕ),
      let read (W : ℕ) := ∑ j : Fin n,
        padicResidueQuotientScalar L h (((W / q^j.val) % q : ℕ) : ZMod q) *
          readPadicMonicWordRow L basis h B (F.natDegree*j.val)
      B < q^(n*F.natDegree) ∧ den < q^n ∧ IsUnit (read den) ∧
        ∀ i j, num i j < q^n ∧
          padicIntegralClosureMap L (G i j) = ιₚ (((Φ η).comp conj) ((C.rationalPart e).val.val i j)) ∧
          read den * Q (G i j) = read (num i j) := by
  dsimp only
  let v := star (inducedPlace η)
  let L := adjoin ℚ_[p] (Set.range σ)
  let V := v.valuationSubringAtPrime D.E
  let φ := (Φ η).comp conj
  have hv : placeOfEmb (ιₚ.comp φ) = v := by
    simpa only [φ, v, inducedPlace, ← RingHom.comp_assoc] using placeOfEmb_comp_star (ιₚ.comp (Φ η))
  obtain ⟨G, hRead, ⟨packet⟩⟩ := C.exists_localized_schur_part e η hne hneStar
  let lift := D.markedSourceValuationMap τ σ hσ φ v hv
  let A : Matrix (D.X 0) (D.X 0) (integralClosure ℤ_[p] L) := fun i j ↦ lift.val (G i j)
  obtain ⟨hB, hDen, hUnit, hNum⟩ := packet.global_monic_words_read b L basis lift.val h hh
  refine ⟨A, padicMonicRawWord L basis h (fun j ↦ lift.val (algebraMap (𝓞 D.E) V (b j))),
    sourceIntegralWord b (p^h) (packet.denominator : 𝓞 D.E),
    fun i j ↦ sourceIntegralWord b (p^h) (packet.numerator (i,j)), hB, hDen, hUnit, ?_⟩
  intro i j
  refine ⟨(hNum (i,j)).1, ?_, (hNum (i,j)).2⟩
  have entry : (G i j : D.E) = (C.rationalPart e).val.val i j := congrFun₂ hRead i j
  exact (lift.prop (G i j)).trans (congrArg (fun x ↦ ιₚ (φ x)) entry)

end New.Columns

end
