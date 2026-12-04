import New.UpperBound.Divisibility.HeckeEdges
import New.UpperBound.Divisibility.LocalizedFamilyPacket

/-!
# Localized numerators for the original edge matrices
-/

noncomputable section

namespace New

open NumberField Module

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace Columns

open Data ComplexConjugate Gf Matrix

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {l : FinPlace D.E} {k r : ℕ} {hl : l.IsSplit}
  {K : Subgroup (Gf D.E (D.X 0))} [IsLevel K]

/-- The edge's original rational matrix has a common denominator
outside the conjugate prime at each active off-orbit embedding.
The numerator entries remain in the original ring of integers. -/
theorem HeckeEdges.exists_localized_schur_part (C : HeckeEdges k p r K hl)
    (e : ClassEdges K l k r) (τ : D.Φ)
    (hne : inducedPlace τ ≠ l) (hneStar : inducedPlace τ ≠ star l) :
    let v := star (inducedPlace τ)
    let V := v.valuationSubringAtPrime D.E
    ∃ G : Matrix (D.X 0) (D.X 0) V,
      G.map V.subtype = (C.rationalPart e).val.val ∧
      Nonempty (LocalizedFamilyPacket v.asIdeal.primeCompl
        (fun ij : D.X 0 × D.X 0 ↦ G ij.1 ij.2)) := by
  dsimp only
  let v := star (inducedPlace τ)
  let V := v.valuationSubringAtPrime D.E
  have integral : (C.rationalPart e).val ∈ intGL (D.X 0) (valuationRingAt v).toSubring := by
    apply (localGL_mem_localIntGL_iff (v := v)).1
    exact C.localGL_rationalPart_mem_localIntGL e
      (by simpa [v] using D.p_mem_inducedPlace τ)
      (star_involutive.eq_iff.not.2 hneStar) (by simpa only [v, star_star] using hne)
  let G : Matrix (D.X 0) (D.X 0) V := fun i j ↦
    ⟨(C.rationalPart e).val.val i j, by
      change (C.rationalPart e).val.val i j ∈ v.valuationSubringAtPrime D.E
      rw [v.valuationSubringAtPrime_eq_valuationSubring]
      exact (mem_intGL.mp integral).1 i j⟩
  exact ⟨G, rfl, ⟨LocalizedFamilyPacket.ofFamily _⟩⟩

end Columns

end New

end
