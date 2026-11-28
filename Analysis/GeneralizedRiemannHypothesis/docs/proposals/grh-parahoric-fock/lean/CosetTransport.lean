import Mathlib.GroupTheory.Coset.Basic

/-! Coset coordinates for the two factors of a Hecke product.
The ambient group can be infinite, and neither of its two subgroups needs to be normal.
The hypotheses identify `H = t P t⁻¹`. -/

namespace HeckeTransport

variable {G : Type*} [Group G] (P H : Subgroup G) (t : G)
  (conjugate : ∀ g : G, t⁻¹ * g * t ∈ P ↔ g ∈ H)

include conjugate in
theorem raise_eq_iff (a b : P) :
    (((a : G) * t : G) : G ⧸ P) = ((b : G) * t : G) ↔
      (a : P ⧸ H.subgroupOf P) = b := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  change ((↑a * t : G)⁻¹ * (↑b * t)) ∈ P ↔ (↑a : G)⁻¹ * ↑b ∈ H
  simpa [mul_assoc] using conjugate ((a : G)⁻¹ * b)

theorem lower_eq_iff (a b : H) :
    ((t⁻¹ * (a : G) : G) : G ⧸ P) = (t⁻¹ * (b : G) : G) ↔
      (a : H ⧸ P.subgroupOf H) = b := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  change ((t⁻¹ * ↑a : G)⁻¹ * (t⁻¹ * ↑b)) ∈ P ↔ (↑a : G)⁻¹ * ↑b ∈ P
  simp [mul_assoc]

include conjugate in
/-- Every left representative `j t⁻¹` of the inverse double coset can instead be written
`t⁻¹ h`. This gives the same ordering of factors as in `lower_eq_iff`. -/
theorem lower_range :
    Set.range (fun j : P => (j : G) * t⁻¹) = Set.range (fun h : H => t⁻¹ * (h : G)) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨t * (j : G) * t⁻¹, (conjugate _).mp (by simp [mul_assoc])⟩, ?_⟩
    simp [mul_assoc]
  · rintro ⟨h,rfl⟩
    refine ⟨⟨t⁻¹ * (h : G) * t, (conjugate _).mpr h.property⟩, ?_⟩
    simp [mul_assoc]

/-- Reduction identifies a quotient by a pulled-back subgroup, with no normality assumption. -/
noncomputable def quotientComap {K F : Type*} [Group K] [Group F]
    (red : K →* F) (onto : Function.Surjective red) (S : Subgroup F) :
    K ⧸ S.comap red ≃ F ⧸ S := by
  let f : K ⧸ S.comap red → F ⧸ S := fun x => Quotient.liftOn' x (fun k => (red k : F ⧸ S))
    (fun a b h => QuotientGroup.eq.mpr (by
      have hab : red (a⁻¹ * b) ∈ S := QuotientGroup.leftRel_apply.mp h
      simpa using hab))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    induction x using Quotient.inductionOn' with | _ a =>
    induction y using Quotient.inductionOn' with | _ b =>
    intro hab
    change (red a : F ⧸ S) = red b at hab
    apply QuotientGroup.eq.mpr
    change red (a⁻¹ * b) ∈ S
    simpa using QuotientGroup.eq.mp hab
  · intro y
    induction y using Quotient.inductionOn' with | _ a =>
    obtain ⟨k,rfl⟩ := onto a
    exact ⟨(k : K ⧸ S.comap red), rfl⟩

end HeckeTransport
