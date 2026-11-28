import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Zero extension, additive Fourier transformation, and averaging over changes of
coordinates. Instantiate the ambient additive group by all matrices, the subgroup
by the strict block radical, and the automorphisms by conjugation with GL. -/

namespace HookFourier

open scoped Classical

variable {V R : Type*} [AddCommGroup V] [Fintype V] [Field R]

/-- Extend a character of an additive subgroup by zero to the ambient space. -/
noncomputable def extend (U : AddSubgroup V) (χ : AddChar U R) (x : V) : R :=
  if hx : x ∈ U then χ ⟨x, hx⟩ else 0

/-- The unnormalized Fourier transform on the character indexed by `ξ`. -/
def coefficient (f : V → R) (ξ : AddChar V R) : R := ∑ x, f x * ξ (-x)

/-- The Fourier transform of an extended subgroup character is its order times
the indicator of its fiber under character restriction. -/
theorem coefficient_extend (U : AddSubgroup V) (χ : AddChar U R) (ξ : AddChar V R) :
    coefficient (extend U χ) ξ =
      if χ = ξ.compAddMonoidHom U.subtype then (Fintype.card U : R) else 0 := by
  classical
  rw [coefficient, ← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ U)]
  have inside : (∑ x : U, extend U χ x * ξ (-↑x)) = ∑ x : U, (χ - ξ.compAddMonoidHom U.subtype) x := by
    simp [extend, AddChar.sub_apply]
  have outside : (∑ x : {x : V // x ∉ U}, extend U χ x * ξ (-↑x)) = 0 := by
    exact Finset.sum_eq_zero (fun x _ => by simp [extend, x.property])
  rw [inside, outside, add_zero, AddChar.sum_eq_ite]
  simp only [sub_eq_zero]

/-- A uniform average over changes of coordinates has Fourier coefficient equal
to the subgroup order times the fraction of changes with matching restriction. -/
theorem coefficient_average {I : Type*} [Fintype I] (T : I → (V ≃+ V))
    (U : AddSubgroup V) (χ : AddChar U R) (ξ : AddChar V R) :
    coefficient (fun x => (Fintype.card I : R)⁻¹ * ∑ i, extend U χ (T i x)) ξ =
      (Fintype.card I : R)⁻¹ *
        (Fintype.card U * ((Finset.univ.filter (fun i =>
          χ = ξ.compAddMonoidHom ((T i).symm.toAddMonoidHom.comp U.subtype))).card : R)) := by
  classical
  let transformed (i : I) := ξ.compAddMonoidHom (T i).symm.toAddMonoidHom
  have change_coordinates (i : I) :
      (∑ x, extend U χ (T i x) * ξ (-x)) = coefficient (extend U χ) (transformed i) := by
    apply Fintype.sum_equiv (T i).toEquiv
    intro x
    simp [transformed]
  simp only [coefficient, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [change_coordinates, coefficient_extend]
  rw [← Finset.sum_boole, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if χ = (transformed i).compAddMonoidHom U.subtype then _ else _) =
    _ * (if χ = (transformed i).compAddMonoidHom U.subtype then _ else _)
  split <;> simp

/-- A nontrivial additive character distinguishes scalar linear functionals
over any field: a nonzero linear discrepancy has the entire field as image. -/
theorem scalar_character_detects_functional {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] (ψ : AddChar K R) (nontrivial : ψ ≠ 0) (a b : W →ₗ[K] K) :
    ψ.compAddMonoidHom a.toAddMonoidHom = ψ.compAddMonoidHom b.toAddMonoidHom ↔ a = b := by
  constructor
  · intro equal
    by_contra different
    have onto := (LinearMap.surjective_iff_ne_zero (f := a - b)).2 (sub_ne_zero.mpr different)
    apply nontrivial
    apply AddChar.eq_zero_iff.mpr
    intro t
    obtain ⟨x, rfl⟩ := onto t
    have agree : ψ (a x) = ψ (b x) := DFunLike.congr_fun equal x
    change ψ (a x - b x) = 1
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, agree, ← AddChar.map_add_eq_mul]
    simp
  · rintro rfl
    rfl

end HookFourier
