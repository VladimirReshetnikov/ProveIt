import ProjectiveEnds
import ParahoricWalk

/-! The finite factor in the local Hecke product, specialized to a finite field of
arbitrary order and rank m+2. The coefficient field has characteristic zero. The module and its vector-valued function are arbitrary.
All cardinality and transitivity hypotheses of the abstract walk are discharged. -/

namespace HeckeProjective

open scoped LinearAlgebra.Projectivization
open MulAction Finset

variable (k : Type*) [Field k] [Fintype k] (m : ℕ)

abbrev tailSpace := Fin (m+1) → k
abbrev coordinateSpace := k × tailSpace k m
abbrev lines := ℙ k (coordinateSpace k m)
abbrev basePoint : lines k m := point k (0 : tailSpace k m)
abbrev lineGroup := stabilizer (coordinateSpace k m ≃ₗ[k] coordinateSpace k m) (basePoint k m)
abbrev hyperplaneGroup := hyperplane k (tailSpace k m)

local instance : Finite (coordinateSpace k m ≃ₗ[k] coordinateSpace k m) :=
  Finite.of_injective (fun g : coordinateSpace k m ≃ₗ[k] coordinateSpace k m => (g : coordinateSpace k m → coordinateSpace k m)) DFunLike.coe_injective

noncomputable local instance : Fintype (lines k m) := Fintype.ofFinite _
noncomputable local instance : Fintype (lineGroup k m) := Fintype.ofFinite _
noncomputable local instance : Fintype (hyperplaneGroup k m) := Fintype.ofFinite _

open Classical in
theorem finiteGL_walk {C A : Type*} [Field C] [CharZero C] [AddCommGroup A] [Module C A] (f : lines k m → A) :
    let q : C := Nat.card k
    let s := q ^ m
    let H := hyperplaneGroup k m
    let P := lineGroup k m
    let x := basePoint k m
    (((q*s)^2 / ((Fintype.card P : C) * (Fintype.card H : C))) •
      (∑ p : P, ∑ h : H, f (p • (h • x)))) =
      s • (f x + (q*q*s-1) • ((Fintype.card (lines k m) : C)⁻¹ • ∑ z, f z)) := by
  classical
  dsimp only
  let X := lines k m
  let H := hyperplaneGroup k m
  let P := lineGroup k m
  let x := basePoint k m
  let q : ℕ := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  have hq0 : (q : C) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hq).ne'
  have hcard : (Fintype.card X : C) * ((q : C)-1) = (q : C)*q*(q : C)^m - 1 := by
    have hp := Projectivization.card' k (coordinateSpace k m)
    have hV : Nat.card (coordinateSpace k m) = q * q^(m+1) := by
      simp [coordinateSpace, tailSpace, q]
    rw [hV] at hp
    change q * q ^ (m+1) = Nat.card X * (q-1) + 1 at hp
    have hp' : (q : C) * q ^ (m+1) = (Fintype.card X : C)*((q : C)-1)+1 := by
      simpa [Nat.cast_sub hq.le, Nat.card_eq_fintype_card] using congrArg (fun t : ℕ => (t : C)) hp
    rw [pow_succ] at hp'
    linear_combination -hp'
  have hx_card : 1 < Fintype.card X := by
    refine Fintype.one_lt_card_iff.mpr ⟨x, point k (1 : tailSpace k m), ?_⟩
    exact fun h => zero_ne_one ((point_injective k) h)
  have index : ((q : C) * q ^ m) *
      (∑ h : H, if h • x = x then (1 : C) else 0) = Fintype.card H := by
    have h_orb : Fintype.card (orbit H x) = q^(m+1) := by
      rw [← Nat.card_eq_fintype_card]; exact coordinate_chart_card k (m+1)
    have hstab : ∑ h : H, (if h • x = x then (1 : C) else 0) = Fintype.card (stabilizer H x) := by
      rw [sum_boole]
      congr 1
      exact (Fintype.card_subtype _).symm
    rw [hstab]
    have hh := card_orbit_mul_card_stabilizer_eq_card_group H x
    rw [h_orb,pow_succ',← Nat.cast_inj (R := C)] at hh
    simpa using hh
  apply ParahoricWalk.projective_walk x f (q : C) ((q : C)^m)
  · exact fun p => p.property
  · exact fun y hy z hz => transitive_off_base x y z hy.symm hz.symm
  · exact hcard
  · exact sub_ne_zero.mpr (by exact_mod_cast hx_card.ne')
  · exact_mod_cast (Fintype.card_pos (α := X)).ne'
  · exact index
  · exact mul_ne_zero hq0 (pow_ne_zero _ hq0)
  · exact mul_ne_zero (by exact_mod_cast (Fintype.card_pos (α := P)).ne')
      (by exact_mod_cast (Fintype.card_pos (α := H)).ne')

end HeckeProjective

#print axioms HeckeProjective.finiteGL_walk
