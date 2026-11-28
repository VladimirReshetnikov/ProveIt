import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! The finite geometry required by the line-Hecke product.
Use the decomposition V = k × U at the distinguished coordinate. -/

namespace HeckeProjective

open scoped LinearAlgebra.Projectivization
open MulAction Projectivization

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem transitive_off_base (x y z : ℙ k V) (hy : x ≠ y) (hz : x ≠ z) :
    ∃ g : stabilizer (V ≃ₗ[k] V) x, (g : V ≃ₗ[k] V) • y = z := by
  obtain ⟨g, hg, h⟩ := (is_two_pretransitive_iff (G := V ≃ₗ[k] V) (α := ℙ k V)).mp
    (Projectivization.linearEquiv_is_two_pretransitive k V) hy hz
  exact ⟨⟨g,hg⟩,h⟩

variable (k) {U : Type*} [AddCommGroup U] [Module k U]

def point (u : U) : ℙ k (k × U) := mk k (1,u) (by simp)

theorem point_injective : Function.Injective (point k : U → ℙ k (k × U)) := by
  intro u v h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' k _ _ _ _).mp h
  have h1 : a = 1 := by simpa using congrArg Prod.fst ha
  simpa [h1] using (congrArg Prod.snd ha).symm

/-- Automorphisms preserving exactly the hyperplane with first coordinate zero. -/
def hyperplane (U : Type*) [AddCommGroup U] [Module k U] : Subgroup ((k × U) ≃ₗ[k] (k × U)) where
  carrier := {g | ∀ x : k × U, (g x).1 = 0 ↔ x.1 = 0}
  one_mem' _ := Iff.rfl
  mul_mem' {a b} ha hb x := (ha (b x)).trans (hb x)
  inv_mem' {a} ha x := by simpa using (ha (a.symm x)).symm

/-- Its orbit of the first coordinate line consists of all [1:u]. -/
theorem hyperplane_orbit :
    orbit (hyperplane k U) (point k (0 : U)) = Set.range (point k : U → ℙ k (k × U)) := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    let v := g.val ((1 : k), (0 : U))
    have hv : v.1 ≠ 0 := fun h => one_ne_zero ((g.property (1,0)).mp h)
    refine ⟨v.1⁻¹ • v.2, ?_⟩
    change _ = (g.val : (k × U) ≃ₗ[k] (k × U)) • mk k (1,0) _
    rw [smul_mk]
    apply (mk_eq_mk_iff' k _ _ _ _).mpr
    refine ⟨v.1⁻¹, ?_⟩
    change v.1⁻¹ • v = (1,v.1⁻¹ • v.2)
    ext <;> simp [hv]
  · rintro ⟨u,rfl⟩
    let s := (LinearEquiv.refl k k).skewProd (LinearEquiv.refl k U) (LinearMap.toSpanSingleton k U u)
    have hs : s ∈ hyperplane k U := fun _ => Iff.rfl
    refine ⟨⟨s,hs⟩, ?_⟩
    change s • mk k ((1 : k), (0 : U)) _ = point k u
    rw [smul_mk]
    apply (mk_eq_mk_iff' k _ _ _ _).mpr
    refine ⟨1,?_⟩
    change (1 : k) • (1,u) = s (1,0)
    simp [s, LinearEquiv.skewProd_apply]

theorem card_hyperplane_orbit :
    Nat.card (orbit (hyperplane k U) (point k (0 : U))) = Nat.card U := by
  rw [hyperplane_orbit, Nat.card_range_of_injective (point_injective k)]

theorem coordinate_chart_card (m : ℕ) :
    Nat.card (orbit (hyperplane k (Fin m → k)) (point k (0 : Fin m → k))) = Nat.card k ^ m := by
  rw [card_hyperplane_orbit, Nat.card_fun]
  simp

theorem projective_card_relation [Finite k] (m : ℕ) :
    Nat.card k ^ m = Nat.card (ℙ k (Fin m → k)) * (Nat.card k - 1) + 1 := by
  simpa [Nat.card_fun] using Projectivization.card' k (Fin m → k)

section MatrixCoordinates

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transpose exchanges the two residue-field parabolics as finite sets.
The target predicates are exactly the off-diagonal coordinate predicates
in LineCount.mem_parabolic_ne and LineCount.mem_parabolic_eq. -/
def transposeParabolics (i : ι) :
    {g : GL ι k // ∀ j ≠ i, g j i = 0} ≃ {g : GL ι k // ∀ j ≠ i, g i j = 0} where
  toFun g := ⟨GeneralLinearGroup.mkOfDetNeZero (g.val.val.transpose)
    (by rw [det_transpose]; exact g.val.det_ne_zero), g.property⟩
  invFun g := ⟨GeneralLinearGroup.mkOfDetNeZero (g.val.val.transpose)
    (by rw [det_transpose]; exact g.val.det_ne_zero), g.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)

theorem equal_parabolic_cards (i : ι) :
    Nat.card {g : GL ι k // ∀ j ≠ i, g j i = 0} =
    Nat.card {g : GL ι k // ∀ j ≠ i, g i j = 0} :=
  Nat.card_congr (transposeParabolics k i)

end MatrixCoordinates

end HeckeProjective
