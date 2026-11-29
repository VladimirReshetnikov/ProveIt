import Mathlib.LinearAlgebra.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! # Isotropic complements in a finite linking module

After choosing one isotropic complement, use coordinates `A × B` with
the original isotropic submodule `0 × B` and its complement `A × 0`.
The cross pairing can take values in a torsion module such as `K/O`.
No freeness, nonsingularity, or invertibility of 2 enters this lemma.
-/

namespace RallisShell

variable {R A B V : Type*} [Ring R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B]

private theorem graph_complement (f : A →ₗ[R] B) :
    IsCompl f.graph (LinearMap.ker (LinearMap.fst R A B)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨x,y⟩ hgraph hker
    change y = f x at hgraph
    change x = 0 at hker
    exact Prod.ext hker (by simpa [hker] using hgraph)
  · apply Submodule.codisjoint_iff_exists_add_eq.mpr
    rintro ⟨x,y⟩
    exact ⟨(x,f x), (0,y-f x), rfl, rfl, Prod.ext (add_zero x) (by simp)⟩

private theorem complement_is_graph {C : Submodule R (A × B)}
    (hc : IsCompl C (LinearMap.ker (LinearMap.fst R A B))) :
    ∃ f : A →ₗ[R] B, C = f.graph := by
  apply Submodule.exists_eq_graph
  constructor
  · intro x y h
    have hk : (x : A × B) - y ∈ LinearMap.ker (LinearMap.fst R A B) := sub_eq_zero.mpr h
    have heq := Submodule.disjoint_def.mp hc.disjoint _ (C.sub_mem x.prop y.prop) hk
    exact Subtype.ext (sub_eq_zero.mp heq)
  · intro x
    obtain ⟨u, v, hu, hv, huv⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint (x,0)
    change v.1 = 0 at hv
    exact ⟨⟨u,hu⟩, by simpa [hv] using congrArg Prod.fst huv⟩

private theorem graph_injective : Function.Injective (LinearMap.graph : (A →ₗ[R] B) → _) := by
  intro f g h
  ext x
  have hg : (x, f x) ∈ g.graph := h ▸ (show (x, f x) ∈ f.graph from rfl)
  exact hg

variable [AddZeroClass V]

/-- The two cross terms of the Hermitian form for the chosen isotropic splitting.
The generality of the two functions also permits different conventions on the linear slot. -/
def hyperbolicPair (pair : A → B → V) (conj : V → V) (x y : A × B) : V :=
  pair x.1 y.2 + conj (pair y.1 x.2)

def IsSkew (pair : A → B → V) (conj : V → V) (f : A →ₗ[R] B) : Prop :=
  ∀ x y : A, pair x (f y) + conj (pair y (f x)) = 0

def TotallyIsotropic (pair : A → B → V) (conj : V → V) (C : Submodule R (A × B)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, hyperbolicPair pair conj x y = 0

theorem isotropic_graph_iff (pair : A → B → V) (conj : V → V) (f : A →ₗ[R] B) :
    TotallyIsotropic pair conj f.graph ↔ IsSkew pair conj f := by
  constructor
  · intro h x y
    exact h (x, f x) rfl (y, f y) rfl
  · intro h x hx y hy
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    change u = f x at hx
    change v = f y at hy
    subst u
    subst v
    exact h x y

/-- Graph formation gives an equivalence onto all totally isotropic complements. -/
noncomputable def skewEquivIsotropicComplement (pair : A → B → V) (conj : V → V) :
    {f : A →ₗ[R] B // IsSkew pair conj f} ≃
      {C : Submodule R (A × B) // IsCompl C (LinearMap.ker (LinearMap.fst R A B)) ∧
        TotallyIsotropic pair conj C} :=
  Equiv.ofBijective (fun f ↦ ⟨f.val.graph, graph_complement f.val,
    (isotropic_graph_iff pair conj f.val).mpr f.prop⟩) (by
    constructor
    · intro f g h
      exact Subtype.ext (graph_injective (congrArg Subtype.val h))
    · intro C
      obtain ⟨f, hf⟩ := complement_is_graph C.prop.1
      refine ⟨⟨f, (isotropic_graph_iff pair conj f).mp (hf ▸ C.prop.2)⟩, ?_⟩
      exact Subtype.ext hf.symm)

theorem card_isotropicComplements (pair : A → B → V) (conj : V → V) :
    Nat.card {C : Submodule R (A × B) // IsCompl C (LinearMap.ker (LinearMap.fst R A B)) ∧
        TotallyIsotropic pair conj C} =
      Nat.card {f : A →ₗ[R] B // IsSkew pair conj f} :=
  Nat.card_congr (skewEquivIsotropicComplement pair conj).symm

#print axioms skewEquivIsotropicComplement
#print axioms card_isotropicComplements

end RallisShell
