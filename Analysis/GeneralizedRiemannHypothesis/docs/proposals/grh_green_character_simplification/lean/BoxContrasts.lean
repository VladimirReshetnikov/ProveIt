import Mathlib.Tactic.Group
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Integral coordinate model for line sums on a product of finite sets.
    The zero coordinate is the anchor in each factor. -/
namespace BoxContrasts

open scoped BigOperators

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- Cosets represented by g*a and g*b can coincide only when a and b agree
modulo K, provided a,b lie in a larger level with trivial rational stabilizer
at g. The displayed relation is the usual witness for a double-coset equality. -/
theorem noCollision {G : Type*} [Group G] {Γ K C : Subgroup G}
    {g a b γ k : G} (hKC : K ≤ C) (ha : a ∈ C) (hb : b ∈ C)
    (hγ : γ ∈ Γ) (hk : k ∈ K)
    (hfree : ∀ s ∈ Γ, g⁻¹ * s * g ∈ C → s = 1)
    (hrel : γ * (g * a) * k = g * b) : a⁻¹ * b ∈ K := by
  have hconj : g⁻¹ * γ * g = b * k⁻¹ * a⁻¹ := calc
    _ = g⁻¹ * (γ * (g * a) * k) * k⁻¹ * a⁻¹ := by group
    _ = _ := by rw [hrel]; group
  have htriv := hfree γ hγ (hconj ▸ C.mul_mem (C.mul_mem hb (C.inv_mem (hKC hk))) (C.inv_mem ha))
  subst γ
  have hab : a * k = b := by
    simpa only [one_mul, mul_assoc, mul_right_inj] using hrel
  simpa [← hab] using hk

/-- Families of zero sum on one axis. The coefficient module M can itself be the
module of families already satisfying the conditions on all earlier axes. -/
def line (r : ℕ) : Submodule R (Fin (r+1) → M) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    change ∑ i, (v i + w i) = 0
    rw [Finset.sum_add_distrib, hv, hw, add_zero]
  smul_mem' := by
    intro a v hv
    change ∑ i, a • v i = 0
    rw [← Finset.smul_sum, hv, smul_zero]

/-- Deleting the anchor is an isomorphism; the inverse fills it with minus the sum. -/
def deleteAnchor (r : ℕ) : line R M r ≃ₗ[R] (Fin r → M) where
  toFun v i := v.1 i.succ
  invFun w := ⟨Fin.cons (-∑ i, w i) w, by
    change ∑ i, Fin.cons (-∑ j, w j) w i = 0
    simp [Fin.sum_univ_succ]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h := v.property
      change ∑ j, v.val j = 0 at h
      rw [Fin.sum_univ_succ] at h
      simpa using (eq_neg_of_add_eq_zero_left h).symm
    · simp
  right_inv w := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tensors of one-axis difference vectors come from successive applications of
this formula. The cases require no inverses of integers in the coefficient ring. -/
theorem extendSingle (r : ℕ) (i : Fin r) (m : M) :
    ((deleteAnchor R M r).symm (Pi.single i m : Fin r → M)).val =
      Fin.cons (α := fun _ : Fin (r + 1) ↦ M) (-m) (Pi.single i m : Fin r → M) := by
  change Fin.cons (α := fun _ : Fin (r + 1) ↦ M) (-∑ j, (Pi.single i m : Fin r → M) j) (Pi.single i m : Fin r → M) = _
  congr 2
  simp [Pi.single_apply]


/-- Each listed size is the number of non-anchor choices on that axis. -/
def Cells : List ℕ → Type
  | [] => Unit
  | r :: rs => Fin (r+1) × Cells rs

def Interior : List ℕ → Type
  | [] => Unit
  | r :: rs => Fin r × Interior rs

def balanced : (rs : List ℕ) → Submodule R (Cells rs → M)
  | [] => ⊤
  | r :: rs =>
    { carrier := {v | (∀ i : Fin (r+1), (fun x : Cells rs ↦ v (i,x)) ∈ balanced rs) ∧
                         (∀ x : Cells rs, ∑ i, v (i,x) = 0)}
      zero_mem' := ⟨fun _ ↦ (balanced rs).zero_mem, fun x ↦ by
        change ∑ _ : Fin (r+1), (0 : M) = 0
        simp⟩
      add_mem' := by
        intro v w hv hw
        exact ⟨fun i ↦ (balanced rs).add_mem (hv.1 i) (hw.1 i), fun x ↦ by
          change ∑ i, (v (i,x) + w (i,x)) = 0
          simp [Finset.sum_add_distrib, hv.2 x, hw.2 x]⟩
      smul_mem' := by
        intro a v hv
        exact ⟨fun i ↦ (balanced rs).smul_mem a (hv.1 i), fun x ↦ by
          change ∑ i, a • v (i,x) = 0
          simp [← Finset.smul_sum, hv.2 x]⟩ }

/-- Curry off one axis, including its zero-sum constraint. -/
def slices (r : ℕ) (rs : List ℕ) :
    balanced R M (r :: rs) ≃ₗ[R] line R (balanced R M rs) r where
  toFun v := ⟨fun i ↦ ⟨fun x ↦ v.1 (i,x), v.2.1 i⟩, by
    apply Subtype.ext
    funext x
    simpa using v.2.2 x⟩
  invFun v := ⟨fun p ↦ (v.1 p.1).1 p.2, fun i ↦ (v.1 i).2, fun x ↦ by
    have h := v.2
    change ∑ i, v.1 i = 0 at h
    simpa using congrArg (fun (w : balanced R M rs) ↦ w.1 x) h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Apply a slice equivalence and un-curry the result. -/
def stack {X I A : Type*} [AddCommGroup A] [Module R A]
    (e : A ≃ₗ[R] (X → M)) : (I → A) ≃ₗ[R] ((I × X) → M) where
  toFun v p := e (v p.1) p.2
  invFun v i := e.symm (fun x ↦ v (i,x))
  left_inv v := by funext i; change e.symm (e (v i)) = v i; exact e.symm_apply_apply _
  right_inv v := by funext p; exact congrFun (e.apply_symm_apply _) p.2
  map_add' v w := by funext p; simp
  map_smul' a v := by funext p; simp

/-- All line sums zero iff the interior entries can be prescribed freely. -/
def restrictInterior : (rs : List ℕ) → balanced R M rs ≃ₗ[R] (Interior rs → M)
  | [] => Submodule.topEquiv
  | r :: rs => ((slices R M r rs).trans (deleteAnchor R (balanced R M rs) r)).trans
      (stack R M (restrictInterior rs))

instance cellsFintype : (rs : List ℕ) → Fintype (Cells rs)
  | [] => inferInstanceAs (Fintype Unit)
  | r :: rs =>
      letI := cellsFintype rs
      inferInstanceAs (Fintype (Fin (r+1) × Cells rs))

instance interiorFintype : (rs : List ℕ) → Fintype (Interior rs)
  | [] => inferInstanceAs (Fintype Unit)
  | r :: rs =>
      letI := interiorFintype rs
      inferInstanceAs (Fintype (Fin r × Interior rs))

theorem cardInterior (rs : List ℕ) : Fintype.card (Interior rs) = rs.prod := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      change Fintype.card (Fin r × Interior rs) = r * rs.prod
      simp [ih]

theorem cardCells (rs : List ℕ) : Fintype.card (Cells rs) = (rs.map Nat.succ).prod := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      change Fintype.card (Fin (r+1) × Cells rs) = (r+1) * (rs.map Nat.succ).prod
      simp [ih]

theorem ramifiedRank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (rs : List ℕ) :
    Module.finrank K (balanced K V rs) = rs.prod * Module.finrank K V := by
  rw [(restrictInterior K V rs).finrank_eq]
  change Module.finrank K (Interior rs → V) = rs.prod * Module.finrank K V
  rw [Module.finrank_pi_fintype K (M := fun _ : Interior rs ↦ V)]
  simp [cardInterior]

end BoxContrasts
#print axioms BoxContrasts.deleteAnchor
#print axioms BoxContrasts.extendSingle

#print axioms BoxContrasts.restrictInterior

#print axioms BoxContrasts.ramifiedRank

#print axioms BoxContrasts.noCollision
