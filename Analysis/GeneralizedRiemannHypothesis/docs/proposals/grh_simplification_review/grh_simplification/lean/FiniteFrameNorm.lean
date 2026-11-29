import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Exact finite sampling of an invariant ultrametric norm

This file proves the algebraic norm-comparison step only. It does not import
or certify the GRH development. The frame identity is the normalized finite
Schur identity; no integral reference lattice or finite-generation assumption
appears in the hypotheses.
-/

namespace FiniteFrameNorm

open Finset

variable {K V I Γ : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [Fintype I] [Nonempty I] [LinearOrderedCommGroupWithZero Γ]

/-- The finite maximum of the sampled coefficients. -/
noncomputable def sample (v : K → Γ) (ell : V →ₗ[K] K)
    (A : I → V →ₗ[K] V) (x : V) : Γ :=
  Finset.univ.sup fun i ↦ v (ell (A i x))

/-- Ultrametricity turns a termwise common bound into a bound for a finite sum. -/
theorem norm_sum_le (ν : V → Γ) (hzero : ν 0 = 0)
    (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y))
    {J : Type*} (s : Finset J) (f : J → V) (c : Γ)
    (hf : ∀ j ∈ s, ν (f j) ≤ c) : ν (∑ j ∈ s, f j) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact (hadd _ _).trans (max_le (hf j (by simp))
      (ih (fun k hk ↦ hf k (by simp [hk]))))

/-- A finite rank-one reconstruction identity whose operators are contractions
forces exact proportionality between an ultrametric norm and its sampled
coefficient maximum. Invariance is a sufficient, stronger hypothesis. -/
theorem sample_mul_norm_eq
    (v : K → Γ) (ell : V →ₗ[K] K) (A B : I → V →ₗ[K] V)
    (frame : ∀ x y : V, ell x • y = ∑ i : I, ell (A i y) • B i x)
    (ν : V → Γ) (hzero : ν 0 = 0)
    (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y))
    (hsmul : ∀ a x, ν (a • x) = v a * ν x)
    (hA : ∀ i x, ν (A i x) ≤ ν x)
    (hB : ∀ i x, ν (B i x) ≤ ν x) (x y : V) :
    sample v ell A x * ν y = sample v ell A y * ν x := by
  classical
  have bound (x y : V) : sample v ell A x * ν y ≤ sample v ell A y * ν x := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ
      Finset.univ_nonempty (fun i ↦ v (ell (A i x)))
    change sample v ell A x = v (ell (A j x)) at hj
    calc
      sample v ell A x * ν y = ν (ell (A j x) • y) := by rw [hj, hsmul]
      _ = ν (∑ i : I, ell (A i y) • B i (A j x)) := by rw [frame]
      _ ≤ sample v ell A y * ν x := by
        apply norm_sum_le ν hzero hadd
        intro i _
        rw [hsmul]
        apply mul_le_mul' _ ((hB i _).trans (hA j x))
        simpa only [sample] using
          (Finset.le_sup (s := Finset.univ) (f := fun j ↦ v (ell (A j y)))
            (Finset.mem_univ i))
  exact le_antisymm (bound x y) (bound y x)

section Group


/-- Every ball around zero, with radius given by a nonzero reference vector,
is detected by finitely many samples. -/
theorem norm_le_iff_sample_le
    (v : K → Γ) (ell : V →ₗ[K] K) (A B : I → V →ₗ[K] V)
    (frame : ∀ x y : V, ell x • y = ∑ i : I, ell (A i y) • B i x)
    (ν : V → Γ) (hzero : ν 0 = 0)
    (hadd : ∀ x y, ν (x + y) ≤ max (ν x) (ν y))
    (hsmul : ∀ a x, ν (a • x) = v a * ν x)
    (hA : ∀ i x, ν (A i x) ≤ ν x)
    (hB : ∀ i x, ν (B i x) ≤ ν x)
    (x y : V) (hx : ν x ≠ 0) (hsx : sample v ell A x ≠ 0) :
    ν y ≤ ν x ↔ sample v ell A y ≤ sample v ell A x := by
  have heq := sample_mul_norm_eq v ell A B frame ν hzero hadd hsmul hA hB x y
  constructor
  · intro h
    apply (mul_le_mul_iff_left₀ (pos_iff_ne_zero.mpr hx)).mp
    rw [← heq]
    exact mul_le_mul_right h _
  · intro h
    apply (mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr hsx)).mp
    rw [heq]
    exact mul_le_mul_left h _

end Group

#print axioms sample_mul_norm_eq
#print axioms norm_le_iff_sample_le

end FiniteFrameNorm
