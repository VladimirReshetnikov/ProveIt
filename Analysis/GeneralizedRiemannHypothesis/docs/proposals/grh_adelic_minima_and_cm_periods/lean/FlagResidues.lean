import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Basic

/-! The integral-coordinate part of the lattice count. Coordinates belong to
successive free quotients of a flag. The largest occupied level controls the
length from below. Two points in a set of diameter < A cannot have the same
coordinate residues modulo the indicated powers of two. -/

namespace DyadicMinima
open Finset

theorem injectiveOn_residues {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (level : ι → ℕ) (e : ℕ → ℕ) (he : Antitone e)
    (length : (ι → ℤ) → K) (lambda : ℕ → K) (A : K) (S : Set (ι → ℤ))
    (hscale : ∀ (q : ℕ) (u : ι → ℤ),
      length (fun i => (2 : ℤ)^q * u i) = (2 : K)^q * length u)
    (hlower : ∀ (u : ι → ℤ) (j : ι), u j ≠ 0 → (∀ i, u i ≠ 0 → level i ≤ level j) →
      lambda (level j) ≤ length u)
    (hsize : ∀ j : ι, A ≤ (2 : K)^(e (level j)) * lambda (level j))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, length (fun i => x i - y i) < A) :
    Set.InjOn (fun x : ι → ℤ => fun i => x i % (2 : ℤ)^(e (level i))) S := by
  classical
  intro x hx y hy residues
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
  let support := univ.filter fun i => x i ≠ y i
  have hsup (i) : i ∈ support ↔ x i ≠ y i := by simp [support]
  obtain ⟨j, hj, hjmax⟩ := support.exists_max_image level ⟨i₀, (hsup i₀).2 hi₀⟩
  let q := e (level j)
  have hdiv (i : ι) : (2 : ℤ)^q ∣ x i - y i := by
    by_cases hxy : x i = y i
    · simp [hxy]
    · have hd : (2 : ℤ)^(e (level i)) ∣ x i - y i :=
        Int.modEq_iff_dvd.mp (show Int.ModEq ((2 : ℤ)^(e (level i))) (y i) (x i) from
          (congrFun residues i).symm)
      exact (pow_dvd_pow 2 (he (hjmax i ((hsup i).2 hxy)))).trans hd
  choose u hu using hdiv
  have hun (i : ι) : u i ≠ 0 ↔ x i ≠ y i := by
    calc
      u i ≠ 0 ↔ (2 : ℤ)^q * u i ≠ 0 := by simp
      _ ↔ x i - y i ≠ 0 := by rw [hu]
      _ ↔ x i ≠ y i := sub_ne_zero
  have hlong := hlower u j ((hun j).2 ((hsup j).1 hj)) fun i hi =>
    hjmax i ((hsup i).2 ((hun i).1 hi))
  have hlen : length (fun i => x i - y i) = (2 : K)^q * length u := by
    simp_rw [hu]
    exact hscale q u
  have hcompare : A ≤ length (fun i => x i - y i) := by
    rw [hlen]
    exact (hsize j).trans (mul_le_mul_of_nonneg_left hlong (pow_nonneg (by norm_num) _))
  exact (hdiam x hx y hy).not_ge hcompare

#print axioms injectiveOn_residues
end DyadicMinima
