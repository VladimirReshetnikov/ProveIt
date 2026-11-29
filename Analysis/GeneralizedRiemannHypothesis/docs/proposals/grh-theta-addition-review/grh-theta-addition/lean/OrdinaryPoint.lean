import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Max

namespace JetBasis

/-- Distinct powers of the same zero, times continuous nonvanishing factors,
are linearly independent. The common zero can have any multiplicity. -/
theorem ordinaryPoint_independent {I : Type*}
    (s : ℂ → ℂ) (u : I → ℂ → ℂ) (r : I → ℕ) (hr : Function.Injective r)
    (hs : Continuous s) (hu : ∀ i, Continuous (u i))
    (hs0 : s 0 = 0) (hu0 : ∀ i, u i 0 = 1)
    (hd : Dense {z | s z ≠ 0}) :
    LinearIndependent ℂ (fun i z ↦ s z ^ r i * u i z) := by
  classical
  rw [linearIndependent_iff']
  intro A g h i hi
  by_contra hne
  let B := A.filter fun k ↦ g k ≠ 0
  have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hne⟩⟩
  obtain ⟨j,hj,hmin⟩ := B.exists_min_image r hB
  have hgj := (Finset.mem_filter.mp hj).2
  let f : ℂ → ℂ := fun z ↦ ∑ k ∈ B, g k * s z ^ (r k - r j) * u k z
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hzero : Set.EqOn f 0 {z | s z ≠ 0} := by
    intro z hz
    change f z = 0
    apply (mul_left_cancel₀ (pow_ne_zero (r j) hz))
    have heq : s z ^ r j * f z = ∑ k ∈ B, g k * (s z ^ r k * u k z) := by
      dsimp [f]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [show s z ^ r j * (g k * s z ^ (r k - r j) * u k z) =
          g k * ((s z ^ r j * s z ^ (r k-r j)) * u k z) by ring,
        ← pow_add, Nat.add_sub_of_le (hmin k hk)]
    rw [mul_zero, heq]
    have hAll := congrFun h z
    have hinactive (k : I) : (if g k ≠ 0 then g k * (s z ^ r k * u k z) else 0) =
        g k * (s z ^ r k * u k z) := by by_cases h : g k = 0 <;> simp [h]
    simpa only [B, Finset.sum_filter, hinactive, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using hAll
  have hf0 : f 0 = 0 := congrFun (hf.ext_on hd continuous_zero hzero) 0
  change ∑ k ∈ B, g k * s 0 ^ (r k - r j) * u k 0 = 0 at hf0
  rw [Finset.sum_eq_single j] at hf0
  · exact hgj (by simpa [hu0] using hf0)
  · intro k hk hkj
    have hp : r j < r k := lt_of_le_of_ne (hmin k hk) (fun e ↦ hkj (hr e).symm)
    simp [hs0, Nat.sub_ne_zero_of_lt hp]
  · exact fun h ↦ False.elim (h hj)

#print axioms ordinaryPoint_independent
end JetBasis
