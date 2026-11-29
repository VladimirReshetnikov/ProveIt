import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Max

namespace JetBasis

/-- A coefficient functional detects the first nonzero scalar in a finite relation.
The jet functionals may be defined on any vector space of sections. -/
theorem independent_of_distinct_pivots {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : I → V) (jet : ℕ → V →ₗ[K] K) (order : I → ℕ)
    (separate : Function.Injective order)
    (below : ∀ i k, k < order i → jet k (v i) = 0)
    (pivot : ∀ i, jet (order i) (v i) = 1) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s g h i hi
  by_contra hne
  let S := s.filter fun j ↦ g j ≠ 0
  have hn : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image order hn
  obtain ⟨hjs, hgj⟩ := Finset.mem_filter.mp hj
  have hsum := congrArg (jet (order j)) h
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hsum
  rw [Finset.sum_eq_single j] at hsum
  · exact hgj (by simpa [pivot] using hsum)
  · intro k hk hkj
    by_cases h0 : g k = 0
    · simp [h0]
    · have hle := hmin k (Finset.mem_filter.mpr ⟨hk, h0⟩)
      have hlt : order j < order k := lt_of_le_of_ne hle (fun h ↦ hkj (separate h).symm)
      rw [below k _ hlt, mul_zero]
  · exact fun h ↦ False.elim (h hjs)

/-- Admissible weighted exponents in a degree-m elliptic theta section. -/
def Exponents (m : ℕ) := {e : ℕ × ℕ × ℕ // e.2.2 ≤ 1 ∧ e.1 + 2 * e.2.1 + 3 * e.2.2 = m}

def jetOrder {m : ℕ} (e : Exponents m) := 2 * e.1.2.1 + e.1.2.2

theorem jetOrder_injective (m : ℕ) : Function.Injective (@jetOrder m) := by
  rintro ⟨⟨a,b,c⟩, hc, h⟩ ⟨⟨u,v,w⟩, hw, h'⟩ he
  simp [jetOrder] at he
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  dsimp at *
  omega

/-- The possible pole weights 2b+3c are 0 and 2,...,m. Compact them to Fin m. -/
def indexEquiv {m : ℕ} (hm : 0 < m) : Exponents m ≃ Fin m where
  toFun
    | ⟨(a,b,c), hc, h⟩ => ⟨2*b+3*c-1, by dsimp at *; omega⟩
  invFun i := by
    let w := if i.val = 0 then 0 else i.val + 1
    exact ⟨(m-w,(w-3*(w%2))/2,w%2), by
      dsimp
      have h := i.isLt
      dsimp [w]
      split <;> omega⟩
  left_inv := by
    rintro ⟨⟨a,b,c⟩,hc,h⟩
    apply Subtype.ext
    dsimp at *
    change c ≤ 1 at hc
    change a + 2*b + 3*c = m at h
    split <;> (simp only [Prod.mk.injEq]; omega)
  right_inv := by
    rintro ⟨i,hi⟩
    apply Fin.ext
    dsimp
    split <;> omega

#print axioms independent_of_distinct_pivots
#print axioms jetOrder_injective
#print axioms indexEquiv
end JetBasis
