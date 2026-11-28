import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-! Normalized sections of a line of complex functions and bounds from finitely many representatives. -/
namespace CMHomothety

/-- Evaluation at zero identifies any two normalized elements of a line of functions. -/
theorem normalized_eq {S : Submodule ℂ (ℂ → ℂ)} {f g : ℂ → ℂ}
    (hr : Module.finrank ℂ S = 1) (hf : f ∈ S) (hg : g ∈ S)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) : f = g := by
  have hne : f ≠ 0 := fun h ↦ by simp [h] at hf₀
  have hs := eq_span_singleton_of_mem_of_finrank_eq_one hr hf hne
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a • f = g := Submodule.mem_span_singleton.1 (hs.le hg)
  have hone : a = 1 := by simpa [hf₀, hg₀] using congrFun ha 0
  simpa [hone] using ha

/-- Apply normalized uniqueness to the degree-one pullback and evaluate the
translation compatibility law at zero. The two operators may depend on the lattice. -/
theorem translated_at_zero {S : Submodule ℂ (ℂ → ℂ)} {f g : ℂ → ℂ} {c u : ℂ}
    (T U : ℂ → (ℂ → ℂ) → ℂ → ℂ) (hr : Module.finrank ℂ S = 1)
    (hf : f ∈ S) (hc : (fun z : ℂ ↦ g (c * z)) ∈ S)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1)
    (htrans : T u (fun z : ℂ ↦ g (c * z)) = fun z : ℂ ↦ U (c * u) g (c * z)) :
    U (c * u) g 0 = T u f 0 := by
  have h := normalized_eq hr hf hc hf₀ (by simpa using hg₀)
  simpa only [mul_zero, ← h] using (congrFun htrans 0).symm

/-- A scalar function has a common bound if every value occurs among the compact ranges
of finitely many representatives. No topology on the object or parameter type is needed. -/
theorem bounded_via_representatives {I C U : Type*} [Finite I] (rep : I → C)
    (v : C → U → ℝ) (hcompact : ∀ i, IsCompact (Set.range (v (rep i))))
    (hcover : ∀ c u, ∃ i t, v (rep i) t = v c u) :
    ∃ M : ℝ, ∀ c u, v c u ≤ M := by
  obtain ⟨M, hM⟩ : BddAbove (⋃ i, Set.range (v (rep i))) :=
    (isCompact_iUnion hcompact).bddAbove
  refine ⟨M, fun c u ↦ ?_⟩
  obtain ⟨i, t, ht⟩ := hcover c u
  exact hM (Set.mem_iUnion.2 ⟨i, t, ht⟩)

/-- The covolume formula for the same ideal before and after a scalar change. -/
theorem area_scale (a v : ℂˣ) (N D A B : ℝ)
    (hA : A = ‖v.val‖ ^ 2 * N * D / 2)
    (hB : B = ‖(a * v).val‖ ^ 2 * N * D / 2) :
    (a : ℂ) * (starRingEnd ℂ) a * (A : ℂ) = (1 : ℂ) * B := by
  rw [Complex.mul_conj', one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  rw [hA, hB, Units.val_mul, norm_mul]
  ring

/-- A multiplicative presentation of scaled ideals transports membership by the
ratio of the two scalars. The ideal and lattice types can be different. -/
theorem scaled_lattice_map {I L K : Type*} [Monoid I] [Monoid L] [Membership ℂ L]
    (scaled : ℂˣ × I →* L) (contains : K → I → Prop) (emb : K → ℂ)
    (mem_scaled : ∀ (v : ℂˣ) (J : I) (x : ℂ),
      x ∈ scaled (v, J) ↔ ∃ y : K, contains y J ∧ (v : ℂ) * emb y = x)
    (C D : L) (c v : ℂˣ) (I₀ : I)
    (hc : D = scaled (c, 1) * C) (hv : C = scaled (v, I₀)) :
    D = scaled (c * v, I₀) ∧ ∀ x : ℂ, x ∈ C → (c : ℂ) * x ∈ D := by
  have hd : D = scaled (c * v, I₀) := by
    rw [hc, hv, ← map_mul, Prod.mk_mul_mk, one_mul]
  refine ⟨hd, fun x hx ↦ ?_⟩
  rw [hv, mem_scaled] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [hd, mem_scaled]
  exact ⟨y, hy, by simp [mul_assoc]⟩

end CMHomothety

#print axioms CMHomothety.normalized_eq
#print axioms CMHomothety.bounded_via_representatives
#print axioms CMHomothety.area_scale
#print axioms CMHomothety.translated_at_zero
#print axioms CMHomothety.scaled_lattice_map
