import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Module.LinearMap.End

/-! A single upper triangular block power supplies both contraction identities.
    The coefficient ring may be noncommutative. -/
namespace NormHomotopy

open Finset

variable {R : Type*} [Ring R]

def block (a u : R) : Matrix (Fin 2) (Fin 2) R := !![a, u; 0, a]

theorem block_mul (a u b v : R) :
    block a u * block b v = block (a * b) (a * v + u * b) := by
  simp [block]

/-- The upper right entry is the sum over all possible placements of s. -/
theorem block_pow (D s : R) (n : ℕ) :
    block D s ^ n = block (D ^ n) (∑ j ∈ range n, D ^ (n-1-j) * s * D ^ j) := by
  induction n with
  | zero => simp [block, Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ' (block D s), ih, block_mul, pow_succ' D, sum_range_succ]
    congr 1
    simp only [Nat.add_one_sub_one, Nat.sub_self, pow_zero, one_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have he : n - j = (n-1-j)+1 := by have := mem_range.mp hj; omega
    rw [he, pow_succ']
    simp [mul_assoc]

/-- The two orders of multiplication of M and M^(p-1) give the two
    homotopies for the alternating maps D and D^(p-1). -/
theorem homotopies_of_block_pow (D s : R) {p : ℕ} (hp : 0 < p)
    (h : block D s ^ p = block 0 1) :
    ∃ u : R, D * u + s * D^(p-1) = 1 ∧ D^(p-1) * s + u * D = 1 := by
  let u := ∑ j ∈ range (p-1), D ^ (p-1-1-j) * s * D ^ j
  have hu : block D s ^ (p-1) = block (D ^ (p-1)) u := block_pow D s (p-1)
  have hsuc : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hl : block D s * block (D ^ (p-1)) u = block 0 1 := by
    rw [← hu, ← pow_succ', hsuc, h]
  have hr : block (D ^ (p-1)) u * block D s = block 0 1 := by
    rw [← hu, ← pow_succ, hsuc, h]
  rw [block_mul] at hl hr
  exact ⟨u, congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hl,
    congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hr⟩

/-- Both kernel--image equalities follow directly, even for infinite
    coefficient modules. Each preimage is given by one of the homotopies. -/
theorem exact_pair {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (D s : Module.End k V) {p : ℕ} (hp : 0 < p) (h : block D s ^ p = block 0 1) :
    LinearMap.ker D = LinearMap.range (D ^ (p-1)) ∧
      LinearMap.ker (D ^ (p-1)) = LinearMap.range D := by
  obtain ⟨u, hl, hr⟩ := homotopies_of_block_pow D s hp h
  have hn : D^p = 0 := by
    rw [block_pow] at h
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) (Module.End k V) => M 0 0) h
  have hsuc : p - 1 + 1 = p := Nat.sub_add_cancel hp
  constructor
  · ext x
    constructor
    · intro hx
      change D x = 0 at hx
      refine ⟨s x, ?_⟩
      simpa [Module.End.mul_apply, hx] using DFunLike.congr_fun hr x
    · rintro ⟨y, rfl⟩
      change D ((D ^ (p-1)) y) = 0
      rw [← Module.End.mul_apply, ← pow_succ', hsuc, hn]
      rfl
  · ext x
    constructor
    · intro hx
      change (D ^ (p-1)) x = 0 at hx
      refine ⟨u x, ?_⟩
      simpa [Module.End.mul_apply, hx] using DFunLike.congr_fun hl x
    · rintro ⟨y, rfl⟩
      change (D ^ (p-1)) (D y) = 0
      rw [← Module.End.mul_apply, ← pow_succ, hsuc, hn]
      rfl

#print axioms block_pow
#print axioms exact_pair

end NormHomotopy
