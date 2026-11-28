import JointQuadrature
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic

/-! Complex independence of the flag and its behavior under the diagonal operator. -/

noncomputable section
open Finset Polynomial Lagrange
namespace StationaryQuadrature

variable {L m d : ℕ} (z : Fin L ⊕ Fin m → ℝ)

theorem flag_eval (a : ℕ) (i : Fin L) :
    ev z (flagColumn z a) (.inl i) =
      z (.inl i)^a * ev z (nodal univ (z ∘ Sum.inr)) (.inl i) := by
  simp [ev, flagColumn, mul_div_assoc]

theorem flag_shift (a : ℕ) (i : Fin L) :
    z (.inl i) * ev z (flagColumn z a) (.inl i) =
      ev z (flagColumn z (a+1)) (.inl i) := by
  simp only [flag_eval, pow_succ]
  ring

/-- Any family with the specified left-hand coordinates is independent.
This includes direct sums with an arbitrary common block and reindexings. -/
theorem flag_independent {I : Type*} (left : Fin L → I) (v : Fin (d+1) → I → ℂ)
    (hv : ∀ a i, v a (left i) = (ev z (flagColumn z a.val) (.inl i) : ℂ))
    (hz : Function.Injective z) (hd : d < L) : LinearIndependent ℂ v := by
  have hq (i : Fin L) : (nodal univ (z ∘ Sum.inr)).eval (z (.inl i)) ≠ 0 :=
    eval_nodal_not_at_node fun j _ ↦ hz.ne (by simp)
  have hw (i : Fin L) : ev z (nodal univ (z ∘ Sum.inr)) (.inl i) ≠ 0 := by
    have hn : den z (.inl i) ≠ 0 := prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hz.ne (ne_of_mem_erase hj).symm)
    exact div_ne_zero (hq i) (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hn))
  let t (i : Fin (d+1)) : Fin L := i.castLE hd
  have ht : Function.Injective fun i : Fin (d+1) ↦ (z (.inl (t i)) : ℂ) :=
    Complex.ofReal_injective.comp ((hz.comp Sum.inl_injective).comp (Fin.castLE_injective hd))
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  apply congrFun
  refine Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero ht fun i ↦ ?_
  have h := congrFun hc (left (t i))
  have h' : (∑ a : Fin (d+1), c a * (z (.inl (t i)) : ℂ)^a.val) *
      (ev z (nodal univ (z ∘ Sum.inr)) (.inl (t i)) : ℂ) = 0 := by
    simpa [sum_mul, mul_assoc, hv, flag_eval] using h
  exact (mul_eq_zero.mp h').resolve_right (Complex.ofReal_ne_zero.mpr (hw (t i)))

end StationaryQuadrature
