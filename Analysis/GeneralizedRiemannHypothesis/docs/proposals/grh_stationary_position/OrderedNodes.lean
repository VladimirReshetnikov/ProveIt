import JointQuadrature

/-! Factorization and orientation of the real nodal derivative on the two ordered
blocks. The proofs also apply when one of the blocks is empty. -/

noncomputable section
open Finset Polynomial Lagrange
namespace StationaryQuadrature

variable {L m : ℕ} (x : Fin L → ℝ) (y : Fin m → ℝ)

theorem den_derivative {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ) (i : ι) :
    den z i = (derivative (nodal univ z)).eval (z i) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal, den]

theorem joint_nodal :
    nodal univ (Sum.elim x y) = nodal univ x * nodal univ y := by
  simp [nodal, Fintype.prod_sum_type]

theorem den_left (i : Fin L) :
    den (Sum.elim x y) (.inl i) = den x i * (nodal univ y).eval (x i) := by
  rw [den_derivative, joint_nodal, derivative_mul, eval_add, eval_mul, eval_mul, den_derivative]
  simp [eval_nodal_at_node (v := x) (mem_univ i)]

theorem den_right (j : Fin m) :
    den (Sum.elim x y) (.inr j) = (nodal univ x).eval (y j) * den y j := by
  rw [den_derivative, joint_nodal, derivative_mul, eval_add, eval_mul, eval_mul, den_derivative]
  simp [eval_nodal_at_node (v := y) (mem_univ j)]

private theorem decreasing_sign {n : ℕ} {f : Fin n → ℝ} (hf : StrictAnti f) (i : Fin n) :
    0 < (-1 : ℝ) ^ i.val * den f i := by
  have hparts : univ.erase i = (Ioi i).disjUnion (Iio i) (disjoint_Ioi_Iio i) := by
    rw [Ioi_disjUnion_Iio, compl_singleton]
  rw [den, hparts, prod_disjUnion, ← Fin.card_Iio, mul_left_comm, ← prod_neg]
  simp_rw [neg_sub]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.mpr (hf (mem_Ioi.mp hj)))
    (prod_pos fun j hj ↦ sub_pos.mpr (hf (mem_Iio.mp hj)))

theorem ordered_signs (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) :
    (∀ i : Fin L, 0 < (((-1 : ℝ) ^ m) * (-1)^i.val) * den (Sum.elim x y) (.inl i)) ∧
    (∀ j : Fin m, 0 < (-(((-1 : ℝ) ^ m) * (-1)^j.val)) * den (Sum.elim x y) (.inr j)) := by
  constructor
  · intro i
    have hcross : 0 < (-1 : ℝ)^m * (nodal univ y).eval (x i) := by
      have hp : 0 < ∏ j, -(x i - y j) :=
        prod_pos fun j _ ↦ by simpa using hxy i j
      rw [prod_neg] at hp
      simpa only [card_univ, Fintype.card_fin, eval_nodal] using hp
    rw [den_left]
    convert mul_pos (decreasing_sign hx i) hcross using 1
    ring
  · intro j
    have hneg := decreasing_sign (f := fun j ↦ - y j) (fun i k hik ↦ neg_lt_neg (hy hik)) j
    have hd : den (fun j ↦ -y j) j = (-1 : ℝ)^(m-1) * den y j := by
      simp only [den]
      simp_rw [show ∀ k, -y j - -y k = -(y j - y k) by intro k; ring]
      rw [prod_neg]
      simp
    have hsign : (-1 : ℝ)^m = -(-1 : ℝ)^(m-1) := by
      have h := j.isLt
      conv_lhs => rw [show m = m-1+1 by omega, pow_succ]
      ring
    have hcross : 0 < (nodal univ x).eval (y j) := by
      rw [eval_nodal]
      exact prod_pos fun i _ ↦ sub_pos.mpr (hxy i j)
    rw [hd] at hneg
    rw [den_right, hsign]
    convert mul_pos hcross hneg using 1
    ring

/-- Signed quadrature in the node order of the GRH source. No sign or
denominator hypothesis is left for the caller. -/
theorem ordered_gram {d : ℕ} (hL : L = m + 2*d + 1)
    (hx : StrictAnti x) (hy : StrictMono y) (hxy : ∀ i j, x i < y j)
    {F G : ℝ[X]} (hF : F.natDegree ≤ m+d) (hG : G.natDegree ≤ m+d) :
    (∑ i : Fin L, (-1 : ℝ)^i.val *
        (ev (Sum.elim x y) F (.inl i) * ev (Sum.elim x y) G (.inl i))) -
      (∑ j : Fin m, (-1 : ℝ)^j.val *
        (ev (Sum.elim x y) F (.inr j) * ev (Sum.elim x y) G (.inr j))) =
      (-1 : ℝ)^m * (F.coeff (m+d) * G.coeff (m+d)) := by
  have hz := hx.injective.sumElim hy.injective (fun i j ↦ (hxy i j).ne)
  obtain ⟨hl, hr⟩ := ordered_signs x y hx hy hxy
  exact split_gram hz (by simp; omega) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
    hl hr hF hG

end StationaryQuadrature
