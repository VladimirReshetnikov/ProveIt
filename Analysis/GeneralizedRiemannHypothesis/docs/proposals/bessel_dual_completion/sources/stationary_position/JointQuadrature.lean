import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Real.Sqrt

/-!
Signed quadrature for the real nodes of a stationary position.
The unnormalized weights use products of node differences. No GRH imports are needed.
-/
noncomputable section

open Finset Polynomial Lagrange
namespace StationaryQuadrature

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Derivative of the monic combined nodal polynomial, evaluated at a node. -/
def den (z : ι → ℝ) (i : ι) : ℝ := ∏ j ∈ univ.erase i, (z i - z j)

/-- Evaluation in coordinates normalized by the absolute value of the nodal derivative. -/
def ev (z : ι → ℝ) (F : ℝ[X]) (i : ι) : ℝ := F.eval (z i) / √|den z i|

theorem combined {z : ι → ℝ} (hz : Function.Injective z) {h : ℕ}
    (hc : Fintype.card ι = h + h + 1) {F G : ℝ[X]}
    (hf : F.natDegree ≤ h) (hg : G.natDegree ≤ h) :
    ∑ i, F.eval (z i) * G.eval (z i) / den z i = F.coeff h * G.coeff h := by
  have hd : (F * G).natDegree < Fintype.card ι := by
    have := natDegree_mul_le (p := F) (q := G)
    omega
  have heq := Lagrange.coeff_eq_sum (s := univ) hz.injOn
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by simpa using hd)))
  have hc' : Fintype.card ι - 1 = h + h := by omega
  simpa only [card_univ, hc', eval_mul, den, coeff_mul_add_eq_of_natDegree_le hf hg]
    using heq.symm

private theorem signed_entry (u v D s : ℝ) (hs : |s| = 1) (hpos : 0 < s * D) :
    s * ((u / √|D|) * (v / √|D|)) = u * v / D := by
  have hD : D ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have ha : |D| = s * D := by simpa [abs_mul, hs] using abs_of_pos hpos
  have hs' : s ≠ 0 := left_ne_zero_of_mul hpos.ne'
  rw [div_mul_div_comm, Real.mul_self_sqrt (abs_nonneg _), ha]
  field_simp

/-- The difference of the two signed Gram forms has rank at most one on polynomials
of degree at most h. The sign hypotheses refer only to scalar products of differences. -/
theorem split_gram {z : ι ⊕ κ → ℝ} (hz : Function.Injective z) {h : ℕ}
    (hc : Fintype.card (ι ⊕ κ) = h + h + 1) {s : ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hs : |s| = 1) (ha : ∀ i, |a i| = 1) (hb : ∀ j, |b j| = 1)
    (hl : ∀ i, 0 < (s * a i) * den z (.inl i))
    (hr : ∀ j, 0 < (-(s * b j)) * den z (.inr j))
    {F G : ℝ[X]} (hf : F.natDegree ≤ h) (hg : G.natDegree ≤ h) :
    (∑ i, a i * (ev z F (.inl i) * ev z G (.inl i))) -
      (∑ j, b j * (ev z F (.inr j) * ev z G (.inr j))) =
      s * (F.coeff h * G.coeff h) := by
  have h := combined hz hc hf hg
  rw [Fintype.sum_sum_type] at h
  have hleft (i : ι) := signed_entry (F.eval (z (.inl i))) (G.eval (z (.inl i)))
    _ _ (by simp [abs_mul, hs, ha]) (hl i)
  have hright (j : κ) := signed_entry (F.eval (z (.inr j))) (G.eval (z (.inr j)))
    _ _ (by simp [abs_mul, hs, hb]) (hr j)
  simp only [← hleft, ← hright, neg_mul, mul_assoc, ← mul_sum, sum_neg_distrib] at h
  have hs2 : s * s = 1 := by
    rw [← sq, ← sq_abs, hs, one_pow]
  calc
    _ = s * (s * (∑ i, a i * (ev z F (.inl i) * ev z G (.inl i))) -
          s * (∑ j, b j * (ev z F (.inr j) * ev z G (.inr j)))) := by
        rw [mul_sub, ← mul_assoc, hs2, ← mul_assoc, hs2, one_mul, one_mul]
    _ = _ := by simpa only [ev, sub_eq_add_neg] using congrArg (s * ·) h


section Columns

variable {L m d : ℕ} (z : Fin L ⊕ Fin m → ℝ)

/-- These columns evaluate to the standard basis at the normalized right-hand nodes. -/
def smallColumn (j : Fin m) : ℝ[X] :=
  C (√|den z (.inr j)|) * Lagrange.basis univ (z ∘ Sum.inr) j

/-- The remaining columns vanish on the right-hand nodes. -/
def flagColumn (a : ℕ) : ℝ[X] := X ^ a * nodal univ (z ∘ Sum.inr)

theorem smallColumn_value (hz : Function.Injective z) (j k : Fin m) :
    ev z (smallColumn z j) (.inr k) = if j = k then 1 else 0 := by
  have hy : Function.Injective (z ∘ Sum.inr) := hz.comp Sum.inr_injective
  have hn : den z (.inr j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi ↦
    sub_ne_zero.2 (hz.ne (ne_of_mem_erase hi).symm)
  have hb : (Lagrange.basis univ (z ∘ Sum.inr) j).eval (z (.inr k)) =
      if j = k then 1 else 0 := by
    split_ifs with hj
    · subst k
      exact eval_basis_self hy.injOn (mem_univ j)
    · exact eval_basis_of_ne (v := z ∘ Sum.inr) hj (mem_univ k)
  simp only [ev, smallColumn, eval_mul, eval_C, hb]
  split_ifs with h
  · subst k
    simp [Real.sqrt_ne_zero'.2 (abs_pos.2 hn)]
  · simp

theorem flagColumn_value (a : ℕ) (k : Fin m) :
    ev z (flagColumn z a) (.inr k) = 0 := by
  have hv : (nodal univ (z ∘ Sum.inr)).eval (z (.inr k)) = 0 :=
    eval_nodal_at_node (v := z ∘ Sum.inr) (mem_univ k)
  simp [ev, flagColumn, hv]

theorem smallColumn_degree (hz : Function.Injective z) (j : Fin m) :
    (smallColumn z j).natDegree < m := by
  have hy : Function.Injective (z ∘ Sum.inr) := hz.comp Sum.inr_injective
  have hd := natDegree_basis hy.injOn (mem_univ j)
  have he := natDegree_mul_le (p := C (√|den z (.inr j)|)) (q := Lagrange.basis univ (z ∘ Sum.inr) j)
  have hm := j.isLt
  simp [card_univ] at hd
  simp [natDegree_C, hd, smallColumn] at he ⊢
  omega

theorem flagColumn_data (a : Fin (d+1)) :
    (flagColumn z a.val).natDegree ≤ m + d ∧
    (flagColumn z a.val).coeff (m + d) = if a.val = d then 1 else 0 := by
  have hm : (flagColumn z a.val).Monic := (monic_X_pow _).mul nodal_monic
  have hd : (flagColumn z a.val).natDegree = a.val + m := by
    simp [flagColumn, (monic_X_pow _).natDegree_mul nodal_monic]
  refine ⟨by omega, ?_⟩
  split_ifs with h
  · rw [show m + d = (flagColumn z a.val).natDegree by omega]
    exact hm.coeff_natDegree
  · apply coeff_eq_zero_of_natDegree_lt
    omega

def leftGram (w : Fin L → ℝ) (F G : ℝ[X]) :=
  ∑ i, w i * (ev z F (.inl i) * ev z G (.inl i))

/-- The four blocks of the stationary-position calculation, including the diagonal
operator compressed to the isometric columns. All four follow from split quadrature. -/
theorem stationary_blocks (hz : Function.Injective z)
    (hc : Fintype.card (Fin L ⊕ Fin m) = (m+d) + (m+d) + 1)
    {s : ℝ} {w : Fin L → ℝ} {u : Fin m → ℝ}
    (hs : |s| = 1) (hw : ∀ i, |w i| = 1) (hu : ∀ j, |u j| = 1)
    (hl : ∀ i, 0 < (s * w i) * den z (.inl i))
    (hr : ∀ j, 0 < (-(s * u j)) * den z (.inr j)) :
    (∀ a b : Fin (d+1), leftGram z w (flagColumn z a.val) (flagColumn z b.val) =
      if a.val = d ∧ b.val = d then s else 0) ∧
    (∀ (a : Fin (d+1)) (j : Fin m), leftGram z w (flagColumn z a.val) (smallColumn z j) = 0) ∧
    (∀ j k : Fin m, leftGram z w (smallColumn z j) (smallColumn z k) =
      if j = k then u j else 0) ∧
    (∀ j k : Fin m, leftGram z w (smallColumn z j) (X * smallColumn z k) =
      if j = k then u j * z (.inr j) else 0) := by
  have rule (F G : ℝ[X]) (hF : F.natDegree ≤ m+d) (hG : G.natDegree ≤ m+d) :
      leftGram z w F G = s * (F.coeff (m+d) * G.coeff (m+d)) +
        ∑ j, u j * (ev z F (.inr j) * ev z G (.inr j)) :=
    sub_eq_iff_eq_add.mp (split_gram hz hc hs hw hu hl hr hF hG)
  have small (j : Fin m) : (smallColumn z j).natDegree < m+d :=
    (smallColumn_degree z hz j).trans_le (Nat.le_add_right _ _)
  have top (j : Fin m) := coeff_eq_zero_of_natDegree_lt (small j)
  have weighted (k : Fin m) : (X * smallColumn z k).natDegree ≤ m + d := by
    have h := natDegree_mul_le (p := (X : ℝ[X])) (q := smallColumn z k)
    have := smallColumn_degree z hz k
    simp only [natDegree_X] at h
    omega
  have xeval (G : ℝ[X]) (j : Fin m) :
      ev z (X * G) (.inr j) = z (.inr j) * ev z G (.inr j) := by
    simp [ev, mul_div_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    rw [rule _ _ (flagColumn_data z a).1 (flagColumn_data z b).1]
    simp only [(flagColumn_data z a).2, (flagColumn_data z b).2, flagColumn_value,
      mul_zero, sum_const_zero, add_zero]
    split_ifs <;> simp_all
  · intro a j
    simp [rule _ _ (flagColumn_data z a).1 (small j).le, top j, flagColumn_value]
  · intro j k
    simp [rule _ _ (small j).le (small k).le, top j, smallColumn_value z hz,
      mul_ite, eq_comm]
    split_ifs with hh <;> simp_all
  · intro j k
    simp [rule _ _ (small j).le (weighted k), top j, xeval, smallColumn_value z hz,
            mul_ite, ite_mul, eq_comm]
    split_ifs with hh <;> simp_all

end Columns
end StationaryQuadrature
