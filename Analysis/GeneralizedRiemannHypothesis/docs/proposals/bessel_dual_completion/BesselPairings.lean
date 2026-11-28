import DualCompletion

/-! Raw coordinates for the one-right-node Bessel construction. The row square
root is included in the Gram weight, giving the signed pairing over any field. -/
noncomputable section
open Finset Polynomial Lagrange DualCompletion
namespace BesselPairings

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (a : I → K) (β : K)

def tail (j : ℕ) : K[X] :=
  ∑ k ∈ Icc (j+1) (Fintype.card I),
    C ((nodal univ a).coeff k) * X^(k-(j+1))

def H (j : ℕ) : K[X] := tail a j /ₘ (X-C β)

def w (h : ℕ) (i : I) : K := a i ^ h * (a i-β)
def z (j : ℕ) (i : I) : K := -((tail a j).eval (a i) - (tail a j).eval β)

def gram (u v : I → K) : K :=
  -(∑ i, u i * v i / ((a i-β) * (nodal univ a).derivative.eval (a i)))

theorem tail_at_node (i : I) (j : ℕ) :
    (tail a j).eval (a i) = (nodal (univ.erase i) a).coeff j := by
  rw [erased_coefficient_tail, tail, eval_finsetSum]
  exact sum_congr rfl fun _ _ => by
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    apply mul_comm

theorem flag_dual (ha : Function.Injective a) (hab : ∀ i, a i ≠ β)
    {h : ℕ} (hh : h+1 < Fintype.card I) (j : ℕ) :
    gram a β (w a β h) (z a β j) = if h=j then 1 else 0 := by
  rw [gram, ← sum_neg_distrib]
  refine (sum_congr rfl fun i _ => ?_).trans
    (shifted_coefficient_pairing a ha hh j ((tail a j).eval β))
  simp only [w, z, tail_at_node, mul_neg, neg_div, neg_neg]
  rw [mul_right_comm (a i^h), mul_comm _ (a i-β),
    mul_div_mul_left _ _ (sub_ne_zero.mpr (hab i))]

omit [DecidableEq I] in
private theorem H_degree {L : ℕ} (hc : Fintype.card I = L+2) (j : ℕ) :
    (H a β j).natDegree ≤ L := by
  have ht : (tail a j).natDegree ≤ L+1 := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    have hb := (mem_Icc.mp hk).2
    have hterm := natDegree_mul_le (p := C ((nodal univ a).coeff k)) (q := X^(k-(j+1)))
    rw [natDegree_C, zero_add, natDegree_X_pow] at hterm
    omega
  rw [H, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
  omega

/-- The entire Gram block of the uncorrected duals is read off from the
coefficients of the finite divided differences. -/
theorem dual_dual (ha : Function.Injective a) (hab : ∀ i, a i ≠ β)
    {L : ℕ} (hc : Fintype.card I = L+2) (j k : ℕ) :
    gram a β (z a β j) (z a β k) = -(H a β j).coeff k := by
  have hd := H_degree a β hc j
  have hdeg : (H a β j).degree < Fintype.card I :=
    degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  have hz : (H a β j).coeff (Fintype.card I-1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [gram, neg_inj]
  refine (sum_congr rfl fun i _ => ?_).trans
    (divided_difference_pairing a ha β hab (tail a j) k ((tail a k).eval β) hdeg hz)
  simp only [z, neg_mul_neg, tail_at_node]

end BesselPairings
