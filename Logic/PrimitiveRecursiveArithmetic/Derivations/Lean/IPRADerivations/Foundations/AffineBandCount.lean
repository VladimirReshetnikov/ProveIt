import IPRADerivations.Foundations.FilteredEnumeration
import IPRADerivations.Foundations.BoundedFormulas
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumSplit

/-! # Counting a bounded affine band in iPRA

Rank and selection count the indices kept by an arbitrary primitive
recursive test. A two-point bound in scaled coordinates controls the
difference between the first and last kept indices, hence the count.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.AffineBandCount

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_lt_of_kept sel sel_spec)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both indices are below the bound and are kept by the test. -/
def span (K : PTm 2) (N p T M : PTm n) : Fm PTm n :=
  let s (x : PTm n) := Syn.shift (Syn.shift x)
  let kept (i : PTm (n+2)) := lt i (s N) ⋏ neg (inst2 K i (s p) ≐ zero)
  Fm.all (Fm.all (kept (var 1) ⟶ kept (var 0) ⟶ lt (s T*var 0) (s T*var 1+s M)))

theorem span_at {K : PTm 2} {N p T M i j : PTm n}
    (h : Γ ⊢[PRAAx] span K N p T M)
    (hi : Γ ⊢[PRAAx] lt i N ⋏ neg (inst2 K i p ≐ zero))
    (hj : Γ ⊢[PRAAx] lt j N ⋏ neg (inst2 K j p ≐ zero)) :
    Γ ⊢[PRAAx] lt (T*j) (T*i+M) := by
  have atIndices : Γ ⊢[PRAAx] (lt i N ⋏ neg (inst2 K i p ≐ zero)) ⟶
      (lt j N ⋏ neg (inst2 K j p ≐ zero)) ⟶ lt (T*j) (T*i+M) := by
    simpa [span, BoundedFormulas.subst_up_shift'] using (h.allE i).allE j
  exact .impE (.impE atIndices hi) hj

/-- Adding a block of (B) indices can increase the rank by at most (B). -/
theorem rank_add_le (K : PTm 2) (p A B : PTm n) :
    Γ ⊢[PRAAx] le (rank K (A+B) p) (rank K A p+B) := by
  let g := sgB K
  have tail : Γ ⊢[PRAAx] le (ap2 (sumF (offB g)) B (pairT A p)) (B*one) := by
    refine sum_le_uniform_bound (offB g) (.allI (.impI ?_))
    rw [show Syn.shift (pairT A p) = pairT (Syn.shift A) (Syn.shift p) by
      simp only [Syn.shift, subst_pairT]]
    refine le_congr (inst2_offB_pair g _ _ _).eqSymm (.eqRefl _) ?_
    unfold g
    rw [inst2_sgB]
    simpa only [Syn.shift, one, PTm.subst_succ, PTm.subst_zero]
      using Common.sg_le_one (inst2 K (Syn.shift A+var 0) (Syn.shift p))
  have h := add_le_add_left (rank K A p) (le_congr (.eqRefl _) (Common.mul_one_right B) tail)
  exact le_congr (sum_split g A B p).eqSymm (.eqRefl _) h

/-- In a nonempty band, the scaled number of gaps between kept indices
is strictly below the affine span bound. -/
theorem scaled_predecessor_lt {K : PTm 2} {N p T M : PTm n}
    (hspan : Γ ⊢[PRAAx] span K N p T M) (hpos : Γ ⊢[PRAAx] lt zero (rank K N p)) :
    Γ ⊢[PRAAx] lt (T*monus (rank K N p) one) M := by
  let C := rank K N p
  let P := monus C one
  let i := sel K zero N p
  let j := sel K P N p
  have hi := sel_spec K hpos
  have hj := sel_spec K (Common.monus_succ_lt C zero hpos)
  have ordered : Γ ⊢[PRAAx] le i j := by
    refine .orE (lt_or_le j i) ?_ Prf.hyp0
    have backwards : lt j i :: Γ ⊢[PRAAx] lt j i := .hyp0
    have smaller := rank_lt_of_kept K hj.andE₂.andE₁.wk backwards
    exact lt_zero_absurd _ (lt_congr (.eqRefl _) hi.andE₂.andE₂.wk smaller)
  have endpoint : Γ ⊢[PRAAx] j ≐ i+monus j i := eq_add_of_le ordered
  have ranked : Γ ⊢[PRAAx] le P (monus j i) := by
    have h := rank_add_le (Γ := Γ) K p i (monus j i)
    have right := (congrAdd hi.andE₂.andE₂ (.eqRefl (monus j i))).eqTrans (zero_add _)
    have left : Γ ⊢[PRAAx] rank K (i+monus j i) p ≐ P :=
      (congrAp2 (sumF (sgB K)) endpoint.eqSymm (.eqRefl p)).eqTrans hj.andE₂.andE₂
    exact le_congr left right h
  have across := span_at hspan (.andI hi.andE₁ hi.andE₂.andE₁) (.andI hj.andE₁ hj.andE₂.andE₁)
  have scaled : Γ ⊢[PRAAx] lt (T*monus j i+T*i) (M+T*i) :=
    lt_congr ((congrMul (.eqRefl T) endpoint).eqTrans (by ipra_ring)) (add_comm _ _) across
  have difference : Γ ⊢[PRAAx] lt (T*monus j i) M :=
    le_of_add_le_add_right (le_congr (succ_add _ _).eqSymm (.eqRefl _) scaled)
  exact lt_of_le_of_lt (mul_le_mul_left T ranked) difference

/-- A two-point affine span bounds the scaled count, including an empty band. -/
theorem scaled_count_le {K : PTm 2} {N p T M : PTm n}
    (hspan : Γ ⊢[PRAAx] span K N p T M) :
    Γ ⊢[PRAAx] le (T*rank K N p) (M+T) := by
  let C := rank K N p
  refine .orE (lt_or_le zero C) ?_ ?_
  · have positive : lt zero C :: Γ ⊢[PRAAx] lt zero C := .hyp0
    have gaps := scaled_predecessor_lt hspan.wk positive
    have restore : lt zero C :: Γ ⊢[PRAAx] T*C ≐ T*monus C one+T :=
      (congrMul (.eqRefl T) (eq_add_of_le positive)).eqTrans (by ipra_ring)
    exact le_congr restore.eqSymm (.eqRefl _) (add_le_add_right T (le_of_lt gaps))
  · have empty : le C zero :: Γ ⊢[PRAAx] C ≐ zero := le_antisymm Prf.hyp0 (zero_le C)
    have product := (congrMul (.eqRefl T) empty).eqTrans (mul_zero T)
    exact le_congr product.eqSymm (.eqRefl _) (zero_le _)

end LeanProofs.IPRA.Foundations.AffineBandCount
