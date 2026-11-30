import IPRADerivations.AnalyticNumberTheory.GRH.PolyLaws
import IPRADerivations.Core.SumSplit
import IPRADerivations.Foundations.EigenvalueBound

/-!
# GRH in iPRA, step 28: associativity of the product modulo `p`

`(a · b) · c = a · (b · c)` for coefficient words modulo `p` (`pmul_assoc`). Coefficientwise, both
sides are `Σ a_l b_m c_n` over `l + m + n = J` modulo `p`. The proof follows the library's
`AnalyticNumberTheory/ConvolutionAssoc` (the Dirichlet case) in the additive setting:

* the left side is `Σ_{i ≤ J} conv(a, b, i) · c_{J−i}` modulo `p` (`conv_pmul_left`); each row
  `conv(a, b, i) · c_{J−i}` is the full row `Σ_{l ≤ J} [l ≤ i] a_l b_{i−l} c_{J−i}` (`assoc_row`: the
  range `l ≤ i` is cut out of `l ≤ J` with `Core/SumSplit.sum_split`, and the constant `c_{J−i}` is
  factored out with `Foundations/EigenvalueBound.sum_scale`);
* the double sum is exchanged with `Core/Fubini.fubini`;
* each column `l` is `a_l · conv(b, c, J − l)` (`assoc_col`: the rows `i < l` vanish, and the rest is
  reindexed `i = l + m` by `sum_split`);
* the right side is `Σ_{l ≤ J} a_l · conv(b, c, J − l)` modulo `p` (`conv_pmul_right`).

The indicator `[l ≤ i]` is `GRH/AggregateReading.leBit`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Shifts and a difference law -/

theorem sh_coef (p w j : PTm k) :
    Syn.shift (coef p w j) = coef (Syn.shift p) (Syn.shift w) (Syn.shift j) := by
  simp only [Syn.shift, coef, rem, quo, pw, subst_ap2]

theorem sh_monus (a b : PTm k) : Syn.shift (monus a b) = monus (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, PTm.subst_monus]

/-- `J ∸ (l + m) = (J ∸ l) ∸ m` for `l ≤ J` and `m ≤ J ∸ l`. -/
theorem monus_add_eq {J l m : PTm k} (hl : Γ ⊢[PRAAx] le l J) (hm : Γ ⊢[PRAAx] le m (monus J l)) :
    Γ ⊢[PRAAx] monus J (l + m) ≐ monus (monus J l) m := by
  have e₁ := eq_add_of_le hl
  have e₂ := eq_add_of_le hm
  exact Common.monus_of_eq (by ipra_lc natEq e₁ + natEq e₂)

/-! ## The double sum -/

/-- `[l ≤ i] · (a_l · b_{i−l} · c_{J−i})`, with `i` in variable `0`, `l` in variable `1` and
`⟨⟨p, a⟩, ⟨b, ⟨c, J⟩⟩⟩` in variable `2`. -/
def assocB : PTm 3 :=
  leBit (var 1) (var 0) *
    (coef (fstT (fstT (var 2))) (sndT (fstT (var 2))) (var 1) *
      coef (fstT (fstT (var 2))) (fstT (sndT (var 2))) (monus (var 0) (var 1)) *
      coef (fstT (fstT (var 2))) (fstT (sndT (sndT (var 2)))) (monus (sndT (sndT (sndT (var 2)))) (var 0)))

theorem assocB_at (i l p a b c J : PTm k) :
    Γ ⊢[PRAAx] inst3 assocB i l (pack5 p a b c J) ≐
      leBit l i * (coef p a l * coef p b (monus i l) * coef p c (monus J i)) := by
  simp only [inst3, assocB, leBit, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hp := pack5_p (Γ := Γ) p a b c J
  have ha := pack5_a (Γ := Γ) p a b c J
  have hb := pack5_b (Γ := Γ) p a b c J
  have hc := pack5_c (Γ := Γ) p a b c J
  have hJ := pack5_j (Γ := Γ) p a b c J
  exact congrMul (.eqRefl _)
    (congrMul (congrMul (coef_congr hp ha (.eqRefl _)) (coef_congr hp hb (.eqRefl _)))
      (coef_congr hp hc (congrMonus hJ (.eqRefl _))))

/-- The column sum at `M`, as an outer term (the companion of `Core/Fubini.oB_at`). -/
theorem colSum_at (a : PTm 3) (M N x : PTm k) :
    Γ ⊢[PRAAx] inst2 (pB a) M (pairT N x) ≐ ap2 (sumF (colB a)) N (pairT M x) := by
  rw [inst2_pB]
  exact congrAp2 (sumF (colB a)) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))

/-! ## Rows: `Σ_{l ≤ J} [l ≤ i] a_l b_{i−l} c_{J−i} = conv(a, b, i) · c_{J−i}` -/

/-- A row term past the diagonal vanishes. -/
theorem assoc_tail (p a b c J i t : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB (rowB assocB)) t (pairT (succ i) (pairT i (pack5 p a b c J))) ≐ zero := by
  rw [inst2_offB, inst2_rowB]
  have h₁ : Γ ⊢[PRAAx] fstT (sndT (pairT (succ i) (pairT i (pack5 p a b c J)))) ≐ i :=
    (congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _)
  have h₂ : Γ ⊢[PRAAx] fstT (pairT (succ i) (pairT i (pack5 p a b c J))) + t ≐ succ i + t :=
    congrAdd (fst_pair _ _) (.eqRefl _)
  have h₃ : Γ ⊢[PRAAx] sndT (sndT (pairT (succ i) (pairT i (pack5 p a b c J)))) ≐ pack5 p a b c J :=
    (congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _)
  refine (congrInst3 assocB h₁ h₂ h₃).eqTrans ((assocB_at _ _ _ _ _ _ _).eqTrans ?_)
  exact (congrMul (leBit_of_lt (le_add_right (succ i) t)) (.eqRefl _)).eqTrans (zero_mul _)

/-- A row term up to the diagonal, as a scaled convolution term. -/
theorem assoc_head_term {p a b c J i l : PTm k} (hl : Γ ⊢[PRAAx] le l i) :
    Γ ⊢[PRAAx] inst2 (rowB assocB) l (pairT i (pack5 p a b c J)) ≐
      inst2 (Foundations.EigenvalueBound.mB convB) l (pairT (coef p c (monus J i)) (pack4 p a b i)) := by
  rw [inst2_rowB]
  refine (congrInst3 assocB (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    ((assocB_at _ _ _ _ _ _ _).eqTrans ?_)
  refine .eqTrans ?_ (Foundations.EigenvalueBound.mB_at convB _ _ _).eqSymm
  refine .eqTrans ?_ (congrMul (.eqRefl _) (conv_term _ _ _ _ _).eqSymm)
  refine (congrMul (leBit_of_le hl) (.eqRefl _)).eqTrans ((one_mul _).eqTrans ?_)
  exact mul_comm _ _

theorem assoc_head (p a b c J i : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB assocB)) (succ i) (pairT i (pack5 p a b c J)) ≐
      conv p a b i * coef p c (monus J i) := by
  refine (sum_congr_bounded (rowB assocB) (Foundations.EigenvalueBound.mB convB) _
    (pairT (coef p c (monus J i)) (pack4 p a b i)) (succ i) (.allI (.impI ?_))).eqTrans
    ((Foundations.EigenvalueBound.sum_scale convB _ _ _).eqTrans (mul_comm _ _))
  simp only [pack4, pack5, shift_pairT, shift_succ'', sh_coef, sh_monus]
  exact assoc_head_term (Order.le_of_lt_succ Prf.hyp0)

theorem assoc_row (p a b c : PTm k) {i J : PTm k} (hi : Γ ⊢[PRAAx] le i J) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB assocB)) (succ J) (pairT i (pack5 p a b c J)) ≐
      conv p a b i * coef p c (monus J i) := by
  have hJ : Γ ⊢[PRAAx] succ J ≐ succ i + monus J i :=
    (congrSucc (eq_add_of_le hi)).eqTrans (succ_add _ _).eqSymm
  refine (congrAp2 (sumF (rowB assocB)) hJ (.eqRefl _)).eqTrans ((sum_split _ _ _ _).eqTrans ?_)
  refine (congrAdd (assoc_head p a b c J i) (sum_zero_of_all _ _ ?_ _)).eqTrans (add_zero _)
  simp only [pack5, shift_pairT, shift_succ'']
  exact .allI (assoc_tail _ _ _ _ _ _ _)

/-! ## Columns: `Σ_{i ≤ J} [l ≤ i] a_l b_{i−l} c_{J−i} = a_l · conv(b, c, J − l)` -/

/-- A column term above the diagonal vanishes. -/
theorem assoc_col_low {p a b c J i l : PTm k} (h : Γ ⊢[PRAAx] lt i l) :
    Γ ⊢[PRAAx] inst2 (colB assocB) i (pairT l (pack5 p a b c J)) ≐ zero := by
  rw [inst2_colB]
  refine (congrInst3 assocB (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
    ((assocB_at _ _ _ _ _ _ _).eqTrans ?_)
  exact (congrMul (leBit_of_lt h) (.eqRefl _)).eqTrans (zero_mul _)

/-- The column term at `i = l + m`, as a scaled convolution term. -/
theorem assoc_col_term {p a b c J l m : PTm k} (hl : Γ ⊢[PRAAx] le l J)
    (hm : Γ ⊢[PRAAx] le m (monus J l)) :
    Γ ⊢[PRAAx] inst2 (offB (colB assocB)) m (pairT l (pairT l (pack5 p a b c J))) ≐
      inst2 (Foundations.EigenvalueBound.mB convB) m (pairT (coef p a l) (pack4 p b c (monus J l))) := by
  rw [inst2_offB, inst2_colB]
  have h₁ : Γ ⊢[PRAAx] fstT (pairT l (pairT l (pack5 p a b c J))) + m ≐ l + m :=
    congrAdd (fst_pair _ _) (.eqRefl _)
  have h₂ : Γ ⊢[PRAAx] fstT (sndT (pairT l (pairT l (pack5 p a b c J)))) ≐ l :=
    (congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _)
  have h₃ : Γ ⊢[PRAAx] sndT (sndT (pairT l (pairT l (pack5 p a b c J)))) ≐ pack5 p a b c J :=
    (congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _)
  refine (congrInst3 assocB h₁ h₂ h₃).eqTrans ((assocB_at _ _ _ _ _ _ _).eqTrans ?_)
  refine .eqTrans ?_ (Foundations.EigenvalueBound.mB_at convB _ _ _).eqSymm
  refine .eqTrans ?_ (congrMul (.eqRefl _) (conv_term _ _ _ _ _).eqSymm)
  refine (congrMul (leBit_of_le (le_add_right l m)) (.eqRefl _)).eqTrans ((one_mul _).eqTrans ?_)
  refine (congrMul (congrMul (.eqRefl _) (coef_congr (.eqRefl _) (.eqRefl _) (add_monus' m l)))
    (coef_congr (.eqRefl _) (.eqRefl _) (monus_add_eq hl hm))).eqTrans ?_
  exact mul_assoc _ _ _

theorem assoc_col (p a b c : PTm k) {l J : PTm k} (hl : Γ ⊢[PRAAx] le l J) :
    Γ ⊢[PRAAx] ap2 (sumF (colB assocB)) (succ J) (pairT l (pack5 p a b c J)) ≐
      coef p a l * conv p b c (monus J l) := by
  have hJ : Γ ⊢[PRAAx] succ J ≐ l + succ (monus J l) :=
    (congrSucc (eq_add_of_le hl)).eqTrans (add_succ _ _).eqSymm
  refine (congrAp2 (sumF (colB assocB)) hJ (.eqRefl _)).eqTrans ((sum_split _ _ _ _).eqTrans ?_)
  refine (congrAdd (sum_zero_of_bounded _ _ _ ?low) ?high).eqTrans ((add_comm _ _).eqTrans (add_zero _))
  case low =>
    simp only [pack5, shift_pairT]
    exact .allI (.impI (assoc_col_low Prf.hyp0))
  case high =>
    refine (sum_congr_bounded (offB (colB assocB)) (Foundations.EigenvalueBound.mB convB) _
      (pairT (coef p a l) (pack4 p b c (monus J l))) _ (.allI (.impI ?_))).eqTrans
      (Foundations.EigenvalueBound.sum_scale convB _ _ _)
    simp only [pack4, pack5, shift_pairT, shift_succ'', sh_coef, sh_monus]
    exact assoc_col_term (Order.shift_le hl).wk (Order.le_of_lt_succ Prf.hyp0)

/-! ## The two iterated products, as natural-number sums -/

/-- `conv(a, b, i) · c_{J−i}` over the five-parameter pack. -/
def aT1B : PTm 2 :=
  conv (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0) *
    coef (fstT (fstT (var 1))) (fstT (sndT (sndT (var 1)))) (monus (sndT (sndT (sndT (var 1)))) (var 0))

/-- `a_l · conv(b, c, J − l)` over the five-parameter pack. -/
def aT2B : PTm 2 :=
  coef (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) *
    conv (fstT (fstT (var 1))) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
      (monus (sndT (sndT (sndT (var 1)))) (var 0))

theorem aT1_term (p a b c J i : PTm k) :
    Γ ⊢[PRAAx] inst2 aT1B i (pack5 p a b c J) ≐ conv p a b i * coef p c (monus J i) := by
  simp only [inst2, aT1B, conv, pack4, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    subst_fstT, subst_sndT, subst_pairT, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hp := pack5_p (Γ := Γ) p a b c J
  have ha := pack5_a (Γ := Γ) p a b c J
  have hb := pack5_b (Γ := Γ) p a b c J
  have hc := pack5_c (Γ := Γ) p a b c J
  have hJ := pack5_j (Γ := Γ) p a b c J
  exact congrMul
    (congrAp2 (sumF convB) (.eqRefl _) (congrPairT (congrPairT hp ha) (congrPairT hb (.eqRefl _))))
    (coef_congr hp hc (congrMonus hJ (.eqRefl _)))

theorem aT2_term (p a b c J i : PTm k) :
    Γ ⊢[PRAAx] inst2 aT2B i (pack5 p a b c J) ≐ coef p a i * conv p b c (monus J i) := by
  simp only [inst2, aT2B, conv, pack4, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2,
    subst_fstT, subst_sndT, subst_pairT, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hp := pack5_p (Γ := Γ) p a b c J
  have ha := pack5_a (Γ := Γ) p a b c J
  have hb := pack5_b (Γ := Γ) p a b c J
  have hc := pack5_c (Γ := Γ) p a b c J
  have hJ := pack5_j (Γ := Γ) p a b c J
  have hd : Γ ⊢[PRAAx] monus (sndT (sndT (sndT (pack5 p a b c J)))) i ≐ monus J i :=
    congrMonus hJ (.eqRefl _)
  exact congrMul (coef_congr hp ha (.eqRefl _))
    (congrAp2 (sumF convB) (congrSucc hd) (congrPairT (congrPairT hp hb) (congrPairT hc hd)))

/-- `Σ_{i ≤ J} conv(a, b, i) · c_{J−i} = Σ_{l ≤ J} a_l · conv(b, c, J − l)`, in the natural numbers. -/
theorem conv_assoc_nat (p a b c J : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF aT1B) (succ J) (pack5 p a b c J) ≐ ap2 (sumF aT2B) (succ J) (pack5 p a b c J) := by
  have hL : Γ ⊢[PRAAx] ap2 (sumF aT1B) (succ J) (pack5 p a b c J) ≐
      ap2 (sumF (oB assocB)) (succ J) (pairT (succ J) (pack5 p a b c J)) := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [pack5, shift_pairT, shift_succ'']
    exact (aT1_term _ _ _ _ _ _).eqTrans
      ((assoc_row _ _ _ _ (Order.le_of_lt_succ Prf.hyp0)).eqSymm.eqTrans (oB_at _ _ _ _).eqSymm)
  have hR : Γ ⊢[PRAAx] ap2 (sumF (pB assocB)) (succ J) (pairT (succ J) (pack5 p a b c J)) ≐
      ap2 (sumF aT2B) (succ J) (pack5 p a b c J) := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [pack5, shift_pairT, shift_succ'']
    exact (colSum_at _ _ _ _).eqTrans
      ((assoc_col _ _ _ _ (Order.le_of_lt_succ Prf.hyp0)).eqTrans (aT2_term _ _ _ _ _ _).eqSymm)
  exact hL.eqTrans ((fubini assocB _ _ _).eqTrans hR)

/-! ## Modulo `p` -/

section
variable (p N a b c : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p)
include hp
variable {J : PTm k} (hJ : Γ ⊢[PRAAx] lt J N)
include hJ

/-- `((a · b) · c)_J ≡ Σ_{i ≤ J} conv(a, b, i) · c_{J−i}`. -/
theorem conv_pmul_left :
    Γ ⊢[PRAAx] rem (conv p (pmul p N a b) c J) p ≐ rem (ap2 (sumF aT1B) (succ J) (pack5 p a b c J)) p := by
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  refine rem_sum_congr convB aT1B _ _ (succ J) hpp (.allI ?_)
  simp only [pack4, pack5, pmul, shift_pairT, shift_succ'', shift_four]
  refine .impI ?_
  have hps : (lt (var 0) (succ (Syn.shift J)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hiN : (lt (var 0) (succ (Syn.shift J)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) :=
    lt_of_le_of_lt (Order.le_of_lt_succ Prf.hyp0) (Order.shift_lt hJ).wk
  have hMs := Common.pos_of_one_le hps
  refine (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine .eqTrans ?_ (congrAp2 remF (aT1_term _ _ _ _ _ _).eqSymm (.eqRefl _))
  refine rem_mul_congr hMs ?_ (.eqRefl _)
  exact (congrAp2 remF (pmul_coef _ _ _ _ hps hiN) (.eqRefl _)).eqTrans (rem_rem' _ hMs)

/-- `(a · (b · c))_J ≡ Σ_{l ≤ J} a_l · conv(b, c, J − l)`. -/
theorem conv_pmul_right :
    Γ ⊢[PRAAx] rem (conv p a (pmul p N b c) J) p ≐ rem (ap2 (sumF aT2B) (succ J) (pack5 p a b c J)) p := by
  have hpp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp
  refine rem_sum_congr convB aT2B _ _ (succ J) hpp (.allI ?_)
  simp only [pack4, pack5, pmul, shift_pairT, shift_succ'', shift_four]
  refine .impI ?_
  have hps : (lt (var 0) (succ (Syn.shift J)) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hjN : (lt (var 0) (succ (Syn.shift J)) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (monus (Syn.shift J) (var 0)) (Syn.shift N) :=
    lt_of_le_of_lt (Common.monus_le_self _ _) (Order.shift_lt hJ).wk
  have hMs := Common.pos_of_one_le hps
  refine (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine .eqTrans ?_ (congrAp2 remF (aT2_term _ _ _ _ _ _).eqSymm (.eqRefl _))
  refine rem_mul_congr hMs (.eqRefl _) ?_
  exact (congrAp2 remF (pmul_coef _ _ _ _ hps hjN) (.eqRefl _)).eqTrans (rem_rem' _ hMs)

/-- `((a · b) · c)_J ≡ (a · (b · c))_J`, before the outer reduction. -/
theorem conv_pmul_assoc :
    Γ ⊢[PRAAx] rem (conv p (pmul p N a b) c J) p ≐ rem (conv p a (pmul p N b c) J) p :=
  (conv_pmul_left p N a b c hp hJ).eqTrans ((congrAp2 remF (conv_assoc_nat p a b c J) (.eqRefl _)).eqTrans
    (conv_pmul_right p N a b c hp hJ).eqSymm)

end

/-- `(a · b) · c = a · (b · c)`. -/
theorem pmul_assoc (p N a b c : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pmul p N (pmul p N a b) c ≐ pmul p N a (pmul p N b c) := by
  refine word_ext hp (pmul_lt _ _ _ _ hp) (pmul_lt _ _ _ _ hp) ?_
  simp only [pmul, shift_four]
  have hps : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (Syn.shift p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift N) := Prf.hyp0
  exact (pmul_coef _ _ _ _ hps hj).eqTrans
    ((conv_pmul_assoc _ _ _ _ _ hps hj).eqTrans (pmul_coef _ _ _ _ hps hj).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
