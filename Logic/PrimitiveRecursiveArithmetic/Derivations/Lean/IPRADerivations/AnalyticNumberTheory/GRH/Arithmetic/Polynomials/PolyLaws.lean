import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.PolyRing

/-!
# GRH in iPRA, step 24: distributivity of the product over the sum

`a · (b + c) = a · b + a · c` for coefficient words modulo `p` (`pmul_add_right`). Coefficientwise
(`conv_padd_right`), the term `a_i (b + c)_{j−i}` of the convolution is `a_i b_{j−i} + a_i c_{j−i}`
modulo `p`; the two sums are split with the library's `sum_add` over one packed parameter
`⟨⟨p, a⟩, ⟨b, ⟨c, j⟩⟩⟩` (`pack5`), and remainders are compared with `GRH/Arithmetic/Residue/ModArith`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Five packed parameters -/

/-- `⟨⟨p, a⟩, ⟨b, ⟨c, j⟩⟩⟩`. -/
abbrev pack5 (p a b c j : PTm k) : PTm k := pairT (pairT p a) (pairT b (pairT c j))

theorem pack5_p (p a b c j : PTm k) : Γ ⊢[PRAAx] fstT (fstT (pack5 p a b c j)) ≐ p :=
  (congrFstT (fst_pair _ _)).eqTrans (fst_pair _ _)
theorem pack5_a (p a b c j : PTm k) : Γ ⊢[PRAAx] sndT (fstT (pack5 p a b c j)) ≐ a :=
  (congrSndT (fst_pair _ _)).eqTrans (snd_pair _ _)
theorem pack5_b (p a b c j : PTm k) : Γ ⊢[PRAAx] fstT (sndT (pack5 p a b c j)) ≐ b :=
  (congrFstT (snd_pair _ _)).eqTrans (fst_pair _ _)
theorem pack5_c (p a b c j : PTm k) : Γ ⊢[PRAAx] fstT (sndT (sndT (pack5 p a b c j))) ≐ c :=
  (congrFstT ((congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)
theorem pack5_j (p a b c j : PTm k) : Γ ⊢[PRAAx] sndT (sndT (sndT (pack5 p a b c j))) ≐ j :=
  (congrSndT ((congrSndT (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)

/-- `a_i · b_{j−i}` over the five-parameter pack. -/
def lB : PTm 2 :=
  coef (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) *
    coef (fstT (fstT (var 1))) (fstT (sndT (var 1))) (monus (sndT (sndT (sndT (var 1)))) (var 0))

/-- `a_i · c_{j−i}` over the five-parameter pack. -/
def rB : PTm 2 :=
  coef (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) *
    coef (fstT (fstT (var 1))) (fstT (sndT (sndT (var 1)))) (monus (sndT (sndT (sndT (var 1)))) (var 0))

theorem lB_term (p a b c j i : PTm k) :
    Γ ⊢[PRAAx] inst2 lB i (pack5 p a b c j) ≐ coef p a i * coef p b (monus j i) := by
  simp only [inst2, lB, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (coef_congr (pack5_p _ _ _ _ _) (pack5_a _ _ _ _ _) (.eqRefl i))
    (coef_congr (pack5_p _ _ _ _ _) (pack5_b _ _ _ _ _) (congrMonus (pack5_j _ _ _ _ _) (.eqRefl i)))

theorem rB_term (p a b c j i : PTm k) :
    Γ ⊢[PRAAx] inst2 rB i (pack5 p a b c j) ≐ coef p a i * coef p c (monus j i) := by
  simp only [inst2, rB, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrMul (coef_congr (pack5_p _ _ _ _ _) (pack5_a _ _ _ _ _) (.eqRefl i))
    (coef_congr (pack5_p _ _ _ _ _) (pack5_c _ _ _ _ _) (congrMonus (pack5_j _ _ _ _ _) (.eqRefl i)))

/-- The convolution with `b`, read over the five-parameter pack. -/
theorem conv_as_l (p a b c j : PTm k) :
    Γ ⊢[PRAAx] conv p a b j ≐ ap2 (sumF lB) (succ j) (pack5 p a b c j) := by
  refine sum_congr_bounded convB lB _ _ (succ j) (.allI ?_)
  simp only [pack4, pack5, shift_pairT, shift_succ'']
  exact .impI ((conv_term _ _ _ _ _).eqTrans (lB_term _ _ _ _ _ _).eqSymm)

/-- The convolution with `c`, read over the five-parameter pack. -/
theorem conv_as_r (p a b c j : PTm k) :
    Γ ⊢[PRAAx] conv p a c j ≐ ap2 (sumF rB) (succ j) (pack5 p a b c j) := by
  refine sum_congr_bounded convB rB _ _ (succ j) (.allI ?_)
  simp only [pack4, pack5, shift_pairT, shift_succ'']
  exact .impI ((conv_term _ _ _ _ _).eqTrans (rB_term _ _ _ _ _ _).eqSymm)

/-- `rem (a · rem x M) M = rem (a · x) M`. -/
theorem rem_mul_rem_right (a x : PTm k) {M c : PTm k} (hM : Γ ⊢[PRAAx] M ≐ succ c) :
    Γ ⊢[PRAAx] rem (a * rem x M) M ≐ rem (a * x) M :=
  rem_mul_congr hM (.eqRefl _) (rem_rem' x hM)

/-- Transfer termwise coefficient congruences to the remainder of a convolution. -/
theorem rem_conv_eq_sum (g : PTm 2) (p a b j y : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (h : (lt (var 0) (succ (Syn.shift j)) :: Γ.map Fm.shift) ⊢[PRAAx]
      rem (coef (Syn.shift p) (Syn.shift a) (var 0) *
        coef (Syn.shift p) (Syn.shift b) (monus (Syn.shift j) (var 0))) (Syn.shift p) ≐
      rem (inst2 g (var 0) (Syn.shift y)) (Syn.shift p)) :
    Γ ⊢[PRAAx] rem (conv p a b j) p ≐ rem (ap2 (sumF g) (succ j) y) p := by
  refine rem_sum_congr convB g _ y (succ j) (Common.pos_of_one_le hp) (.allI (.impI ?_))
  simp only [pack4, shift_pairT, shift_succ'']
  exact (congrAp2 remF (conv_term _ _ _ _ _) (.eqRefl _)).eqTrans h

/-! ## Distributivity, coefficientwise -/

theorem conv_padd_right (p N a b c : PTm k) {j : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rem (conv p a (padd p N b c) j) p ≐ rem (conv p a b j + conv p a c j) p := by
  -- Termwise: `a_i (b + c)_{j−i} ≡ a_i b_{j−i} + a_i c_{j−i}`.
  have hterms : Γ ⊢[PRAAx] rem (conv p a (padd p N b c) j) p ≐
      rem (ap2 (sumF (addBody lB rB)) (succ j) (pack5 p a b c j)) p := by
    refine rem_conv_eq_sum _ _ _ _ _ _ hp ?_
    simp only [pack5, shift_pairT, padd, shift_four]
    let sh : PTm k → PTm (k + 1) := Syn.shift
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (succ (sh j)) :: Γ.map Fm.shift
    have hps : Δ ⊢[PRAAx] le (succ zero) (sh p) := (Order.shift_one_le hp).wk
    have hjs : Δ ⊢[PRAAx] lt (sh j) (sh N) := (Order.shift_lt hj).wk
    have hjiN : Δ ⊢[PRAAx] lt (monus (sh j) (var 0)) (sh N) :=
      lt_of_le_of_lt (Common.monus_le_self _ _) hjs
    have hMs : Δ ⊢[PRAAx] sh p ≐ succ (pred (sh p)) := Common.pos_of_one_le hps
    rw [inst2_addBody]
    refine (rem_mul_congr hMs (.eqRefl _) (rem_eq_of_eq_rem hMs (padd_coef _ _ _ _ hps hjiN))).eqTrans ?_
    refine (congrAp2 remF (mul_add _ _ _) (.eqRefl _)).eqTrans ?_
    exact congrAp2 remF (congrAdd (lB_term _ _ _ _ _ _) (rB_term _ _ _ _ _ _)).eqSymm (.eqRefl _)
  refine hterms.eqTrans (congrAp2 remF ((LeanProofs.IPRA.sum_add lB rB _ _).eqTrans
    (congrAdd (conv_as_l p a b c j) (conv_as_r p a b c j)).eqSymm) (.eqRefl _))

/-- `a · (b + c) = a · b + a · c`. -/
theorem pmul_add_right (p N a b c : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] pmul p N a (padd p N b c) ≐ padd p N (pmul p N a b) (pmul p N a c) := by
  refine word_ext hp (pmul_lt _ _ _ _ hp) (padd_lt _ _ _ _ hp) ?_
  simp only [pmul, padd, shift_four]
  let sh : PTm k → PTm (k + 1) := Syn.shift
  have hps : (lt (var 0) (sh N) :: Γ.map Fm.shift) ⊢[PRAAx] le (succ zero) (sh p) :=
    (Order.shift_one_le hp).wk
  have hj : (lt (var 0) (sh N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (sh N) := Prf.hyp0
  have hMs := Common.pos_of_one_le hps
  refine (pmul_coef _ _ _ _ hps hj).eqTrans ((conv_padd_right _ _ _ _ _ hps hj).eqTrans ?_)
  refine (rem_add_rems _ _ hMs).eqTrans ?_
  refine (congrAp2 remF (congrAdd (pmul_coef _ _ _ _ hps hj).eqSymm (pmul_coef _ _ _ _ hps hj).eqSymm)
    (.eqRefl _)).eqTrans ?_
  exact (padd_coef _ _ _ _ hps hj).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
