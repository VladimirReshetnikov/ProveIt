import IPRADerivations.AnalyticNumberTheory.GRH.DivCongruence
import IPRADerivations.Core.SumSplit
import IPRADerivations.Foundations.FiniteSetExponential

/-!
# GRH in iPRA, step 29: the quotient word of long division

`GRH/DivCongruence` shows that long division by the monic `D̃ = D + X^d` keeps
`(R_{K,j} + S_K(j)) mod p = A_j`, with the accumulated subtractions
`S_K(j) = Σ_{t<K} c_t [s_t ≤ j] D̃_{j−s_t}`, `s_t = K − 1 − t`. This module collects the
multipliers into the quotient word

    Q = Σ_{s<K} c_{K−1−s} p^s,

the library's code of a table (`Foundations/FiniteSetExponential.code`, whose digits are read back
by `ev_curry`). It proves `S_K(j) = conv(Q, D̃, j)` exactly (`sub_eq_conv`). The sum over `t` is
reflected to `s = K − 1 − t` (`Core/SumReflect`). Both sides are then cut from the common body
`Q_i [i ≤ j] D̃_{j−i}`: the convolution drops its terms `i > j`, the subtractions drop
`Q_i = 0` for `i ≥ K` (`Core/SumSplit`). With the product of `GRH/PolyOps` this is the division
theorem

    A = R_K + Q · D̃   (words modulo `p` of length `d + K`)     (`long_division`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Shifts and congruences -/

theorem shf_add (a b : PTm k) : Syn.shift (a + b) = Syn.shift a + Syn.shift b := by
  simp only [Syn.shift, PTm.subst_add]

theorem shf_pw (p d : PTm k) : Syn.shift (pw p d) = pw (Syn.shift p) (Syn.shift d) := by
  simp only [Syn.shift, pw, subst_ap2]

theorem shf_remAt (p d K D A u : PTm k) :
    Syn.shift (remAt p d K D A u) =
      remAt (Syn.shift p) (Syn.shift d) (Syn.shift K) (Syn.shift D) (Syn.shift A) (Syn.shift u) :=
  subst_remAt _ _ _ _ _ _ _

theorem shf_fullWord (p d D : PTm k) :
    Syn.shift (fullWord p d D) = fullWord (Syn.shift p) (Syn.shift d) (Syn.shift D) := by
  simp only [fullWord, Foundations.RuntimeWordAppend.append, Syn.shift, PTm.subst_add, PTm.subst_mul, pw,
    subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem shift_two_le {p : PTm k} (h : Γ ⊢[PRAAx] le (num 2) p) :
    Γ.map Fm.shift ⊢[PRAAx] le (num 2) (Syn.shift p) := by
  have h' := Order.shift_le h
  rw [show Syn.shift (num 2 : PTm k) = num 2 by simp [Syn.shift]] at h'
  exact h'

theorem shift_lt_pw {D p d : PTm k} (h : Γ ⊢[PRAAx] lt D (pw p d)) :
    Γ.map Fm.shift ⊢[PRAAx] lt (Syn.shift D) (pw (Syn.shift p) (Syn.shift d)) := by
  have h' := Order.shift_lt h
  rw [shf_pw] at h'
  exact h'

theorem remAt_congr {p p' d d' K K' D D' A A' u u' : PTm k} (hp : Γ ⊢[PRAAx] p ≐ p')
    (hd : Γ ⊢[PRAAx] d ≐ d') (hK : Γ ⊢[PRAAx] K ≐ K') (hD : Γ ⊢[PRAAx] D ≐ D') (hA : Γ ⊢[PRAAx] A ≐ A')
    (hu : Γ ⊢[PRAAx] u ≐ u') :
    Γ ⊢[PRAAx] remAt p d K D A u ≐ remAt p' d' K' D' A' u' := by
  refine congrApp divF (fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact hu
  · rcases casesFive i with h | h | h | h | h <;> subst i
    · exact hp
    · exact hd
    · exact hK
    · exact hD
    · exact hA

theorem monic_congr {p d D i i' : PTm k} (h : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] app PacketPolynomial.monicAt (four p d D i) ≐ app PacketPolynomial.monicAt (four p d D i') := by
  refine congrApp _ (fun l => ?_)
  rcases casesFour l with h' | h' | h' | h' <;> subst l
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact h

/-- `K ∸ (K ∸ (s + 1) + 1) = s` for `s < K`: the reflected index. -/
theorem monus_reflect {K s : PTm k} (h : Γ ⊢[PRAAx] lt s K) :
    Γ ⊢[PRAAx] monus K (succ (monus K (succ s))) ≐ s := by
  have e := eq_add_of_le h
  exact Common.monus_of_eq (by ipra_lc natEq e)

/-- Every coefficient of the full word `D + p^d` is the packet's `monicAt`. -/
theorem full_coef {p d D : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d)) (i : PTm k) :
    Γ ⊢[PRAAx] coef p (fullWord p d D) i ≐ app PacketPolynomial.monicAt (four p d D i) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  refine .orE (lt_or_le i d) (full_coef_below hp.wk Prf.hyp0) ?_
  refine .orE (lt_or_le d i) (full_coef_above hp2.wk.wk hD.wk.wk Prf.hyp0) ?_
  have he : (le i d :: le d i :: Γ) ⊢[PRAAx] i ≐ d := le_antisymm Prf.hyp0 Prf.hyp1
  exact (coef_congr (.eqRefl _) (.eqRefl _) he).eqTrans
    ((full_coef_top hp2.wk.wk hD.wk.wk).eqTrans (monic_congr he.eqSymm))

/-! ## The quotient word -/

/-- The digit `s` of the quotient, `c_{K−1−s} = coef(R_{K−1−s}, s + d)`, over `pack6`. -/
def qdB : PTm 2 :=
  coef (g6p (var 1))
    (remAt (g6p (var 1)) (g6d (var 1)) (g6K (var 1)) (g6D (var 1)) (g6A (var 1)) (monus (g6K (var 1)) (succ (var 0))))
    (var 0 + g6d (var 1))

theorem qdB_at (p d K D A j s : PTm k) :
    Γ ⊢[PRAAx] inst2 qdB s (pack6 p d K D A j) ≐ coef p (remAt p d K D A (monus K (succ s))) (s + d) := by
  simp only [inst2, qdB, g6p, g6d, g6K, g6D, g6A, subst_remAt, coef, rem, quo, pw, PTm.subst_add,
    PTm.subst_monus, subst_ap2, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hp := pack6_p (Γ := Γ) p d K D A j
  have hd := pack6_d (Γ := Γ) p d K D A j
  have hK := pack6_K (Γ := Γ) p d K D A j
  have hD := pack6_D (Γ := Γ) p d K D A j
  have hA := pack6_A (Γ := Γ) p d K D A j
  exact coef_congr hp (remAt_congr hp hd hK hD hA (congrMonus hK (.eqRefl _))) (congrAdd (.eqRefl _) hd)

/-- The quotient word `Q = Σ_{s<K} c_{K−1−s} p^s`. -/
def divQuot (p d K D A : PTm k) : PTm k :=
  Foundations.FiniteSetExponential.code qdB K p (pack6 p d K D A zero)

theorem shf_divQuot (p d K D A : PTm k) :
    Syn.shift (divQuot p d K D A) =
      divQuot (Syn.shift p) (Syn.shift d) (Syn.shift K) (Syn.shift D) (Syn.shift A) := by
  simp only [divQuot, Foundations.FiniteSetExponential.code, pack6, Syn.shift, subst_ap2, subst_pairT,
    ConciseIPRA.PTm.subst_zero]

theorem quot_lt (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) :
    Γ ⊢[PRAAx] lt (divQuot p d K D A) (pw p K) :=
  Foundations.FiniteSetExponential.code_lt qdB (Common.pos_of_one_le hp) K _

/-- The digits of the quotient word are the multipliers of the division steps. -/
theorem quot_coef (p d K D A : PTm k) (hp : Γ ⊢[PRAAx] le (succ zero) p) {s : PTm k}
    (hs : Γ ⊢[PRAAx] lt s K) :
    Γ ⊢[PRAAx] coef p (divQuot p d K D A) s ≐ coef p (remAt p d K D A (monus K (succ s))) (s + d) := by
  have hpp := Common.pos_of_one_le hp
  exact (Foundations.FiniteSetExponential.ev_curry qdB hpp hs (pack6 p d K D A zero)).eqTrans
    ((congrAp2 remF (qdB_at _ _ _ _ _ _ _) (.eqRefl _)).eqTrans (rem_rem' _ hpp))

/-! ## The common body `Q_i [i ≤ j] D̃_{j−i}` -/

/-- `a_i · [i ≤ j] · b_{j−i}` over `⟨⟨p, a⟩, ⟨b, j⟩⟩`. -/
def cutB : PTm 2 :=
  coef (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0) * leBit (var 0) (sndT (sndT (var 1))) *
    coef (fstT (fstT (var 1))) (fstT (sndT (var 1))) (monus (sndT (sndT (var 1))) (var 0))

theorem cutB_term (p a b j i : PTm k) :
    Γ ⊢[PRAAx] inst2 cutB i (pack4 p a b j) ≐ coef p a i * leBit i j * coef p b (monus j i) := by
  simp only [inst2, cutB, leBit, coef, rem, quo, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT,
    subst_sndT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hp := pack4_p (Γ := Γ) p a b j
  have ha := pack4_a (Γ := Γ) p a b j
  have hb := pack4_b (Γ := Γ) p a b j
  have hj := pack4_j (Γ := Γ) p a b j
  exact congrMul
    (congrMul (coef_congr hp ha (.eqRefl _)) (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) hj)))
    (coef_congr hp hb (congrMonus hj (.eqRefl _)))

/-- The convolution is the cut sum: below the bound `[i ≤ j] = 1`. -/
theorem conv_cut (p a b j : PTm k) :
    Γ ⊢[PRAAx] conv p a b j ≐ ap2 (sumF cutB) (succ j) (pack4 p a b j) := by
  refine sum_congr_bounded convB cutB _ _ (succ j) (.allI ?_)
  simp only [pack4, shift_pairT, shift_succ'']
  refine .impI ?_
  refine (conv_term _ _ _ _ _).eqTrans (.eqTrans ?_ (cutB_term _ _ _ _ _).eqSymm)
  exact congrMul ((Common.mul_one_right _).eqSymm.eqTrans
    (congrMul (.eqRefl _) (leBit_of_le (Order.le_of_lt_succ Prf.hyp0)).eqSymm)) (.eqRefl _)

theorem cut_tail (p a b j t : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB cutB) t (pairT (succ j) (pack4 p a b j)) ≐ zero := by
  rw [inst2_offB]
  refine (congrInst2 cutB (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
    ((cutB_term _ _ _ _ _).eqTrans ?_)
  refine (congrMul (congrMul (.eqRefl _) (leBit_of_lt (le_add_right (succ j) t))) (.eqRefl _)).eqTrans ?_
  exact (congrMul (mul_zero _) (.eqRefl _)).eqTrans (zero_mul _)

/-- Past the diagonal the cut sum gains nothing. -/
theorem cut_ext (p a b j K : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF cutB) (succ j + K) (pack4 p a b j) ≐ ap2 (sumF cutB) (succ j) (pack4 p a b j) := by
  refine (sum_split _ _ _ _).eqTrans ((congrAdd (.eqRefl _) (sum_zero_of_all _ _ ?_ _)).eqTrans (add_zero _))
  simp only [pack4, shift_pairT, shift_succ'']
  exact .allI (cut_tail _ _ _ _ _)

/-- Past the length of `a` the cut sum gains nothing. -/
theorem cut_low {p a b j K : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (ha : Γ ⊢[PRAAx] lt a (pw p K))
    (M : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF cutB) (K + M) (pack4 p a b j) ≐ ap2 (sumF cutB) K (pack4 p a b j) := by
  refine (sum_split _ _ _ _).eqTrans ((congrAdd (.eqRefl _) (sum_zero_of_all _ _ ?_ _)).eqTrans (add_zero _))
  have hps := Order.shift_one_le hp
  have has := shift_lt_pw ha
  simp only [pack4, shift_pairT]
  refine .allI ?_
  rw [inst2_offB]
  refine (congrInst2 cutB (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
    ((cutB_term _ _ _ _ _).eqTrans ?_)
  have hz := coef_high_zero hps has (le_add_right (Syn.shift K) (var 0))
  exact (congrMul (congrMul hz (.eqRefl _)) (.eqRefl _)).eqTrans
    ((congrMul (zero_mul _) (.eqRefl _)).eqTrans (zero_mul _))

/-! ## The subtractions are the product `Q · D̃` -/

/-- Step `K − 1 − s` of the subtractions is the cut term at `s`. -/
theorem sub_term (p d K D A j : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    {s : PTm k} (hs : Γ ⊢[PRAAx] lt s K) :
    Γ ⊢[PRAAx] inst2 (rflBody subB) s (pairT K (pack6 p d K D A j)) ≐
      inst2 cutB s (pack4 p (divQuot p d K D A) (fullWord p d D) j) := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have r := monus_reflect hs
  rw [inst2_rflBody]
  refine (congrInst2 subB (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans
    ((subB_term _ _ _ _ _ _ _).eqTrans ?_)
  refine .eqTrans ?_ (cutB_term _ _ _ _ _).eqSymm
  refine congrMul (congrMul ?_ (congrMonus (.eqRefl _) (congrMonus r (.eqRefl _)))) ?_
  · exact (coef_congr (.eqRefl _) (.eqRefl _) (congrAdd r (.eqRefl _))).eqTrans (quot_coef p d K D A hp hs).eqSymm
  · exact (monic_congr (congrMonus (.eqRefl _) r)).eqTrans (full_coef hp2 hD _).eqSymm

/-- `S_K(j) = conv(Q, D̃, j)`. -/
theorem sub_eq_conv (p d K D A : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    (j : PTm k) :
    Γ ⊢[PRAAx] subAt p d K D A j K ≐ conv p (divQuot p d K D A) (fullWord p d D) j := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hp2s := shift_two_le hp2
  have hDs := shift_lt_pw hD
  refine (sum_reflect subB K (pack6 p d K D A j)).eqTrans ?_
  refine (sum_congr_bounded (rflBody subB) cutB _ (pack4 p (divQuot p d K D A) (fullWord p d D) j) K
    (.allI (.impI ?_))).eqTrans ?_
  · simp only [pack4, pack6, shift_pairT, shf_divQuot, shf_fullWord]
    exact sub_term _ _ _ _ _ _ hp2s.wk hDs.wk Prf.hyp0
  refine (cut_low hp (quot_lt p d K D A hp) (succ j)).eqSymm.eqTrans ?_
  refine (congrAp2 (sumF cutB) (add_comm _ _) (.eqRefl _)).eqTrans ?_
  exact (cut_ext _ _ _ _ _).eqTrans (conv_cut _ _ _ _).eqSymm

/-! ## The division theorem -/

/-- Coefficient `j < d + K` of `R_K + Q · D̃` is `A_j`. -/
theorem div_coef (p d K D A : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    {j : PTm k} (hj : Γ ⊢[PRAAx] lt j (d + K)) :
    Γ ⊢[PRAAx] coef p (padd p (d + K) (remAt p d K D A K)
      (pmul p (d + K) (divQuot p d K D A) (fullWord p d D))) j ≐ coef p A j := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hM := Common.pos_of_one_le hp
  refine (padd_coef _ _ _ _ hp hj).eqTrans ?_
  refine (rem_add_congr hM (.eqRefl _)
    ((congrAp2 remF (pmul_coef _ _ _ _ hp hj) (.eqRefl _)).eqTrans (rem_rem' _ hM))).eqTrans ?_
  refine (congrAp2 remF (congrAdd (.eqRefl _) (sub_eq_conv p d K D A hp2 hD j).eqSymm) (.eqRefl _)).eqTrans ?_
  exact div_congr p d K D A hp (le_refl K) hj

/-- Long division by a monic divisor: `A = R_K + Q · D̃` for a dividend `A < p^{d+K}`. -/
theorem long_division (p d K D A : PTm k) (hp2 : Γ ⊢[PRAAx] le (num 2) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    (hA : Γ ⊢[PRAAx] lt A (pw p (d + K))) :
    Γ ⊢[PRAAx] padd p (d + K) (remAt p d K D A K) (pmul p (d + K) (divQuot p d K D A) (fullWord p d D)) ≐ A := by
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hp2s := shift_two_le hp2
  have hDs := shift_lt_pw hD
  refine word_ext hp (padd_lt _ _ _ _ hp) hA ?_
  simp only [padd, pmul, shift_four, shf_add, shf_remAt, shf_divQuot, shf_fullWord]
  exact div_coef _ _ _ _ _ hp2s.wk hDs.wk Prf.hyp0

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
