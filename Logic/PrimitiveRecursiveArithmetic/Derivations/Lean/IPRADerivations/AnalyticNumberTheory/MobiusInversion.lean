import IPRADerivations.AnalyticNumberTheory.MobiusBounds
import IPRADerivations.AnalyticNumberTheory.DivisorCases
import IPRADerivations.Core.Reindex

/-!
# Möbius inversion and the Möbius formula for `φ`

Packets: `analytic-number-theory/von_mangoldt_totient_ipra_2026-11-15`, Lemma `lem:mobius-cancel` (the inversion
consequence) and Corollary `cor:phi-mobius`; `pnt_ipra_constructive_2026-11-14`, towards `sb:symmetry` (the inversion
with a parameter).

* `dv_prod`, `dv_symm`: `[d ∣ N][e ∣ N/d] = [d e ∣ N] = [e ∣ N][d ∣ N/e]` for `d, e ≥ 1`;
* `MobiusInversionP.mobius_inversion_p`: for every body `f(e, Z)` with a packed parameter `Z = (N, y)` (the
  arithmetic reads `N = fst Z`, the body receives `Z`, so it can carry data that are the same for every `n ≤ x`) and
  `N ≥ 1`, `Σ_{d ∣ N} μ⁺(d) Σ_{e ∣ N/d} f(e, Z) = Σ_{d ∣ N} μ⁻(d) Σ_{e ∣ N/d} f(e, Z) + f(N, Z)`. After
  exchanging the double sum (`fubini`), the column of `e` is `[e ∣ N] f(e) Σ_{d ∣ N/e} μ^±(d)` (`col_pt`), and Möbius
  cancellation (`MobiusBounds.cancel_gen`) leaves `[N = e] f(e)`;
* `mobius_inversion`: the same for a body `f(e, N)` whose second variable is the modulus itself,
  `∑_{d ∣ N} μ⁺(d) ∑_{e ∣ N/d} f(e) = ∑_{d ∣ N} μ⁻(d) ∑_{e ∣ N/d} f(e) + f(N)`, i.e. `F(n) = ∑_{d ∣ n} f(d)` implies
  `f(n) = ∑_{d ∣ n} μ(d) F(n/d)`. It is the instance `Z = ⟨N, 0⟩` of the parameterized theorem (`a_lift`,
  `oB_sum_congr`);
* `row_closed`, `inversion_of_rows` and their `_p` forms: the scaffold shared by the instances;
* `phi_mobius` (`cor:phi-mobius`): with `f = φ` and `∑_{e ∣ k} φ(e) = k` (`SumPhi.sum_phi_at`),
  `φ(N) = ∑_{d ∣ N} μ(d) N/d`.
-/

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Probability.Independence (sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}


namespace LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion

/-! ## Divisibility of a product -/

/-- `[i ∣ N][j ∣ N/i] = [i j ∣ N]` for `i, j ≥ 1`. -/
theorem dv_prod {N i j : PTm n} (hi : Γ ⊢[PRAAx] i ≐ succ (pred i)) (hj : Γ ⊢[PRAAx] j ≐ succ (pred j)) :
    Γ ⊢[PRAAx] eqb (rem N i) zero * eqb (rem (quo N i) j) zero ≐ eqb (rem N (i * j)) zero := by
  let r := rem N i
  let s := rem (quo N i) j
  have combined := Prf.andE₂ (Division.div_mod_mul hi hj (x := N))
  refine Prf.eqTrans ?_ (congrEqb' combined (.eqRefl _)).eqSymm
  refine .orE (eq_or_ne r zero) ?_ ?_
  · let C : List (Fm PTm n) := (r ≐ zero) :: Γ
    have hr : C ⊢[PRAAx] r ≐ zero := Prf.hyp0
    have scaled : C ⊢[PRAAx] eqb s zero ≐ eqb (i * s) zero :=
      GcdFiber.eqb_iff (.impI (mul_eq_zero_of_right Prf.hyp0))
        (.impI (Common.mul_cancel_eq hi.wk.wk (Prf.hyp0.eqTrans (mul_zero _).eqSymm)))
    have reduced := (congrAdd (.eqRefl (i * s)) hr).eqTrans (add_zero _)
    exact (congrMul (eqb_of_eq hr) (.eqRefl _)).eqTrans
      ((one_mul _).eqTrans (scaled.eqTrans (congrEqb' reduced.eqSymm (.eqRefl _))))
  · have nonzero : (neg (r ≐ zero) :: Γ) ⊢[PRAAx] neg (i * s + r ≐ zero) :=
      .impI (Prf.impE Prf.hyp1 (Common.add_eq_zero_right Prf.hyp0))
    exact (zero_mul_l (eqb_of_ne Prf.hyp0) _).eqTrans (eqb_of_ne nonzero).eqSymm

/-- The symmetric form: `sg i [i ∣ N] sg j [j ∣ N/i] = sg j [j ∣ N] sg i [i ∣ N/j]`. -/
theorem dv_symm (N i j : PTm n) :
    Γ ⊢[PRAAx] (sg i * eqb (rem N i) zero) * (sg j * eqb (rem (quo N i) j) zero) ≐
      (sg j * eqb (rem N j) zero) * (sg i * eqb (rem (quo N j) i) zero) := by
  refine .orE (zero_or_succ i) ?_ ?_
  · have hz : ((i ≐ zero) :: Γ) ⊢[PRAAx] sg i ≐ zero := (congrSg Prf.hyp0).eqTrans sg_zero
    exact (zero_mul_l (zero_mul_l hz _) _).eqTrans
      (mul_eq_zero_of_right (zero_mul_l hz _)).eqSymm
  · refine .orE (zero_or_succ j) ?_ ?_
    · have hz : ((j ≐ zero) :: (i ≐ succ (pred i)) :: Γ) ⊢[PRAAx] sg j ≐ zero :=
        (congrSg Prf.hyp0).eqTrans sg_zero
      exact (mul_eq_zero_of_right (zero_mul_l hz _)).eqTrans
        (zero_mul_l (zero_mul_l hz _) _).eqSymm
    · let C : List (Fm PTm n) := (j ≐ succ (pred j)) :: (i ≐ succ (pred i)) :: Γ
      have hj : C ⊢[PRAAx] j ≐ succ (pred j) := Prf.hyp0
      have hi : C ⊢[PRAAx] i ≐ succ (pred i) := Prf.hyp1
      have comm := congrEqb' (congrAp2 remF (.eqRefl N) (mul_comm (Γ := C) i j)) (.eqRefl zero)
      ipra_lc 𝔞 (sg i) * 𝔞 (sg j) * (natEq (dv_prod (N := N) hi hj) - natEq (dv_prod (N := N) hj hi) + natEq comm)

theorem shift_inst2 (g : PTm 2) (a b : PTm n) : Syn.shift (inst2 g a b) = inst2 g (Syn.shift a) (Syn.shift b) := by
  simp only [inst2, Syn.shift, Syn.subst_subst]
  congr 1; funext k; fin_cases k <;> simp

/-- `[N/e = 1] = [N = e]` when `N = e k`, `e ≥ 1`. -/
theorem eqb_quo {N e k : PTm n} (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) (h : Γ ⊢[PRAAx] N ≐ e * k) :
    Γ ⊢[PRAAx] eqb k one ≐ eqb N e := by
  refine GcdFiber.eqb_iff (.impI ?_) (.impI ?_)
  · exact h.wk.eqTrans ((congrMul (.eqRefl _) Prf.hyp0).eqTrans (Common.mul_one_right _))
  · exact Common.mul_cancel_eq he.wk
      (h.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans (Common.mul_one_right _).eqSymm))

/-- Close a gated row by scaling the inner sum and substituting its value at a positive divisor. -/
private theorem close_mobius_row (a : PTm 3) (I : PTm 2) (d N Z P F μ : PTm n)
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hI : ∀ {Δ : List (Fm PTm (n + 1))}, Δ ⊢[PRAAx]
      inst3 a (Syn.shift d) (var 0) (Syn.shift Z) ≐
        Syn.shift ((sg d * eqb (rem N d) zero) * μ) * inst2 I (var 0) (Syn.shift P))
    (hF : ∀ {C : List (Fm PTm n)}, (C ⊢[PRAAx] quo N d ≐ succ (pred (quo N d))) →
      (C ⊢[PRAAx] le (succ (quo N d)) (succ N)) → (C ⊢[PRAAx] ap2 (sumF I) (succ N) P ≐ F)) :
    Γ ⊢[PRAAx] inst2 (oB a) d (pairT (succ N) Z) ≐ ((sg d * eqb (rem N d) zero) * μ) * F := by
  rw [inst2_oB]
  refine (congrAp2 (sumF (rowB a)) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans
    ((sum_scale (rowB a) I (succ N) _ P (pairT d Z) (.allI (.impI ?_))).eqTrans
      (DivisorCases.divisor_quo_congr μ hN hF))
  rw [inst2_rowB, shift_pairT]
  exact (congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans hI

/-- Transport both summands of a signed inversion along the same bounded row identities. -/
private theorem inversion_sum_of_rows (AP AN QP QN : PTm 2) (M X Z V : PTm n)
    (inv : Γ ⊢[PRAAx] ap2 (sumF AP) M X ≐ ap2 (sumF AN) M X + V)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      (inst2 AP (var 0) (Syn.shift X) ≐ inst2 QP (var 0) (Syn.shift Z)) ⋏
      (inst2 AN (var 0) (Syn.shift X) ≐ inst2 QN (var 0) (Syn.shift Z)))) :
    Γ ⊢[PRAAx] ap2 (sumF QP) M Z ≐ V + ap2 (sumF QN) M Z := by
  have atRow := Prf.impE rows.allOpen.wk Prf.hyp0
  have cP := sum_congr_bounded AP QP X Z M (.allI (.impI (Prf.andE₁ atRow)))
  have cN := sum_congr_bounded AN QN X Z M (.allI (.impI (Prf.andE₂ atRow)))
  ipra_lc -natEq cP + natEq inv + natEq cN

end LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion

namespace LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversionP

open LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion (dv_symm eqb_quo shift_inst2 close_mobius_row inversion_sum_of_rows)

section Inversion

variable (f : PTm 2)

/-- `[d ∣ N] μ⁺_{N+1}(d) [e ∣ N/d] f(e, Z)` with `N = fst Z`, over `0 = d`, `1 = e`, `2 = Z`. -/
def aP : PTm 3 := ((sg (var 0) * eqb (rem (fstT (var 2)) (var 0)) zero) * muP (succ (fstT (var 2))) (var 0)) *
  ((sg (var 1) * eqb (rem (quo (fstT (var 2)) (var 0)) (var 1)) zero) * Syn.subst ![var 1, var 2] f)
/-- `[d ∣ N] μ⁻_{N+1}(d) [e ∣ N/d] f(e, Z)`. -/
def aN : PTm 3 := ((sg (var 0) * eqb (rem (fstT (var 2)) (var 0)) zero) * muN (succ (fstT (var 2))) (var 0)) *
  ((sg (var 1) * eqb (rem (quo (fstT (var 2)) (var 0)) (var 1)) zero) * Syn.subst ![var 1, var 2] f)

theorem inst3_aP (d e Z : PTm n) : inst3 (aP f) d e Z =
    ((sg d * eqb (rem (fstT Z) d) zero) * muP (succ (fstT Z)) d) *
      ((sg e * eqb (rem (quo (fstT Z) d) e) zero) * inst2 f e Z) := by
  simp only [inst3, aP, PTm.subst_mul, subst_reindex2]
  simp
theorem inst3_aN (d e Z : PTm n) : inst3 (aN f) d e Z =
    ((sg d * eqb (rem (fstT Z) d) zero) * muN (succ (fstT Z)) d) *
      ((sg e * eqb (rem (quo (fstT Z) d) e) zero) * inst2 f e Z) := by
  simp only [inst3, aN, PTm.subst_mul, subst_reindex2]
  simp

theorem a_pt (d e Z : PTm n) :
    Γ ⊢[PRAAx] (inst3 (aP f) d e Z ≐ ((sg e * eqb (rem (fstT Z) e) zero) * inst2 f e Z) *
        inst2 GP d (pairT (succ (fstT Z)) (quo (fstT Z) e))) ⋏
      (inst3 (aN f) d e Z ≐ ((sg e * eqb (rem (fstT Z) e) zero) * inst2 f e Z) *
        inst2 GN d (pairT (succ (fstT Z)) (quo (fstT Z) e))) := by
  rw [inst3_aP, inst3_aN]
  have g := G_at (Γ := Γ) d (succ (fstT Z)) (quo (fstT Z) e)
  have g₁ := natEq (Prf.andE₁ g); have g₂ := natEq (Prf.andE₂ g)
  refine .andI ?_ ?_
  · ipra_lc 𝔞 (eqb (sq (succ (fstT Z)) d) zero) * 𝔞 (eqb (rem (om (succ (fstT Z)) d) two) zero) * 𝔞 (inst2 f e Z) * natEq (dv_symm (fstT Z) d e) -
      𝔞 (sg e) * 𝔞 (eqb (rem (fstT Z) e) zero) * 𝔞 (inst2 f e Z) * g₁
  · ipra_lc 𝔞 (eqb (sq (succ (fstT Z)) d) zero) * 𝔞 (eqb (rem (om (succ (fstT Z)) d) two) one) * 𝔞 (inst2 f e Z) * natEq (dv_symm (fstT Z) d e) -
      𝔞 (sg e) * 𝔞 (eqb (rem (fstT Z) e) zero) * 𝔞 (inst2 f e Z) * g₂

theorem col_scale (e Z : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF (colB (aP f))) (succ (fstT Z)) (pairT e Z) ≐
        ((sg e * eqb (rem (fstT Z) e) zero) * inst2 f e Z) *
          ap2 (sumF GP) (succ (fstT Z)) (pairT (succ (fstT Z)) (quo (fstT Z) e))) ⋏
      (ap2 (sumF (colB (aN f))) (succ (fstT Z)) (pairT e Z) ≐
        ((sg e * eqb (rem (fstT Z) e) zero) * inst2 f e Z) *
          ap2 (sumF GN) (succ (fstT Z)) (pairT (succ (fstT Z)) (quo (fstT Z) e))) := by
  have hc : Syn.shift ((sg e * eqb (rem (fstT Z) e) zero) * inst2 f e Z) =
      (sg (Syn.shift e) * eqb (rem (fstT (Syn.shift Z)) (Syn.shift e)) zero) * inst2 f (Syn.shift e) (Syn.shift Z) := by
    rw [Mobius.shift_mul', Mobius.shift_mul', shift_inst2]; simp [Syn.shift]
  have hp : Syn.shift (pairT (succ (fstT Z)) (quo (fstT Z) e)) =
      pairT (succ (fstT (Syn.shift Z))) (quo (fstT (Syn.shift Z)) (Syn.shift e)) := by
    simp [Syn.shift]
  refine .andI (sum_scale _ _ _ _ _ _ (.allI (.impI ?_))) (sum_scale _ _ _ _ _ _ (.allI (.impI ?_)))
  · rw [inst2_colB, shift_pairT, hc, hp]
    exact (congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (Prf.andE₁ (a_pt f _ _ _))
  · rw [inst2_colB, shift_pairT, hc, hp]
    exact (congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans (Prf.andE₂ (a_pt f _ _ _))

/-- A column: `C⁺(e) = C⁻(e) + [N = e] f(e, Z)` for `N = fst Z ≥ 1`. -/
theorem col_pt {e Z : PTm n} (hN : Γ ⊢[PRAAx] fstT Z ≐ succ (pred (fstT Z))) :
    Γ ⊢[PRAAx] ap2 (sumF (colB (aP f))) (succ (fstT Z)) (pairT e Z) ≐
      ap2 (sumF (colB (aN f))) (succ (fstT Z)) (pairT e Z) + eqb (fstT Z) e * inst2 f e Z := by
  have cs := col_scale (Γ := Γ) f e Z
  refine DivisorCases.divisor_orE (d := e) (N := fstT Z) ?_ ?_
  · let C : List (Fm PTm n) := (sg e * eqb (rem (fstT Z) e) zero ≐ zero) :: Γ
    have hc : C ⊢[PRAAx] sg e * eqb (rem (fstT Z) e) zero ≐ zero := Prf.hyp0
    have hq : C ⊢[PRAAx] eqb (fstT Z) e ≐ zero := by
      refine eqb_of_ne (.impI ?_)
      have eN : ((fstT Z ≐ e) :: C) ⊢[PRAAx] fstT Z ≐ e := Prf.hyp0
      have he := Common.pos_of_succ (eN.eqSymm.eqTrans hN.wk.wk)
      have hd := (congrAp2 remF eN (.eqRefl e)).eqTrans
        (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_self' he)
      have hOne := (congrMul ((congrSg he).eqTrans (sg_succ _)) (eqb_of_eq hd)).eqTrans (one_mul _)
      exact succ_ne_zero' _ (hOne.eqSymm.eqTrans hc.wk)
    have z₁ := (Prf.andE₁ cs).wk.eqTrans (zero_mul_l (zero_mul_l hc _) _)
    have z₂ := (Prf.andE₂ cs).wk.eqTrans (zero_mul_l (zero_mul_l hc _) _)
    exact z₁.eqTrans (((congrAdd z₂ (zero_mul_l hq _)).eqTrans (add_zero _)).eqSymm)
  · let C : List (Fm PTm n) := (rem (fstT Z) e ≐ zero) :: (e ≐ succ (pred e)) :: Γ
    have he : C ⊢[PRAAx] e ≐ succ (pred e) := Prf.hyp1
    have hd : C ⊢[PRAAx] dvd e (fstT Z) := Prf.hyp0
    have eN := eq_of_dvd' he hd
    have hk := pos_of_eq_mul hN.wk.wk eN
    have hkN := DivisorCases.quo_lt' (N := fstT Z) he
    have one₁ : C ⊢[PRAAx] sg e * eqb (rem (fstT Z) e) zero ≐ one :=
      (congrMul ((congrSg he).eqTrans (sg_succ _)) (eqb_of_eq hd)).eqTrans (one_mul _)
    ipra_lc natEq ((Prf.andE₁ cs).wk.wk : C ⊢[PRAAx] _) - natEq ((Prf.andE₂ cs).wk.wk : C ⊢[PRAAx] _) +
      𝔞 (sg e) * 𝔞 (eqb (rem (fstT Z) e) zero) * 𝔞 (inst2 f e Z) * natEq (cancel_gen hk hkN hkN) +
      𝔞 (sg e) * 𝔞 (eqb (rem (fstT Z) e) zero) * 𝔞 (inst2 f e Z) * natEq (eqb_quo he eN) +
      𝔞 (inst2 f e Z) * 𝔞 (eqb (fstT Z) e) * natEq one₁

/-- `[fst (snd y) = e] f(e, snd y)`, over `0 = e`, `1 = y`. -/
def dltB : PTm 2 := eqb (fstT (sndT (var 1))) (var 0) * Syn.subst ![var 0, sndT (var 1)] f

theorem inst2_dlt (e y : PTm n) : inst2 (dltB f) e y = eqb (fstT (sndT y)) e * inst2 f e (sndT y) := by
  simp only [inst2, dltB, PTm.subst_mul, subst_reindex2]
  simp

/-- Möbius inversion with a parameter: for `N = fst Z ≥ 1`,
`Σ_{d ∣ N} μ⁺(d) Σ_{e ∣ N/d} f(e, Z) = Σ_{d ∣ N} μ⁻(d) Σ_{e ∣ N/d} f(e, Z) + f(N, Z)`. -/
theorem mobius_inversion_p {Z : PTm n} (hN : Γ ⊢[PRAAx] fstT Z ≐ succ (pred (fstT Z))) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (aP f))) (succ (fstT Z)) (pairT (succ (fstT Z)) Z) ≐
      ap2 (sumF (oB (aN f))) (succ (fstT Z)) (pairT (succ (fstT Z)) Z) + inst2 f (fstT Z) Z := by
  have hN' := shift_pos hN
  rw [show Syn.shift (fstT Z) = fstT (Syn.shift Z) by simp [Syn.shift]] at hN'
  have hs : Syn.shift (succ (fstT Z)) = succ (fstT (Syn.shift Z)) := by simp [Syn.shift]
  have cs : Γ ⊢[PRAAx] ap2 (sumF (pB (aP f))) (succ (fstT Z)) (pairT (succ (fstT Z)) Z) ≐
      ap2 (sumF (addBody (pB (aN f)) (dltB f))) (succ (fstT Z)) (pairT (succ (fstT Z)) Z) := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    rw [inst2_addBody, inst2_pB, inst2_pB, inst2_dlt, shift_pairT, hs]
    refine (congrAp2 (sumF (colB (aP f))) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans
      ((col_pt f (e := var 0) (Z := Syn.shift Z) hN'.wk).eqTrans ?_)
    exact congrAdd (congrAp2 (sumF (colB (aN f))) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqSymm
      (congrMul (congrEqb' (congrFst (snd_pair _ _)).eqSymm (.eqRefl _)) (congrInst2 f (.eqRefl _) (snd_pair _ _).eqSymm))
  have dl : Γ ⊢[PRAAx] ap2 (sumF (dltB f)) (succ (fstT Z)) (pairT (succ (fstT Z)) Z) ≐ inst2 f (fstT Z) Z := by
    refine (sum_congr_bounded (dltB f) (dB f) _ (pairT (fstT Z) Z) (succ (fstT Z)) (.allI (.impI ?_))).eqTrans
      (sum_delta f (monus_self _))
    rw [inst2_dlt, inst2_dB, shift_pairT, shift_pairT, hs, show Syn.shift (fstT Z) = fstT (Syn.shift Z) by simp [Syn.shift]]
    exact congrMul (congrEqb' ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _).eqSymm) (.eqRefl _))
      (congrInst2 f (.eqRefl _) ((snd_pair _ _).eqTrans (snd_pair _ _).eqSymm))
  ipra_lc natEq (fubini (aP f) (succ (fstT Z)) (succ (fstT Z)) Z) + natEq cs +
    natEq (sum_add (pB (aN f)) (dltB f) (succ (fstT Z)) (pairT (succ (fstT Z)) Z)) + natEq dl -
    natEq (fubini (aN f) (succ (fstT Z)) (succ (fstT Z)) Z)

/-- A row of the double sum in closed form, with a parameter: if `I(e, P)` is the summand
`[e ≥ 1][e ∣ N/d] f(e, Z)` of the inner sum (`hI`) and that sum is `F` whenever `1 ≤ N/d ≤ N` (`hF`), `N = fst Z`,
then the row of `d` is `[d ∣ N] μ^±(d) F`. -/
theorem row_closed_p (I : PTm 2) (d Z P F : PTm n) (hN : Γ ⊢[PRAAx] fstT Z ≐ succ (pred (fstT Z)))
    (hI : ∀ {Δ : List (Fm PTm (n + 1))}, Δ ⊢[PRAAx]
      (sg (var 0) * eqb (rem (quo (fstT (Syn.shift Z)) (Syn.shift d)) (var 0)) zero) *
          inst2 f (var 0) (Syn.shift Z) ≐ inst2 I (var 0) (Syn.shift P))
    (hF : ∀ {C : List (Fm PTm n)}, (C ⊢[PRAAx] quo (fstT Z) d ≐ succ (pred (quo (fstT Z) d))) →
      (C ⊢[PRAAx] le (succ (quo (fstT Z) d)) (succ (fstT Z))) → (C ⊢[PRAAx] ap2 (sumF I) (succ (fstT Z)) P ≐ F)) :
    Γ ⊢[PRAAx] (inst2 (oB (aP f)) d (pairT (succ (fstT Z)) Z) ≐
        ((sg d * eqb (rem (fstT Z) d) zero) * muP (succ (fstT Z)) d) * F) ⋏
      (inst2 (oB (aN f)) d (pairT (succ (fstT Z)) Z) ≐
        ((sg d * eqb (rem (fstT Z) d) zero) * muN (succ (fstT Z)) d) * F) := by
  refine .andI
    (close_mobius_row (aP f) I d (fstT Z) Z P F _ hN ?_ hF)
    (close_mobius_row (aN f) I d (fstT Z) Z P F _ hN ?_ hF)
  · intro Δ
    rw [inst3_aP]
    simpa [Syn.shift] using congrMul (.eqRefl _) hI
  · intro Δ
    rw [inst3_aN]
    simpa [Syn.shift] using congrMul (.eqRefl _) hI

/-- Möbius inversion with a parameter and the rows in closed form: if the row of `d` is `Q^±(d, Z)` (`row`), then
`∑_{d ≤ N} Q⁺(d, Z) = f(N, Z) + ∑_{d ≤ N} Q⁻(d, Z)` for `N = fst Z ≥ 1`. -/
theorem inversion_of_rows_p (QP QN : PTm 2) {Z : PTm n} (hN : Γ ⊢[PRAAx] fstT Z ≐ succ (pred (fstT Z)))
    (row : ∀ {Δ : List (Fm PTm (n + 1))},
      (Δ ⊢[PRAAx] fstT (Syn.shift Z) ≐ succ (pred (fstT (Syn.shift Z)))) →
      (Δ ⊢[PRAAx] (inst2 (oB (aP f)) (var 0) (pairT (succ (fstT (Syn.shift Z))) (Syn.shift Z)) ≐
          inst2 QP (var 0) (Syn.shift Z)) ⋏
        (inst2 (oB (aN f)) (var 0) (pairT (succ (fstT (Syn.shift Z))) (Syn.shift Z)) ≐
          inst2 QN (var 0) (Syn.shift Z)))) :
    Γ ⊢[PRAAx] ap2 (sumF QP) (succ (fstT Z)) Z ≐ inst2 f (fstT Z) Z + ap2 (sumF QN) (succ (fstT Z)) Z := by
  have hN' := shift_pos hN
  rw [show Syn.shift (fstT Z) = fstT (Syn.shift Z) by simp [Syn.shift]] at hN'
  refine inversion_sum_of_rows (oB (aP f)) (oB (aN f)) QP QN _ _ Z _
    (mobius_inversion_p f hN) (.allI (.impI ?_))
  rw [shift_pairT, show Syn.shift (succ (fstT Z)) = succ (fstT (Syn.shift Z)) by simp [Syn.shift]]
  exact row hN'.wk

end Inversion

end LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversionP

namespace LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion

/-! ## The plain inversion, as the instance `Z = ⟨N, 0⟩` -/

section Inversion

variable (f : PTm 2)

/-- `[d ∣ N] μ⁺_{N+1}(d) [e ∣ N/d] f(e, N)`, over `0 = d`, `1 = e`, `2 = N`. -/
def aP : PTm 3 := ((sg (var 0) * eqb (rem (var 2) (var 0)) zero) * muP (succ (var 2)) (var 0)) *
  ((sg (var 1) * eqb (rem (quo (var 2) (var 0)) (var 1)) zero) * Syn.subst ![var 1, var 2] f)
/-- `[d ∣ N] μ⁻_{N+1}(d) [e ∣ N/d] f(e, N)`. -/
def aN : PTm 3 := ((sg (var 0) * eqb (rem (var 2) (var 0)) zero) * muN (succ (var 2)) (var 0)) *
  ((sg (var 1) * eqb (rem (quo (var 2) (var 0)) (var 1)) zero) * Syn.subst ![var 1, var 2] f)

theorem inst3_aP (d e N : PTm n) : inst3 (aP f) d e N =
    ((sg d * eqb (rem N d) zero) * muP (succ N) d) * ((sg e * eqb (rem (quo N d) e) zero) * inst2 f e N) := by
  simp only [inst3, aP, PTm.subst_mul, subst_reindex2]
  simp
theorem inst3_aN (d e N : PTm n) : inst3 (aN f) d e N =
    ((sg d * eqb (rem N d) zero) * muN (succ N) d) * ((sg e * eqb (rem (quo N d) e) zero) * inst2 f e N) := by
  simp only [inst3, aN, PTm.subst_mul, subst_reindex2]
  simp

/-- `f` read at a packed parameter `Z` through `N = fst Z`. -/
def liftZ : PTm 2 := Syn.subst ![var 0, fstT (var 1)] f

theorem inst2_liftZ (e Z : PTm n) : inst2 (liftZ f) e Z = inst2 f e (fstT Z) := by
  simp only [inst2, liftZ, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp

/-- The summands of the plain and of the parameterized double sum agree at `Z` with `fst Z = N`. -/
theorem a_lift {d e N Z : PTm n} (h : Γ ⊢[PRAAx] fstT Z ≐ N) :
    Γ ⊢[PRAAx] (inst3 (aP f) d e N ≐ inst3 (MobiusInversionP.aP (liftZ f)) d e Z) ⋏
      (inst3 (aN f) d e N ≐ inst3 (MobiusInversionP.aN (liftZ f)) d e Z) := by
  rw [inst3_aP, inst3_aN, MobiusInversionP.inst3_aP, MobiusInversionP.inst3_aN, inst2_liftZ]
  have c := congrMu (Γ := Γ) (d := d) (congrSucc h)
  have r₁ : Γ ⊢[PRAAx] sg d * eqb (rem (fstT Z) d) zero ≐ sg d * eqb (rem N d) zero :=
    congrMul (.eqRefl _) (congrEqb' (congrAp2 remF h (.eqRefl _)) (.eqRefl _))
  have r₂ : Γ ⊢[PRAAx] (sg e * eqb (rem (quo (fstT Z) d) e) zero) * inst2 f e (fstT Z) ≐
      (sg e * eqb (rem (quo N d) e) zero) * inst2 f e N :=
    congrMul (congrMul (.eqRefl _) (congrEqb' (congrAp2 remF (congrAp2 quoF h (.eqRefl _)) (.eqRefl _)) (.eqRefl _)))
      (congrInst2 f (.eqRefl _) h)
  exact .andI (congrMul (congrMul r₁ (Prf.andE₁ c)) r₂).eqSymm (congrMul (congrMul r₁ (Prf.andE₂ c)) r₂).eqSymm

end Inversion

/-- Double sums of two bodies that agree pointwise, one read at `N` and the other at `Z` with `fst Z = N`. -/
theorem oB_sum_congr (a a' : PTm 3) {N Z : PTm n} (M : PTm n) (hZ : Γ ⊢[PRAAx] fstT Z ≐ N)
    (h : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {N Z : PTm m}, (Δ ⊢[PRAAx] fstT Z ≐ N) → ∀ d e : PTm m,
      Δ ⊢[PRAAx] inst3 a d e N ≐ inst3 a' d e Z) :
    Γ ⊢[PRAAx] ap2 (sumF (oB a)) M (pairT M N) ≐ ap2 (sumF (oB a')) M (pairT M Z) := by
  have h1 : Γ.map Fm.shift ⊢[PRAAx] fstT (Syn.shift Z) ≐ Syn.shift N := by simpa [Fm.shift, Syn.shift] using hZ.shift
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_pairT, shift_pairT, inst2_oB, inst2_oB]
  refine (congrAp2 _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans
    (Prf.eqTrans ?_ (congrAp2 _ (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqSymm)
  have h2 : (lt (var 0) (Syn.shift M) :: Γ.map Fm.shift).map Fm.shift ⊢[PRAAx]
      fstT (Syn.shift (Syn.shift Z)) ≐ Syn.shift (Syn.shift N) := by
    simpa [Fm.shift, Syn.shift] using (h1.wk (ψ := lt (var 0) (Syn.shift M))).shift
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_pairT, shift_pairT, inst2_rowB, inst2_rowB]
  exact (congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    ((h h2.wk _ _).eqTrans (congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqSymm)

section Inversion3

variable (f : PTm 2)

/-- Möbius inversion: for `N ≥ 1`,
`∑_{d ∣ N} μ⁺(d) ∑_{e ∣ N/d} f(e) = ∑_{d ∣ N} μ⁻(d) ∑_{e ∣ N/d} f(e) + f(N)`,
i.e. `∑_{d ∣ N} μ(d) F(N/d) = f(N)` for `F(k) = ∑_{e ∣ k} f(e)`. -/
theorem mobius_inversion {N : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (aP f))) (succ N) (pairT (succ N) N) ≐
      ap2 (sumF (oB (aN f))) (succ N) (pairT (succ N) N) + inst2 f N N := by
  let Z : PTm n := pairT N zero
  have hZ : Γ ⊢[PRAAx] fstT Z ≐ N := fst_pair _ _
  have b : Γ ⊢[PRAAx] succ N ≐ succ (fstT Z) := congrSucc hZ.eqSymm
  have p := MobiusInversionP.mobius_inversion_p (Γ := Γ) (liftZ f) (Z := Z)
    (hZ.eqTrans (hN.eqTrans (congrSucc (congrPred hZ.eqSymm))))
  rw [inst2_liftZ] at p
  have cP := (oB_sum_congr (aP f) (MobiusInversionP.aP (liftZ f)) (succ N) hZ
    fun h _ _ => Prf.andE₁ (a_lift f h)).eqTrans (congrAp2 _ b (congrPairT b (.eqRefl _)))
  have cN := (oB_sum_congr (aN f) (MobiusInversionP.aN (liftZ f)) (succ N) hZ
    fun h _ _ => Prf.andE₂ (a_lift f h)).eqTrans (congrAp2 _ b (congrPairT b (.eqRefl _)))
  ipra_lc natEq cP + natEq p + natEq (congrInst2 f hZ hZ) - natEq cN

/-- A row of the double sum in closed form. Let `I(e, P)` be the summand `[e ≥ 1][e ∣ N/d] f(e, N)` of the inner
sum (`hI`, under the binder of `e`), and let that sum be `F` whenever `1 ≤ N/d ≤ N` (`hF`). Then the row of `d` is
`[d ∣ N] μ^±(d) F`. -/
theorem row_closed (I : PTm 2) (d N P F : PTm n) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (hI : ∀ {Δ : List (Fm PTm (n + 1))}, Δ ⊢[PRAAx]
      (sg (var 0) * eqb (rem (quo (Syn.shift N) (Syn.shift d)) (var 0)) zero) * inst2 f (var 0) (Syn.shift N) ≐
        inst2 I (var 0) (Syn.shift P))
    (hF : ∀ {C : List (Fm PTm n)}, (C ⊢[PRAAx] quo N d ≐ succ (pred (quo N d))) →
      (C ⊢[PRAAx] le (succ (quo N d)) (succ N)) → (C ⊢[PRAAx] ap2 (sumF I) (succ N) P ≐ F)) :
    Γ ⊢[PRAAx] (inst2 (oB (aP f)) d (pairT (succ N) N) ≐ ((sg d * eqb (rem N d) zero) * muP (succ N) d) * F) ⋏
      (inst2 (oB (aN f)) d (pairT (succ N) N) ≐ ((sg d * eqb (rem N d) zero) * muN (succ N) d) * F) := by
  refine .andI
    (close_mobius_row (aP f) I d N N P F _ hN ?_ hF)
    (close_mobius_row (aN f) I d N N P F _ hN ?_ hF)
  · intro Δ
    rw [inst3_aP]
    simpa [Syn.shift] using congrMul (.eqRefl _) hI
  · intro Δ
    rw [inst3_aN]
    simpa [Syn.shift] using congrMul (.eqRefl _) hI

/-- Möbius inversion with the rows in closed form: if the row of `d` is `Q^±(d, N)` (`row`), then
`∑_{d ≤ N} Q⁺(d, N) = f(N) + ∑_{d ≤ N} Q⁻(d, N)` for `N ≥ 1`. -/
theorem inversion_of_rows (QP QN : PTm 2) {N : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
    (row : ∀ {Δ : List (Fm PTm (n + 1))}, (Δ ⊢[PRAAx] Syn.shift N ≐ succ (pred (Syn.shift N))) →
      (Δ ⊢[PRAAx] (inst2 (oB (aP f)) (var 0) (pairT (succ (Syn.shift N)) (Syn.shift N)) ≐
          inst2 QP (var 0) (Syn.shift N)) ⋏
        (inst2 (oB (aN f)) (var 0) (pairT (succ (Syn.shift N)) (Syn.shift N)) ≐ inst2 QN (var 0) (Syn.shift N)))) :
    Γ ⊢[PRAAx] ap2 (sumF QP) (succ N) N ≐ inst2 f N N + ap2 (sumF QN) (succ N) N := by
  have hN' := shift_pos hN
  refine inversion_sum_of_rows (oB (aP f)) (oB (aN f)) QP QN _ _ N _
    (mobius_inversion f hN) (.allI (.impI ?_))
  rw [shift_pairT, show Syn.shift (succ N) = succ (Syn.shift N) by simp [Syn.shift]]
  exact row hN'.wk

end Inversion3

/-! ## The Möbius formula for `φ` -/

/-- `φ(e)`, over `0 = e`. -/
abbrev phiB : PTm 2 := ap2 (sumF Totient.totBody) (var 0) (var 0)
/-- `[e ≥ 1][e ∣ k] φ(e)`, over `0 = e`, `1 = k`. -/
abbrev innerB : PTm 2 := (sg (var 0) * eqb (rem (var 1) (var 0)) zero) * ap2 (sumF Totient.totBody) (var 0) (var 0)
/-- `[d ∣ N] μ^±(d) (N/d)`. -/
abbrev QP : PTm 2 := PB * quo (var 1) (var 0)
abbrev QN : PTm 2 := NB * quo (var 1) (var 0)

theorem inst2_phiB (e N : PTm n) : inst2 phiB e N = Totient.phi e := by simp [inst2]
theorem inst2_inner (e k : PTm n) :
    inst2 innerB e k = (sg e * eqb (rem k e) zero) * Totient.phi e := by simp [inst2]
theorem inst2_QP (d N : PTm n) : inst2 QP d N = ((sg d * eqb (rem N d) zero) * muP (succ N) d) * quo N d := by
  simp [inst2]
theorem inst2_QN (d N : PTm n) : inst2 QN d N = ((sg d * eqb (rem N d) zero) * muN (succ N) d) * quo N d := by
  simp [inst2]

/-- `[a ∣ k] = 0` for `a > k ≥ 1`. -/
theorem eqb_rem_big {k a : PTm n} (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) (h : Γ ⊢[PRAAx] lt k a) :
    Γ ⊢[PRAAx] eqb (rem k a) zero ≐ zero := by
  have ha := Common.pos_of_one_le (le_trans (Common.one_le_succ k) h)
  have r := Prf.andE₂ (Division.div_mod_of_lt ha h)
  exact (congrEqb' r (.eqRefl _)).eqTrans (eqb_zero_of_gt (Order.zero_lt_of_eq_succ hk))

/-- A body with the divisor indicator for the dividend stored in the first component. -/
abbrev divisorSumBody (f : PTm 2) : PTm 2 :=
  (sg (var 0) * eqb (rem (fstT (var 1)) (var 0)) zero) * f

theorem inst2_divisorSumBody (f : PTm 2) (a x : PTm n) :
    inst2 (divisorSumBody f) a x = (sg a * eqb (rem (fstT x) a) zero) * inst2 f a x := by
  simp [inst2]

/-- A divisor sum at a positive dividend is unchanged by increasing the cutoff above it. -/
theorem divisor_sum_cut (f : PTm 2) {k N y : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) (hkN : Γ ⊢[PRAAx] le (succ k) (succ N)) :
    Γ ⊢[PRAAx] ap2 (sumF (divisorSumBody f)) (succ N) (pairT k y) ≐
      ap2 (sumF (divisorSumBody f)) (succ k) (pairT k y) := by
  refine sum_ext _ (fun Δ a hs hl => ?_) hkN
  rw [shift_pairT, inst2_divisorSumBody]
  exact zero_mul_l (mul_eq_zero_of_right
    ((congrEqb' (congrAp2 remF (fst_pair _ _) (.eqRefl _)) (.eqRefl _)).eqTrans
      (eqb_rem_big ((shift_pos hk).weaken hs) hl))) _

/-- `∑_{e ≤ N} [e ≥ 1][e ∣ k] φ(e) = k` for `1 ≤ k ≤ N`. -/
theorem inner_sum {k N : PTm n} (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) (hkN : Γ ⊢[PRAAx] le (succ k) (succ N)) :
    Γ ⊢[PRAAx] ap2 (sumF innerB) (succ N) k ≐ k := by
  have hk' := shift_pos hk
  have cut : Γ ⊢[PRAAx] ap2 (sumF innerB) (succ N) k ≐ ap2 (sumF innerB) (succ k) k := by
    refine sum_ext innerB (fun Δ a hs hl => ?_) hkN
    rw [inst2_inner]
    exact zero_mul_l (mul_eq_zero_of_right (eqb_rem_big (hk'.weaken hs) hl)) _
  refine cut.eqTrans ((sum_congr_bounded innerB SumPhi.dpB _ _ _ (.allI (.impI ?_))).eqTrans
    (SumPhi.sum_phi_at hk))
  rw [inst2_inner, SumPhi.inst2_dp]
  let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift (succ k)) :: Γ.map Fm.shift
  refine .orE (zero_or_succ (var 0 : PTm (n + 1))) ?_ ?_
  · have h0 : ((var 0 ≐ zero) :: Δ) ⊢[PRAAx] (var 0 : PTm (n + 1)) ≐ zero := Prf.hyp0
    have p0 : ((var 0 ≐ zero) :: Δ) ⊢[PRAAx] Totient.phi (var 0 : PTm (n + 1)) ≐ zero :=
      (congrAp2 (sumF Totient.totBody) h0 h0).eqTrans (sum_zero _ _)
    exact (mul_eq_zero_of_right p0).eqTrans (mul_eq_zero_of_right p0).eqSymm
  · have h1 : ((var 0 ≐ succ (pred (var 0))) :: Δ) ⊢[PRAAx] (var 0 : PTm (n + 1)) ≐ succ (pred (var 0)) :=
      Prf.hyp0
    have s1 := (congrSg h1).eqTrans (sg_succ _)
    exact (congrMul (congrMul s1 (.eqRefl _)) (.eqRefl _)).eqTrans (by ipra_ring)

/-- A row of the double sum for `f = φ`: `[d ∣ N] μ^±(d) ∑_{e ∣ N/d} φ(e) = [d ∣ N] μ^±(d) (N/d)`. -/
theorem row_phi {d N : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] (inst2 (oB (aP phiB)) d (pairT (succ N) N) ≐ inst2 QP d N) ⋏
      (inst2 (oB (aN phiB)) d (pairT (succ N) N) ≐ inst2 QN d N) := by
  rw [inst2_QP, inst2_QN]
  refine row_closed phiB innerB d N (quo N d) (quo N d) hN ?_ fun hk hkN => inner_sum hk hkN
  intro Δ
  rw [show Syn.shift (quo N d) = quo (Syn.shift N) (Syn.shift d) by simp [Syn.shift], inst2_inner, inst2_phiB]
  exact .eqRefl _

/-- `cor:phi-mobius`: `φ(N) = ∑_{d ∣ N} μ(d) N/d` for `N ≥ 1`, as
`∑_{d ∣ N} μ⁺(d) N/d = φ(N) + ∑_{d ∣ N} μ⁻(d) N/d`. -/
theorem phi_mobius {N : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] ap2 (sumF QP) (succ N) N ≐ Totient.phi N + ap2 (sumF QN) (succ N) N := by
  have h := inversion_of_rows phiB QP QN hN fun h => row_phi h
  rwa [inst2_phiB] at h

end LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion

export_ipra AnalyticNumberTheory.MobiusInversion (eqb_rem_big mobius_inversion)
