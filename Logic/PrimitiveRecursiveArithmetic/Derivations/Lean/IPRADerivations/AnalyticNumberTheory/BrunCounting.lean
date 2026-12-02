import IPRADerivations.Probability.MedianCounts
import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.BlockSum

/-!
# Counting along residue classes: Brun's finite counting error

Packet: `brun_ipra_2026-11-15`, `sections/02_finite_arithmetic.tex`, Lemma `lem:count-error`. For a
modulus `D = d' + 1` and a weight `f(t, p) ≥ 0` on residues `t < D` (for Brun, the indicator of the
`ρ(D)` roots of `n(n + 2) ≡ 0`), put

  `A(X) = ∑_{n<X} f(n mod D)`,   `ρ = A(D) = ∑_{t<D} f(t)`.

* `block`: `A(M + D) = A(M) + ρ`, since `n ↦ n mod D` has period `D`;
* `blocks`: `A(D q + r) = q ρ + A(r)`;
* `partial_le`: `A(r) ≤ ρ` for `r ≤ D`;
* `count_upper`, `count_lower` (`lem:count-error`): `|D A(X) − X ρ| ≤ D ρ`, i.e.
  `|A(X) − X ρ/D| ≤ ρ`, as the two cleared inequalities `D A(X) ≤ X ρ + D ρ` and
  `X ρ ≤ D A(X) + D ρ`.

The counting window here is `0 ≤ n < X`; the packet's window `1 ≤ n ≤ X` is the same statement for
the shifted weight.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BrunCounting

open_ipra exports
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Weight

variable (f : PTm 2)

/-- `f(n mod fst y, snd y)`. -/
def gB : PTm 2 := Syn.subst ![rem (var 0) (fstT (var 1)), sndT (var 1)] f

theorem inst2_g (i y : PTm n) : inst2 (gB f) i y = inst2 f (rem i (fstT y)) (sndT y) := by
  simp only [inst2, gB, Syn.subst_subst]
  congr 1; funext j; fin_cases j <;> simp

theorem g_at (i D p : PTm n) : Γ ⊢[PRAAx] inst2 (gB f) i (pairT D p) ≐ inst2 f (rem i D) p := by
  rw [inst2_g]
  exact congrInst2 f (congrAp2 remF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

/-- `A(X) = ∑_{n<X} f(n mod D)`. -/
abbrev A (X D p : PTm n) : PTm n := ap2 (sumF (gB f)) X (pairT D p)

theorem g_period (M d' p : PTm n) :
    Γ ⊢[PRAAx] inst2 (gB f) (M + succ d') (pairT (succ d') p) ≐ inst2 (gB f) M (pairT (succ d') p) := by
  refine (g_at f _ _ _).eqTrans (.eqTrans ?_ (g_at f _ _ _).eqSymm)
  exact congrInst2 f (rem_eq_of_eq' (k₁ := zero) (k₂ := one) (by ipra_ring)) (.eqRefl _)

-- A window beginning at a multiple of the modulus has the same sum as the initial window.
private theorem aligned_window {M : PTm n} (q K d' p : PTm n) (hM : Γ ⊢[PRAAx] M ≐ q * succ d') :
    Γ ⊢[PRAAx] ap2 (sumF (offB (gB f))) K (pairT M (pairT (succ d') p)) ≐ A f K (succ d') p := by
  refine sum_congr_bounded _ _ _ _ K (.allI (.impI ?_))
  have sh : Syn.shift (succ d') = succ (Syn.shift d') := by simp [Syn.shift]
  simp only [shift_pairT, sh]
  have e : (Γ.map Fm.shift) ⊢[PRAAx] Syn.shift M ≐ Syn.shift q * succ (Syn.shift d') := by
    simpa only [Syn.shift, PTm.subst_mul, ConciseIPRA.PTm.subst_succ] using Order.shift_eq hM
  refine (inst2_offB_pair (gB f) _ _ _).eqTrans
    ((g_at f _ _ _).eqTrans ((congrInst2 f ?_ (.eqRefl _)).eqTrans (g_at f _ _ _).eqSymm))
  exact rem_eq_of_eq' (k₁ := zero) (k₂ := Syn.shift q) (by ipra_lc natEq e.wk)

/-- `A(M + D) = A(M) + ρ`. -/
theorem block (M d' p : PTm n) :
    Γ ⊢[PRAAx] A f (M + succ d') (succ d') p ≐ A f M (succ d') p + A f (succ d') (succ d') p := by
  refine (congrAp2 (sumF (gB f)) (add_comm M (succ d')) (.eqRefl _)).eqTrans ((sum_split _ _ _ _).eqTrans ?_)
  exact (congrAdd (.eqRefl _) (aligned_window f one M d' p (one_mul _).eqSymm)).eqTrans (add_comm _ _)

theorem block_base (d' p : PTm n) :
    Γ ⊢[PRAAx] A f (zero + succ d') (succ d') p ≐ A f zero (succ d') p + A f (succ d') (succ d') p :=
  block f zero d' p

set_option linter.unusedVariables false in
theorem block_step {M d' p : PTm n}
    (ih : Γ ⊢[PRAAx] A f (M + succ d') (succ d') p ≐ A f M (succ d') p + A f (succ d') (succ d') p) :
    Γ ⊢[PRAAx] A f (succ M + succ d') (succ d') p ≐ A f (succ M) (succ d') p + A f (succ d') (succ d') p :=
  block f (succ M) d' p

/-- `A(D q + r) = q ρ + A(r)`. -/
theorem blocks (q r d' p : PTm n) :
    Γ ⊢[PRAAx] A f (succ d' * q + r) (succ d') p ≐ q * A f (succ d') (succ d') p + A f r (succ d') p := by
  have full : Γ ⊢[PRAAx] A f (succ d' * q) (succ d') p ≐ q * A f (succ d') (succ d') p := by
    refine (congrAp2 (sumF (gB f)) (mul_comm _ _) (.eqRefl _)).eqTrans
      ((BlockSum.block_sum (gB f) q (succ d') (pairT (succ d') p)).eqTrans ?_)
    refine (sum_congr_bounded _ (var 1 : PTm 2) _ _ q (.allI (.impI ?_))).eqTrans (sum_const_param q _)
    simp only [A, Syn.shift, subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ]
    exact (BlockSum.blk_at (gB f) _ _ _).eqTrans (aligned_window f (var 0) _ _ _ (.eqRefl _))
  exact (sum_split (gB f) _ _ _).eqTrans (congrAdd full (aligned_window f q r d' p (mul_comm _ _)))

theorem blocks_base (r d' p : PTm n) :
    Γ ⊢[PRAAx] A f (succ d' * zero + r) (succ d') p ≐ zero * A f (succ d') (succ d') p + A f r (succ d') p :=
  blocks f zero r d' p

set_option linter.unusedVariables false in
theorem blocks_step {q r d' p : PTm n}
    (ih : Γ ⊢[PRAAx] A f (succ d' * q + r) (succ d') p ≐ q * A f (succ d') (succ d') p + A f r (succ d') p) :
    Γ ⊢[PRAAx] A f (succ d' * succ q + r) (succ d') p ≐ succ q * A f (succ d') (succ d') p + A f r (succ d') p :=
  blocks f (succ q) r d' p

/-- `A(r) ≤ ρ` for `r ≤ D`. -/
theorem partial_le {r D : PTm n} (p : PTm n) (h : Γ ⊢[PRAAx] le r D) : Γ ⊢[PRAAx] le (A f r D p) (A f D D p) := by
  have sp := sum_split (Γ := Γ) (gB f) r (monus D r) (pairT D p)
  refine le_of_eq_add (d := ap2 (sumF (offB (gB f))) (monus D r) (pairT r (pairT D p))) ?_
  exact (congrAp2 (sumF (gB f)) (eq_add_of_le h) (.eqRefl _)).eqTrans sp

theorem count_bounds (X d' p : PTm n) :
    Γ ⊢[PRAAx] le (succ d' * A f X (succ d') p)
        (X * A f (succ d') (succ d') p + succ d' * A f (succ d') (succ d') p) ⋏
      le (X * A f (succ d') (succ d') p)
        (succ d' * A f X (succ d') p + succ d' * A f (succ d') (succ d') p) := by
  have dm := div_mod (Γ := Γ) X d'
  have ex := dm.andE₁
  have hr := le_of_lt dm.andE₂
  have ha := (congrAp2 (sumF (gB f)) ex (.eqRefl (pairT (succ d') p))).eqTrans
    (blocks f (quo X (succ d')) (rem X (succ d')) d' p)
  refine .andI ?_ ?_
  · ipra_le (𝔞 d' + 1) * sl (partial_le f p hr) + 𝔞 (rem X (succ d')) * 𝔞 (A f (succ d') (succ d') p) with
      𝔞 (A f (succ d') (succ d') p) * natEq ex - (𝔞 d' + 1) * natEq ha
  · ipra_le 𝔞 (A f (succ d') (succ d') p) * sl hr + (𝔞 d' + 1) * 𝔞 (A f (rem X (succ d')) (succ d') p) with
      (𝔞 d' + 1) * natEq ha - 𝔞 (A f (succ d') (succ d') p) * natEq ex

/-- `lem:count-error`, upper half: `D A(X) ≤ X ρ + D ρ`. -/
theorem count_upper (X d' p : PTm n) :
    Γ ⊢[PRAAx] le (succ d' * A f X (succ d') p) (X * A f (succ d') (succ d') p + succ d' * A f (succ d') (succ d') p) :=
  (count_bounds f X d' p).andE₁

/-- `lem:count-error`, lower half: `X ρ ≤ D A(X) + D ρ`. -/
theorem count_lower (X d' p : PTm n) :
    Γ ⊢[PRAAx] le (X * A f (succ d') (succ d') p) (succ d' * A f X (succ d') p + succ d' * A f (succ d') (succ d') p) :=
  (count_bounds f X d' p).andE₂

end Weight

end LeanProofs.IPRA.AnalyticNumberTheory.BrunCounting
