import IPRADerivations.AnalyticNumberTheory.SelbergLeibniz
import IPRADerivations.AnalyticNumberTheory.DivisorSplit
import IPRADerivations.Core.OrderCertificates

/-!
# Associativity of the finite Dirichlet convolution

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, §"Selberg's symmetry
formula": "All convolution rearrangements below are rearrangements of finite divisor sums." For bodies
`f, g, h` (with a parameter `y`) and `m ≥ 1`,

  `(f * (g * h))(m) = ((f * g) * h)(m)`                                                (`conv_assoc`)

for the convolution `DirichletLeibniz.conv`. The proof writes the right side as the double sum
`Σ_{k ≤ m} Σ_{d ≤ m} [k ∣ m][d ∣ k] f(d) g(k/d) h(m/k)` (`rhs_row`: the inner range `d ≤ k` extends to
`d ≤ m` since larger `d` do not divide `k ≥ 1`, `MobiusBounds.sum_ext`), exchanges it (`Core/Fubini`),
and reindexes each column `k = d e` (`SumReindex.reindex_eq`, with `⌊m/d⌋ + 1` multiples of `d` up to
`m`, `multiples_upto`) to `Σ_{e ≤ m/d} [de ∣ m] f(d) g(e) h(m/(de))` (`col_pt`). The same sum is the
row `d` of the left side (`row_pt`), by `[d ∣ m][e ∣ m/d] = [de ∣ m]` (`MobiusInversion.dv_prod`) and
`⌊⌊m/d⌋/e⌋ = ⌊m/(de)⌋` (`quo_quo`).

With `SelbergLeibniz.selberg_leibniz` this gives `Λ * L = Λ * (Λ * 𝟏) = (Λ * Λ) * 𝟏`, the rearrangement
in the packet's `L² = 𝟏 * (Λ * Λ + 𝒟Λ)` (`lam_conv_L`, `selberg_divisor`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionAssoc

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB conv DwB inst2_cvB inst2_DwB cv_at)
open LeanProofs.IPRA.AnalyticNumberTheory.SelbergLeibniz (lamF lam_conv_one selberg_leibniz)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lw)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion (dv_prod shift_inst2)
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusBounds (sum_ext shift_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SumReindex (riB inst2_riB reindex_eq)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (zero_mul_l congrEqb' congrSg)
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' pos_of_eq_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Arithmetic of quotients -/

theorem pos_of_eq {t e : PTm n} (h : Γ ⊢[PRAAx] t ≐ succ e) : Γ ⊢[PRAAx] t ≐ succ (pred t) :=
  pos_of_eq_succ h

/-- `k mod a = k` for `k < a`. -/
theorem rem_small {k a : PTm n} (h : Γ ⊢[PRAAx] lt k a) : Γ ⊢[PRAAx] rem k a ≐ k := by
  have ha := Common.pos_of_one_le (le_trans (Common.one_le_succ k) h)
  exact Prf.andE₂ (Division.div_mod_of_lt ha h)

/-- `⌊⌊m/d⌋/e⌋ = ⌊m/(de)⌋` for `d, e ≥ 1`. -/
theorem quo_quo {m d e : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (he : Γ ⊢[PRAAx] e ≐ succ (pred e)) :
    Γ ⊢[PRAAx] quo (quo m d) e ≐ quo m (d * e) :=
  (Prf.andE₁ (Division.div_mod_mul hd he)).eqSymm

/-- `Q + 1 + (d − 1) = d (⌊Q/d⌋ + 1) + (Q mod d)`, with atoms. -/
alias quo_add_aux := Totient.succ_add_of_div_eq

/-- `#{k ≤ m : d ∣ k} = ⌊m/d⌋ + 1` for `d ≥ 1`. -/
theorem multiples_upto {Q d : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] ap2 (sumF Totient.mulBody) (succ Q) d ≐ succ (quo Q d) :=
  Totient.count_multiples_succ hd

theorem sg_pos {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) : Γ ⊢[PRAAx] sg a ≐ one :=
  (congrSg h).eqTrans (sg_succ _)

/-- Multiplication by a positive natural number preserves the zero test. -/
theorem sg_mul_pos {d : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) (q : PTm n) :
    Γ ⊢[PRAAx] sg (d * q) ≐ sg q := by
  refine .orE (zero_or_succ q) ?_ ?_
  · exact (congrSg (mul_eq_zero_of_right Prf.hyp0)).eqTrans (congrSg Prf.hyp0).eqSymm
  · exact (sg_pos (pos_mul' hd.wk Prf.hyp0)).eqTrans (sg_pos Prf.hyp0).eqSymm

theorem eqb_succ_zero (a : PTm n) : Γ ⊢[PRAAx] eqb (succ a) zero ≐ zero :=
  eqb_of_ne (.impI (succ_ne_zero Prf.hyp0))

/-! ## Bodies -/

section Assoc

variable (f g h : PTm 2)

/-- `[d ∣ m]` with `d ≥ 1`. -/
abbrev dv (d m : PTm n) : PTm n := sg d * eqb (rem m d) zero

private theorem dv_zero {d m : PTm n} (hd : Γ ⊢[PRAAx] d ≐ zero) : Γ ⊢[PRAAx] dv d m ≐ zero :=
  mul_eq_zero_of_left ((congrSg hd).eqTrans sg_zero)

private theorem cv_at_zero {d m y : PTm n} (hd : Γ ⊢[PRAAx] d ≐ zero) :
    Γ ⊢[PRAAx] inst2 (cvB f g) d (pairT m y) ≐ zero :=
  (cv_at f g d m y).eqTrans (mul_eq_zero_of_left (dv_zero hd))

private theorem shift_dv_mul (a : PTm 2) (d m i y : PTm n) :
    Syn.shift (dv d m * inst2 a i y) = dv (Syn.shift d) (Syn.shift m) * inst2 a (Syn.shift i) (Syn.shift y) := by
  simp [Syn.shift, subst_inst2]

/-- `(g * h)(k)` as a body over `0 = k`, `1 = y`. -/
abbrev cvF (g h : PTm 2) : PTm 2 := ap2 (sumF (cvB g h)) (succ (var 0)) (pairT (var 0) (var 1))

theorem inst2_cvF (k y : PTm n) : inst2 (cvF g h) k y = conv g h k y := by simp [inst2, subst_ap2]

/-- `[k ∣ m] [d ∣ k] f(d) g(k/d) h(m/k)` over `0 = k`, `1 = d`, `2 = ⟨m, y⟩`. -/
def aT : PTm 3 := (sg (var 0) * eqb (rem (fstT (var 2)) (var 0)) zero) *
  Syn.subst ![var 1, pairT (var 0) (sndT (var 2))] (cvB f g) *
  Syn.subst ![quo (fstT (var 2)) (var 0), sndT (var 2)] h

theorem inst3_aT (k d z : PTm n) : inst3 (aT f g h) k d z =
    dv k (fstT z) * inst2 (cvB f g) d (pairT k (sndT z)) * inst2 h (quo (fstT z) k) (sndT z) := by
  simp only [inst3, aT, PTm.subst_mul, subst_reindex2]
  simp

private theorem aT_at (k d m y : PTm n) :
    Γ ⊢[PRAAx] inst3 (aT f g h) k d (pairT m y) ≐
      dv k m * inst2 (cvB f g) d (pairT k y) * inst2 h (quo m k) y := by
  rw [inst3_aT]
  exact congrMul
    (congrMul (congrMul (.eqRefl _) (congrEqb' (congrAp2 remF (fst_pair _ _) (.eqRefl _)) (.eqRefl _)))
      (congrInst2 (cvB f g) (.eqRefl _) (congrPairT (.eqRefl _) (snd_pair _ _))))
    (congrInst2 h (congrAp2 quoF (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))

/-- `[de ∣ m] [e ≥ 1] f(d) g(e) h(m/(de))` over `0 = e`, `1 = ⟨d, ⟨m, y⟩⟩`. -/
def HB : PTm 2 := eqb (rem (fstT (sndT (var 1))) (fstT (var 1) * var 0)) zero * sg (var 0) *
  (Syn.subst ![fstT (var 1), sndT (sndT (var 1))] f * Syn.subst ![var 0, sndT (sndT (var 1))] g) *
  Syn.subst ![quo (fstT (sndT (var 1))) (fstT (var 1) * var 0), sndT (sndT (var 1))] h

theorem inst2_HB (e w : PTm n) : inst2 (HB f g h) e w =
    eqb (rem (fstT (sndT w)) (fstT w * e)) zero * sg e *
      (inst2 f (fstT w) (sndT (sndT w)) * inst2 g e (sndT (sndT w))) *
      inst2 h (quo (fstT (sndT w)) (fstT w * e)) (sndT (sndT w)) := by
  simp only [inst2, HB, PTm.subst_mul, subst_reindex2, subst_reindex2]
  simp

theorem HB_at (e d m y : PTm n) : Γ ⊢[PRAAx] inst2 (HB f g h) e (pairT d (pairT m y)) ≐
    eqb (rem m (d * e)) zero * sg e * (inst2 f d y * inst2 g e y) * inst2 h (quo m (d * e)) y := by
  rw [inst2_HB]
  have fd : Γ ⊢[PRAAx] fstT (pairT d (pairT m y)) ≐ d := fst_pair _ _
  have s1 : Γ ⊢[PRAAx] sndT (pairT d (pairT m y)) ≐ pairT m y := snd_pair _ _
  have fm : Γ ⊢[PRAAx] fstT (sndT (pairT d (pairT m y))) ≐ m := Prf.fstE s1
  have sy : Γ ⊢[PRAAx] sndT (sndT (pairT d (pairT m y))) ≐ y := Prf.sndE s1
  exact congrMul (congrMul (congrMul (congrEqb' (congrAp2 remF fm (congrMul fd (.eqRefl _))) (.eqRefl _)) (.eqRefl _))
    (congrMul (congrInst2 f fd sy) (congrInst2 g (.eqRefl _) sy)))
    (congrInst2 h (congrAp2 quoF fm (congrMul fd (.eqRefl _))) sy)

/-! ## The left side, row by row -/

/-- For `d ≥ 1`: `[de ∣ m][e ≥ 1] f(d) g(e) h(m/(de)) = ([d ∣ m] f(d)) · [e ∣ m/d] g(e) h((m/d)/e)`. -/
theorem row_pt {e d m y : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] inst2 (HB f g h) e (pairT d (pairT m y)) ≐
      (dv d m * inst2 f d y) * inst2 (cvB g h) e (pairT (quo m d) y) := by
  refine (HB_at f g h e d m y).eqTrans (.eqTrans ?_ (congrMul (.eqRefl _) (cv_at g h e (quo m d) y)).eqSymm)
  refine .orE (zero_or_succ e) ?_ ?_
  · let Δ : List (Fm PTm n) := (e ≐ zero) :: Γ
    have s0 : Δ ⊢[PRAAx] sg e ≐ zero := (congrSg Prf.hyp0).eqTrans sg_zero
    refine (zero_mul_l (zero_mul_l (mul_eq_zero_of_right s0) _) _).eqTrans ?_
    exact (mul_eq_zero_of_right (zero_mul_l (zero_mul_l s0 _) _)).eqSymm
  · let Δ : List (Fm PTm n) := (e ≐ succ (pred e)) :: Γ
    have he : Δ ⊢[PRAAx] e ≐ succ (pred e) := Prf.hyp0
    have dp := dv_prod (N := m) hd.wk he
    have qq := quo_quo (m := m) hd.wk he
    have sd : Δ ⊢[PRAAx] sg d ≐ one := sg_pos hd.wk
    refine (congrMul (congrMul (congrMul dp.eqSymm (.eqRefl _)) (.eqRefl _))
      (congrInst2 h qq.eqSymm (.eqRefl _))).eqTrans ?_
    refine .eqTrans ?_ (congrMul (congrMul (congrMul sd (.eqRefl _)) (.eqRefl _)) (.eqRefl _)).eqSymm
    ipra_ring

/-- For `d ≥ 1`, the row `d` of `f * (g * h)` is `Σ_{e ≤ m/d} [de ∣ m] f(d) g(e) h(m/(de))`. -/
theorem lhs_row {d m y : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] inst2 (cvB f (cvF g h)) d (pairT m y) ≐
      ap2 (sumF (HB f g h)) (succ (quo m d)) (pairT d (pairT m y)) := by
  refine (cv_at f (cvF g h) d m y).eqTrans ?_
  rw [inst2_cvF]
  have sc := sum_scale (Γ := Γ) (HB f g h) (cvB g h) (succ (quo m d)) (dv d m * inst2 f d y) (pairT (quo m d) y)
    (pairT d (pairT m y)) (.allI (.impI ?_))
  · refine .eqTrans ?_ sc.eqSymm
    ipra_ring
  · simp only [shift_pairT, shift_dv_mul]
    rw [show Syn.shift (quo m d) = quo (Syn.shift m) (Syn.shift d) by simp [Syn.shift]]
    exact row_pt f g h (shift_pos hd).wk

/-! ## The right side, row by row -/

/-- Row `k < m + 1` of `(f * g) * h`, extended to the rectangle `d ≤ m`. -/
theorem rhs_row {k m y : PTm n} (hk : Γ ⊢[PRAAx] lt k (succ m)) :
    Γ ⊢[PRAAx] inst2 (cvB (cvF f g) h) k (pairT m y) ≐
      inst2 (oB (aT f g h)) k (pairT (succ m) (pairT m y)) := by
  refine (cv_at (cvF f g) h k m y).eqTrans (.eqTrans ?_ (oB_at (aT f g h) k (succ m) (pairT m y)).eqSymm)
  rw [inst2_cvF]
  -- the row is `[k ∣ m] h(m/k) · Σ_{d ≤ m} [d ∣ k] f(d) g(k/d)`
  have sc := sum_scale (Γ := Γ) (rowB (aT f g h)) (cvB f g) (succ m) (dv k m * inst2 h (quo m k) y) (pairT k y)
    (pairT k (pairT m y)) (.allI (.impI ?_))
  · refine .eqTrans ?_ sc.eqSymm
    refine .orE (zero_or_succ k) ?_ ?_
    · have dz : (k ≐ zero) :: Γ ⊢[PRAAx] dv k m ≐ zero := dv_zero Prf.hyp0
      exact (zero_mul_l dz _).eqTrans (zero_mul_l (zero_mul_l dz _) _).eqSymm
    · let Δ : List (Fm PTm n) := (k ≐ succ (pred k)) :: Γ
      have hk1 : Δ ⊢[PRAAx] k ≐ succ (pred k) := Prf.hyp0
      have ext : Δ ⊢[PRAAx] ap2 (sumF (cvB f g)) (succ m) (pairT k y) ≐ conv f g k y := by
        refine sum_ext (cvB f g) (fun Δ' a hs hl => ?_) (hk.wk : Δ ⊢[PRAAx] le (succ k) (succ m))
        rw [shift_pairT]
        refine (cv_at f g a _ _).eqTrans (zero_mul_l ?_ _)
        have hk' := (shift_pos hk1).weaken hs
        refine mul_eq_zero_of_right ((congrEqb' ((rem_small hl).eqTrans hk') (.eqRefl _)).eqTrans
          (eqb_succ_zero _))
      refine (congrMul (.eqRefl _) (congrMul ext.eqSymm (.eqRefl _))).eqTrans ?_
      ipra_ring
  · simp only [shift_pairT]
    rw [inst2_rowB, shift_dv_mul,
      show Syn.shift (quo m k) = quo (Syn.shift m) (Syn.shift k) by simp [Syn.shift]]
    refine (congrInst3 (aT f g h) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      ((aT_at f g h _ _ _ _).eqTrans ?_)
    ipra_ring

/-! ## The columns -/

/-- For `d ≥ 1`, a column term is `[d ∣ k] H(k/d)`. -/
theorem col_pt {k d m y : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] inst2 (colB (aT f g h)) k (pairT d (pairT m y)) ≐
      inst2 (riB (HB f g h)) k (pairT d (pairT d (pairT m y))) := by
  rw [inst2_colB, inst2_riB]
  refine (congrInst3 (aT f g h) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
    ((aT_at f g h _ _ _ _).eqTrans ?_)
  refine (congrMul (congrMul (.eqRefl (dv k m)) (cv_at f g d k y)) (.eqRefl _)).eqTrans ?_
  have fd : Γ ⊢[PRAAx] fstT (pairT d (pairT d (pairT m y))) ≐ d := fst_pair _ _
  refine .eqTrans ?_ (congrMul (congrEqb' (congrAp2 remF (.eqRefl _) fd) (.eqRefl _))
    ((congrInst2 (HB f g h) (congrAp2 quoF (.eqRefl _) fd) (snd_pair _ _)).eqTrans (HB_at f g h _ d m y))).eqSymm
  refine .orE (eq_or_ne (rem k d) zero) ?_ ?_
  · have hr : (dvd d k :: Γ) ⊢[PRAAx] dvd d k := Prf.hyp0
    have kq := eq_of_dvd' hd.wk hr
    have hdv := (congrMul (sg_pos hd.wk) (eqb_of_eq hr)).eqTrans (one_mul _)
    have sk := (congrSg kq).eqTrans (sg_mul_pos hd.wk _)
    refine (congrMul (congrMul (congrMul sk (congrEqb' (congrAp2 remF (.eqRefl _) kq) (.eqRefl _)))
      (congrMul hdv (.eqRefl _))) (congrInst2 h (congrAp2 quoF (.eqRefl _) kq) (.eqRefl _))).eqTrans ?_
    refine .eqTrans ?_ (congrMul (eqb_of_eq hr) (.eqRefl _)).eqSymm
    ipra_ring
  · have e0 : (neg (dvd d k) :: Γ) ⊢[PRAAx] eqb (rem k d) zero ≐ zero := eqb_of_ne Prf.hyp0
    have h0 : (neg (dvd d k) :: Γ) ⊢[PRAAx] dv d k ≐ zero := mul_eq_zero_of_right e0
    exact (mul_eq_zero_of_left (mul_eq_zero_of_right (mul_eq_zero_of_left h0))).eqTrans (mul_eq_zero_of_left e0).eqSymm

/-- Column `d ≥ 1`: `Σ_{k ≤ m} [k ∣ m][d ∣ k] f(d) g(k/d) h(m/k) = Σ_{e ≤ m/d} H(e)`. -/
theorem col_eq {d m y : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d)) :
    Γ ⊢[PRAAx] ap2 (sumF (colB (aT f g h))) (succ m) (pairT d (pairT m y)) ≐
      ap2 (sumF (HB f g h)) (succ (quo m d)) (pairT d (pairT m y)) := by
  refine (sum_congr_bounded _ (riB (HB f g h)) _ (pairT d (pairT d (pairT m y))) (succ m) (.allI (.impI ?_))).eqTrans
    ((reindex_eq (HB f g h) (succ m) hd).eqTrans
      (congrAp2 (sumF (HB f g h)) (multiples_upto hd) (.eqRefl _)))
  simp only [shift_pairT]
  exact col_pt f g h (shift_pos hd).wk

/-- A column of the rectangle equals the corresponding row of `f * (g * h)`. -/
theorem col_row (d m y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (aT f g h)) d (pairT (succ m) (pairT m y)) ≐ inst2 (cvB f (cvF g h)) d (pairT m y) := by
  rw [inst2_pB]
  refine (congrAp2 (sumF (colB (aT f g h))) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans ?_
  refine .orE (zero_or_succ d) ?_ ?_
  · let Δ : List (Fm PTm n) := (d ≐ zero) :: Γ
    have hz : Δ ⊢[PRAAx] ap2 (sumF (colB (aT f g h))) (succ m) (pairT d (pairT m y)) ≐ zero := by
      refine sum_zero_of_all _ _ (.allI ?_) _
      simp only [inst2_colB, shift_pairT]
      refine (congrInst3 (aT f g h) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
        ((aT_at f g h _ _ _ _).eqTrans ?_)
      have hd0 : Δ.map Fm.shift ⊢[PRAAx] Syn.shift d ≐ zero := by
        have hd' := (Prf.hyp0 : Δ ⊢[PRAAx] d ≐ zero).shift
        simp only [Fm.shift, Fm.subst_eq, ConciseIPRA.PTm.subst_zero] at hd'
        exact hd'
      exact mul_eq_zero_of_left (mul_eq_zero_of_right (cv_at_zero f g hd0))
    exact hz.eqTrans (cv_at_zero f (cvF g h) Prf.hyp0).eqSymm
  · let Δ : List (Fm PTm n) := (d ≐ succ (pred d)) :: Γ
    have hd : Δ ⊢[PRAAx] d ≐ succ (pred d) := Prf.hyp0
    exact (col_eq f g h hd).eqTrans (lhs_row f g h hd).eqSymm

/-- Associativity: `(f * (g * h))(m) = ((f * g) * h)(m)`. -/
theorem conv_assoc (m y : PTm n) :
    Γ ⊢[PRAAx] conv f (cvF g h) m y ≐ conv (cvF f g) h m y := by
  have r : Γ ⊢[PRAAx] conv (cvF f g) h m y ≐
      ap2 (sumF (oB (aT f g h))) (succ m) (pairT (succ m) (pairT m y)) := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [shift_pairT]
    rw [shift_succ'']
    have hk : (lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (succ (Syn.shift m)) := by
      simpa only [shift_succ''] using (Prf.hyp0 : (lt (var 0) (Syn.shift (succ m)) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift (succ m)))
    exact rhs_row f g h hk
  have l : Γ ⊢[PRAAx] ap2 (sumF (pB (aT f g h))) (succ m) (pairT (succ m) (pairT m y)) ≐ conv f (cvF g h) m y := by
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    simp only [shift_pairT]
    rw [shift_succ'']
    exact col_row f g h _ _ _
  exact (r.eqTrans ((fubini (aT f g h) (succ m) (succ m) (pairT m y)).eqTrans l)).eqSymm

end Assoc

/-! ## Selberg's identity in divisor form -/

section SelbergDivisor

variable (w : PTm 2)

/-- A divisor term of `Λ_w * L_w` equals the one of `Λ_w * (Λ_w * 𝟏)`, for `m ≥ 1`. -/
theorem lamL_pt {d m y : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] inst2 (cvB (lamF w) (DwB w one)) d (pairT m y) ≐
      inst2 (cvB (lamF w) (cvF (lamF w) one)) d (pairT m y) := by
  refine (cv_at _ _ _ _ _).eqTrans (.eqTrans ?_ (cv_at _ _ _ _ _).eqSymm)
  rw [inst2_DwB, inst2_cvF, show inst2 (one : PTm 2) (quo m d) y = one by simp [inst2]]
  refine .orE (eq_or_ne (rem m d) zero) ?_ ?_
  · have hd : (dvd d m :: Γ) ⊢[PRAAx] dvd d m := Prf.hyp0
    have hq := pos_of_eq_mul hm.wk (eq_of_dvd' (pos_of_dvd hm.wk hd) hd)
    refine congrMul (.eqRefl _) (congrMul (.eqRefl _) ?_)
    exact ((mul_comm _ _).eqTrans (one_mul _)).eqTrans (lam_conv_one w hq).eqSymm
  · have hr : (neg (dvd d m) :: Γ) ⊢[PRAAx] neg (dvd d m) := Prf.hyp0
    have e0 : (neg (dvd d m) :: Γ) ⊢[PRAAx] dv d m ≐ zero := mul_eq_zero_of_right (eqb_of_ne hr)
    exact (zero_mul_l e0 _).eqTrans (zero_mul_l e0 _).eqSymm

/-- `(Λ_w * L_w)(m) = ((Λ_w * Λ_w) * 𝟏)(m)` for `m ≥ 1`. -/
theorem lam_conv_L {m y : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] conv (lamF w) (DwB w one) m y ≐ conv (cvF (lamF w) (lamF w)) one m y := by
  refine .eqTrans ?_ (conv_assoc (lamF w) (lamF w) one m y)
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT]
  exact lamL_pt w (shift_pos hm).wk

/-- Selberg's identity in divisor form: `L_w(m)² = (𝟏 * 𝒟_w Λ_w)(m) + (𝟏 * (Λ_w * Λ_w))(m)`, i.e.
`L_w(m)² = Σ_{d ∣ m} L_w(d) Λ_w(d) + Σ_{k ∣ m} (Λ_w * Λ_w)(k)` for `m ≥ 1`. -/
theorem selberg_divisor {m y : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] Lw w m y * Lw w m y ≐
      conv (DwB w (lamF w)) one m y + conv (cvF (lamF w) (lamF w)) one m y :=
  (selberg_leibniz w hm).eqTrans (congrAdd (.eqRefl _) (lam_conv_L w hm))

end SelbergDivisor

end LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionAssoc

export_ipra AnalyticNumberTheory.ConvolutionAssoc (conv_assoc cvF inst2_cvF multiples_upto quo_quo sg_pos)
