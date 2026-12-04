import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Contraction.BlockMass
import IPRADerivations.Core.Header
import IPRADerivations.Core.SumOrder

/-!
# The three case sums of the block deficit (`pnt_ipra_constructive_2026-11-14`, `con:deficit`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `contraction.tex`, proof of Lemma `con:deficit`.
On a block of divisors `D₁ < d ≤ D₂` with values `P = ψ(⌊x/d⌋)`, `Q = F⌊x/d⌋`, the deficit term is
`g = AQ ∸ D|P − Q|` (`a = A/D`, body `gzB`). Summing `PointDeficit` over the block:

* `case_lo_sum` ("`b_i < a/4` … `r(t) < a/2`; `a − |z| ≥ (a + z)/3`"): if `D|P − Q| ≤ AQ` and `2D(P ∸ Q) ≤ AQ`
  on the block, then `A ΣQ + D ΣP ≤ 3 Σg + D ΣQ`;
* `case_hi_sum` (the second half, `r > −a/2`): `A ΣQ + D ΣQ ≤ 3 Σg + D ΣP`;
* `case_mid_sum` (between the crossing samples, `|r| < a/2`): `A ΣQ ≤ 2 Σg`.

The block hypotheses are iPRA formulas `∀d < x + 1. D₁ < d → d ≤ D₂ → …` read at `d = var 0` with `allOpen`.
`sum_le_two` sums a pointwise inequality with two bodies on each side.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.BlockDeficit

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.SummatoryCompose (hRB)
open LeanProofs.IPRA.AnalyticNumberTheory.PointDeficit (dg def_lo def_hi def_mid)
open LeanProofs.IPRA.AnalyticNumberTheory.BlockSums (Y biB pzB fzB bi_at pz_at fz_at ind0 ind1)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Signum (sg)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Summing a two-body inequality -/

/-- `a₁ f₁ + a₂ f₂ ≤ c₁ g₁ + c₂ g₂` pointwise for `i < N` gives the same for the sums. -/
theorem sum_le_two (f1 f2 g1 g2 : PTm 2) (a1 a2 c1 c2 x N : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (Syn.shift a1 * inst2 f1 (var 0) (Syn.shift x) + Syn.shift a2 * inst2 f2 (var 0) (Syn.shift x))
        (Syn.shift c1 * inst2 g1 (var 0) (Syn.shift x) + Syn.shift c2 * inst2 g2 (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] le (a1 * ap2 (sumF f1) N x + a2 * ap2 (sumF f2) N x)
      (c1 * ap2 (sumF g1) N x + c2 * ap2 (sumF g2) N x) := by
  exact sum_weighted_pair_le f1 f2 g1 g2 a1 a2 c1 c2 x x x x N h

/-! ## The deficit body -/

abbrev AwB : PTm 2 := fstT (fstT (sndT (sndT (var 1))))
abbrev DwB : PTm 2 := sndT (fstT (sndT (sndT (var 1))))
/-- `AQ ∸ D|P − Q|` at `m`, read from the layout. -/
abbrev gzB : PTm 2 := monus (AwB * fzB) (DwB * absd pzB fzB)

theorem aw_at (m D₁ D₂ A Ds z : PTm n) : Γ ⊢[PRAAx] inst2 AwB m (BlockSums.Y D₁ D₂ (pairT A Ds) z) ≐ A := by
  rw [show inst2 AwB m (BlockSums.Y D₁ D₂ (pairT A Ds) z) = fstT (fstT (sndT (sndT (BlockSums.Y D₁ D₂ (pairT A Ds) z)))) by simp [inst2]]
  exact (congrFst (Prf.fstE (Prf.sndE (snd_pair _ _)))).eqTrans
    (fst_pair _ _)

theorem dw_at (m D₁ D₂ A Ds z : PTm n) : Γ ⊢[PRAAx] inst2 DwB m (BlockSums.Y D₁ D₂ (pairT A Ds) z) ≐ Ds := by
  rw [show inst2 DwB m (BlockSums.Y D₁ D₂ (pairT A Ds) z) = sndT (fstT (sndT (sndT (BlockSums.Y D₁ D₂ (pairT A Ds) z)))) by simp [inst2]]
  exact (congrSnd (Prf.fstE (Prf.sndE (snd_pair _ _)))).eqTrans
    (snd_pair _ _)

theorem gz_at (m D₁ D₂ A Ds K F : PTm n) :
    Γ ⊢[PRAAx] inst2 gzB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F)) ≐ dg A Ds (Psi wt m (pairT K F)) (F * m) := by
  have raw : inst2 gzB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F)) =
      monus (inst2 AwB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F)) * inst2 fzB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F)))
        (inst2 DwB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F)) *
          (monus (inst2 pzB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F))) (inst2 fzB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F))) +
            monus (inst2 fzB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F))) (inst2 pzB m (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K F))))) := by
    ipra_ind_simp [inst2, gzB, absd]
  rw [raw]
  have ep := pz_at (Γ := Γ) m D₁ D₂ (pairT A Ds) K F
  have ef := fz_at (Γ := Γ) m D₁ D₂ (pairT A Ds) K F
  exact congrMonus (congrMul (aw_at _ _ _ _ _ _) ef)
    (congrMul (dw_at _ _ _ _ _ _) (congrAdd (congrMonus ep ef) (congrMonus ef ep)))

/-! ## The indicator in the three positions -/

abbrev bv (d D₁ D₂ : PTm n) : PTm n := monus (monus one (monus d D₂)) (monus one (monus d D₁))

theorem bv_below {d D₁ D₂ : PTm n} (h12 : Γ ⊢[PRAAx] le D₁ D₂) (h : Γ ⊢[PRAAx] le d D₁) :
    Γ ⊢[PRAAx] bv d D₁ D₂ ≐ zero :=
  (congrMonus (ind1 (le_trans h h12)) (ind1 h)).eqTrans (monus_self _)

theorem bv_above {d D₁ D₂ : PTm n} (h12 : Γ ⊢[PRAAx] le D₁ D₂) (h : Γ ⊢[PRAAx] lt D₂ d) :
    Γ ⊢[PRAAx] bv d D₁ D₂ ≐ zero :=
  (congrMonus (ind0 h) (ind0 (lt_of_le_of_lt h12 h))).eqTrans (zero_monus _)

theorem bv_in {d D₁ D₂ : PTm n} (h1 : Γ ⊢[PRAAx] lt D₁ d) (h2 : Γ ⊢[PRAAx] le d D₂) :
    Γ ⊢[PRAAx] bv d D₁ D₂ ≐ one :=
  (congrMonus (ind1 h2) (ind0 h1)).eqTrans (monus_zero _)

/-- The block weight `[d ≥ 1][D₁ < d ≤ D₂]`. -/
abbrev tw (d D₁ D₂ : PTm n) : PTm n := sg d * bv d D₁ D₂

theorem tw_in {d D₁ D₂ : PTm n} (h₁ : Γ ⊢[PRAAx] lt D₁ d) (h₂ : Γ ⊢[PRAAx] le d D₂) :
    Γ ⊢[PRAAx] tw d D₁ D₂ ≐ one :=
  (mul_eq_of_left_one (Common.sg_of_one_le (le_trans (Order.succ_le_succ (zero_le _)) h₁))).eqTrans
    (bv_in h₁ h₂)

theorem term_at (h : PTm 2) (d X D₁ D₂ w z : PTm n) :
    Γ ⊢[PRAAx] inst2 (hRB h biB) d (pairT X (BlockSums.Y D₁ D₂ w z)) ≐ tw d D₁ D₂ * inst2 h (quo X d) (BlockSums.Y D₁ D₂ w z) :=
  (hRB_at _ _ _ _ _).eqTrans (congrMul (congrMul (.eqRefl _) (bi_at _ _ _ _ _)) (.eqRefl _))

/-- Outside the block the weight vanishes; inside it is one and `d ≥ 1`. -/
theorem tw_cases {d D₁ D₂ : PTm n} (h12 : Γ ⊢[PRAAx] le D₁ D₂) (φ : Fm PTm n)
    (h0 : ((tw d D₁ D₂ ≐ zero) :: Γ) ⊢[PRAAx] φ)
    (h1 : ((tw d D₁ D₂ ≐ one) :: (le d D₂) :: (lt D₁ d) :: Γ) ⊢[PRAAx] φ) : Γ ⊢[PRAAx] φ := by
  refine .orE (lt_or_le D₁ d) ?_ ?_
  · refine .orE (lt_or_le D₂ d) ?_ ?_
    · exact .impE (Prf.impI h0).wk.wk (mul_eq_zero_of_right (bv_above h12.wk.wk Prf.hyp0))
    · exact .impE (.impI h1) (tw_in Prf.hyp1 Prf.hyp0)
  · exact .impE (Prf.impI h0).wk (mul_eq_zero_of_right (bv_below h12.wk Prf.hyp0))

/-! ## The case sums -/

section Cases

variable {x D₁ D₂ A Ds K L : PTm n}

/-- The block value `ψ(⌊x/d⌋)` at `d = var 0`, shifted. -/
abbrev Pm (x K L : PTm n) : PTm (n + 1) :=
  Psi wt (quo (Syn.shift x) (var 0)) (pairT (Syn.shift K) (fact (Syn.shift L)))
/-- The block value `F⌊x/d⌋` at `d = var 0`, shifted. -/
abbrev Qm (x L : PTm n) : PTm (n + 1) := fact (Syn.shift L) * quo (Syn.shift x) (var 0)

/-- The stage bound `D|P − Q| ≤ AQ` at `d = var 0`. -/
abbrev stg (x A Ds K L : PTm n) : Fm PTm (n + 1) :=
  le (Syn.shift Ds * absd (Pm x K L) (Qm x L)) (Syn.shift A * Qm x L)

/-- `∀d < x + 1. D₁ < d → d ≤ D₂ → φ(d)`. -/
abbrev OnBlock (x D₁ D₂ : PTm n) (φ : Fm PTm (n + 1)) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift (succ x)) ⟶ (lt (Syn.shift D₁) (var 0) ⟶ (le (var 0) (Syn.shift D₂) ⟶ φ)))

abbrev Ctx (x : PTm n) (Γ : List (Fm PTm n)) : List (Fm PTm (n + 1)) :=
  lt (var 0) (Syn.shift (succ x)) :: Γ.map Fm.shift

theorem on_block {φ : Fm PTm (n + 1)} (hb : Γ ⊢[PRAAx] OnBlock x D₁ D₂ φ) {ψ : Fm PTm (n + 1)} :
    (ψ :: le (var 0) (Syn.shift D₂) :: lt (Syn.shift D₁) (var 0) :: Ctx x Γ) ⊢[PRAAx] φ :=
  Prf.impE (Prf.impE (Prf.impE hb.allOpen.wk.wk.wk.wk (.hyp (by simp))) (.hyp (by simp))) (.hyp (by simp))

abbrev Ys (x D₁ D₂ A Ds K L : PTm n) : PTm (n + 1) :=
  pairT (Syn.shift x) (BlockSums.Y (Syn.shift D₁) (Syn.shift D₂) (pairT (Syn.shift A) (Syn.shift Ds))
    (pairT (Syn.shift K) (fact (Syn.shift L))))

theorem term_f {Δ : List (Fm PTm (n + 1))} :
    Δ ⊢[PRAAx] inst2 (hRB fzB biB) (var 0) (pairT (Syn.shift x) (pairT (Syn.shift D₁) (pairT (Syn.shift D₂) (pairT (pairT (Syn.shift A) (Syn.shift Ds)) (pairT (Syn.shift K) (fact (Syn.shift L))))))) ≐
      tw (var 0) (Syn.shift D₁) (Syn.shift D₂) * Qm x L :=
  (term_at _ _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) (fz_at _ _ _ _ _ _))

theorem term_p {Δ : List (Fm PTm (n + 1))} :
    Δ ⊢[PRAAx] inst2 (hRB pzB biB) (var 0) (pairT (Syn.shift x) (pairT (Syn.shift D₁) (pairT (Syn.shift D₂) (pairT (pairT (Syn.shift A) (Syn.shift Ds)) (pairT (Syn.shift K) (fact (Syn.shift L))))))) ≐
      tw (var 0) (Syn.shift D₁) (Syn.shift D₂) * Pm x K L :=
  (term_at _ _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) (pz_at _ _ _ _ _ _))

theorem term_g {Δ : List (Fm PTm (n + 1))} :
    Δ ⊢[PRAAx] inst2 (hRB gzB biB) (var 0) (pairT (Syn.shift x) (pairT (Syn.shift D₁) (pairT (Syn.shift D₂) (pairT (pairT (Syn.shift A) (Syn.shift Ds)) (pairT (Syn.shift K) (fact (Syn.shift L))))))) ≐
      tw (var 0) (Syn.shift D₁) (Syn.shift D₂) * dg (Syn.shift A) (Syn.shift Ds) (Pm x K L) (Qm x L) :=
  (term_at _ _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) (gz_at _ _ _ _ _ _ _))

abbrev Bs' (h : PTm 2) (x D₁ D₂ A Ds K L : PTm n) : PTm n :=
  ap2 (sumF (hRB h biB)) (succ x) (pairT x (BlockSums.Y D₁ D₂ (pairT A Ds) (pairT K (fact L))))

abbrev TW (D₁ D₂ : PTm n) : PTm (n + 1) := tw (var 0) (Syn.shift D₁) (Syn.shift D₂)

local notation "W" => TW D₁ D₂
local notation "P" => Pm x K L
local notation "Q" => Qm x L
local notation "G" => dg (Syn.shift A) (Syn.shift Ds) P Q

/-- Extend a pointwise inequality from the block by multiplying both sides by its indicator. -/
private theorem masked_le {φ : Fm PTm (n + 1)} {a b : PTm (n + 1)}
    (h12 : Γ ⊢[PRAAx] le D₁ D₂) (hb : Γ ⊢[PRAAx] OnBlock x D₁ D₂ φ)
    (bound : ∀ {Δ : List (Fm PTm (n + 1))}, (Δ ⊢[PRAAx] φ) → (Δ ⊢[PRAAx] le a b)) :
    Ctx x Γ ⊢[PRAAx] le (W * a) (W * b) :=
  tw_cases (Order.shift_le h12).wk _
    (Common.le_of_eq_zero (mul_eq_zero_of_left Prf.hyp0))
    (le_scale _ (bound (on_block hb (ψ := W ≐ one))))

private theorem case_side_sum (lB rB : PTm 2) {lhs rhs : PTm (n + 1)}
    (left : Ctx x Γ ⊢[PRAAx] inst2 (hRB lB biB) (var 0) (Ys x D₁ D₂ A Ds K L) ≐ W * lhs)
    (right : Ctx x Γ ⊢[PRAAx] inst2 (hRB rB biB) (var 0) (Ys x D₁ D₂ A Ds K L) ≐ W * rhs)
    (h : Ctx x Γ ⊢[PRAAx] le (W * (Syn.shift A * Q + Syn.shift Ds * lhs))
      (W * (num 3 * G + Syn.shift Ds * rhs))) :
    Γ ⊢[PRAAx] le (A * Bs' fzB x D₁ D₂ A Ds K L + Ds * Bs' lB x D₁ D₂ A Ds K L)
      (num 3 * Bs' gzB x D₁ D₂ A Ds K L + Ds * Bs' rB x D₁ D₂ A Ds K L) := by
  refine sum_le_two _ _ _ _ _ _ _ _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT, shift_fact', show Syn.shift (num 3 : PTm n) = num 3 by simp [Syn.shift, PTm.subst_num]]
  refine le_congr (.eqTrans ?_ (congrAdd (congrMul (.eqRefl _) term_f.eqSymm) (congrMul (.eqRefl _) left.eqSymm)))
    (.eqTrans ?_ (congrAdd (congrMul (.eqRefl _) term_g.eqSymm) (congrMul (.eqRefl _) right.eqSymm))) h
  all_goals ipra_ring

/-- Case 1: `A ΣQ + D ΣP ≤ 3 Σg + D ΣQ` on a block where `r ≤ a/2`. -/
theorem case_lo_sum (h12 : Γ ⊢[PRAAx] le D₁ D₂)
    (hb : Γ ⊢[PRAAx] OnBlock x D₁ D₂ (stg x A Ds K L ⋏
      le (two * (Syn.shift Ds * monus (Pm x K L) (Qm x L))) (Syn.shift A * Qm x L))) :
    Γ ⊢[PRAAx] le (A * Bs' fzB x D₁ D₂ A Ds K L + Ds * Bs' pzB x D₁ D₂ A Ds K L)
      (num 3 * Bs' gzB x D₁ D₂ A Ds K L + Ds * Bs' fzB x D₁ D₂ A Ds K L) :=
  case_side_sum pzB fzB term_p term_f (masked_le h12 hb (fun h => def_lo h.andE₁ h.andE₂))

/-- Case 2: `A ΣQ + D ΣQ ≤ 3 Σg + D ΣP` on a block where `r ≥ −a/2`. -/
theorem case_hi_sum (h12 : Γ ⊢[PRAAx] le D₁ D₂)
    (hb : Γ ⊢[PRAAx] OnBlock x D₁ D₂ (stg x A Ds K L ⋏
      le (two * (Syn.shift Ds * monus (Qm x L) (Pm x K L))) (Syn.shift A * Qm x L))) :
    Γ ⊢[PRAAx] le (A * Bs' fzB x D₁ D₂ A Ds K L + Ds * Bs' fzB x D₁ D₂ A Ds K L)
      (num 3 * Bs' gzB x D₁ D₂ A Ds K L + Ds * Bs' pzB x D₁ D₂ A Ds K L) :=
  case_side_sum fzB pzB term_f term_p (masked_le h12 hb (fun h => def_hi h.andE₁ h.andE₂))

/-- Case 3: `A ΣQ ≤ 2 Σg` on a block where `|r| ≤ a/2`. -/
theorem case_mid_sum (h12 : Γ ⊢[PRAAx] le D₁ D₂)
    (hb : Γ ⊢[PRAAx] OnBlock x D₁ D₂ (le (two * (Syn.shift Ds * absd (Pm x K L) (Qm x L))) (Syn.shift A * Qm x L))) :
    Γ ⊢[PRAAx] le (A * Bs' fzB x D₁ D₂ A Ds K L) (two * Bs' gzB x D₁ D₂ A Ds K L) := by
  refine sum_le_lin1 _ _ _ _ _ _ _ (.allI (.impI ?_))
  simp only [shift_pairT, shift_fact', show Syn.shift (two : PTm n) = two by simp [Syn.shift]]
  refine le_congr (.eqTrans ?_ (congrMul (.eqRefl _) term_f.eqSymm))
    (.eqTrans ?_ (congrMul (.eqRefl _) term_g.eqSymm)) (masked_le h12 hb def_mid)
  all_goals ipra_ring

end Cases

end LeanProofs.IPRA.AnalyticNumberTheory.BlockDeficit

export_ipra AnalyticNumberTheory.BlockDeficit (Bs' OnBlock bv_in gzB gz_at stg)
