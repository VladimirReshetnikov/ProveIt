import IPRADerivations.AnalyticNumberTheory.GRH.AbelBound
import IPRADerivations.AnalyticNumberTheory.GRH.CharPartialSums
import IPRADerivations.AnalyticNumberTheory.GRH.RootWeight
import IPRADerivations.AnalyticNumberTheory.GRH.EvaluatorTable
import IPRADerivations.AnalyticNumberTheory.GRH.RealCharClosure

/-!
# GRH in iPRA, step 67: the tail of a weighted character series

The evaluator chapter of the translation report (`chapters/disks.tex`, `dsk:group-evaluator`) bounds the
truncation error of a weighted character series by partial summation: for a nonprincipal character the tail
from `N` on is at most `q N^(−u)` ("either tail is at most `q N^(−u)`"). This module derives the finite,
rational-weight form of that statement from Abel's inequality (`GRH/AbelBound.abel_bound`, step 65) and the window
bound for real characters (`GRH/CharPartialSums.char_window_le`, step 66), with the evaluator weights
`⌊2^k n^(−a/b)⌋` of `GRH/RootWeight` (step 62).

**Packing.** `abel_bound` reads all three of its bodies at one parameter `y`. A window starting at `s` uses the
parameter `⟨⟨s, ⟨q, t⟩⟩, ⟨s, z⟩⟩`: the coefficient bodies are `rccFstB (offB (perB χ±))` (`RealCharClosure.rccFstB`,
the window body of step 66 read at the first component: `χ±((s + i) mod q, t)`, `etl_a_at`) and the weight body is
`rccSndB (offB G)` (`RealCharClosure.rccSndB` of the `Core/SumSplit` tail: `G(s + i, z)`, `etl_g_at`). The summand
`tailB χ G = AbelParts.agB (rccFstB (offB (perB χ))) (rccSndB (offB G))` therefore reads
`χ((s + i) mod q, t) · G(s + i, z)` (`tailB_at`); no new body is introduced for the coefficients or the weights.

**Results** (in the order 2, 1, 3, 4 of the targets).

* Target 2, `rwG` (the weight as a body, variable `0 = n`, variable `1 = ⟨k, ⟨a, b⟩⟩`): `rwG_at`
   `rwG(n, ⟨k, ⟨a, b⟩⟩) = rootWeight k a b n`, and `rwG_anti`: `∀ n, rwG(n + 1, z) ≤ rwG(n, z)` (from `rw_anti`).
* Target 1, `window_tail`: for a mean-zero real character modulo `q ≥ 1` (hypotheses `hq`, `hb`, `hm` of `char_window_le`)
   and a weight body `G` antitone in its first argument (`hG`),
   `|Σ_{i≤L} χ⁺((s + i) mod q, t) G(s + i, z) − Σ_{i≤L} χ⁻((s + i) mod q, t) G(s + i, z)| ≤ 2q · G(s, z)`.
   This is `abel_bound` with `K = 2q`: the partial-sum hypothesis is `char_window_le` at `x = n + 1` (shifted into
   the binder, `etl_shift_bound`, `etl_shift_sums`), the antitonicity is `hG` at `s + n` (`RealCharClosure.rcc_allE1`).
* Target 3, `quad_tail`: for the quadratic character modulo an odd prime `p` and the weights `rwG`,
   `|Σ_{i≤L} χ(s + i) ⌊2^k (s + i)^(−a/b)⌋| ≤ 2p ⌊2^k s^(−a/b)⌋` (signed, as `absd` of the two parts); `quad_tail_at`
   reads the summand.
* Target 4, `quad_series_cauchy`: the truncations of the weighted quadratic series of the evaluator table
   (`EvaluatorTable.tabSerB rwG quadP`, `… quadM`; summand `[gcd(n+1, p) = 1] W(n+1) χ((n+1) mod p)`) at `N ≤ M`
   differ by at most `2p ⌊2^k (N+1)^(−a/b)⌋`: `|(S⁺(M) + S⁻(N)) − (S⁻(M) + S⁺(N))| ≤ 2p · rootWeight k a b (N + 1)`.
   The tail `Σ_{N ≤ n < M}` is cut off by `sum_split`, its summand loses the unit factor (`quadP` already contains
   it, `etl_quadP_unit`) and is re-indexed `(N + i) + 1 = (N + 1) + i` (`etl_ser_tail_pt`), so target 3 at
   `s = N + 1` applies (an empty tail is `0`). `quad_eval_cauchy` states the same through the evaluations
   `evP`, `evM` of the table (`tab_eval_pos`, `tab_eval_neg`).
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_le le_absd_l le_absd_r)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-! ## Target 2: the weights as a body -/

/-- The evaluator weight `⌊2^k n^(−a/b)⌋` as a body: variable `0 = n`, variable `1 = ⟨k, ⟨a, b⟩⟩`. -/
def rwG : PTm 2 := rootWeight (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem inst2_rwG (n w : PTm d) :
    inst2 rwG n w = rootWeight (fstT w) (fstT (sndT w)) (sndT (sndT w)) n := by
  first
  | (simp only [inst2, rwG, subst_rootWeight, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; done)
  | (simp [inst2, rwG]; done)
  | (simp only [inst2, rwG, subst_rootWeight, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]; rfl)

/-- `rootWeight` respects equations in all four arguments. -/
theorem etl_rw_congr {K K' a a' b b' n n' : PTm d} (hK : Γ ⊢[PRAAx] K ≐ K') (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') (hn : Γ ⊢[PRAAx] n ≐ n') :
    Γ ⊢[PRAAx] rootWeight K a b n ≐ rootWeight K' a' b' n' := by
  show Γ ⊢[PRAAx] ap2 (sumF rwB) (pw two K) (rwPack b (pw n a) (pw two (K * b))) ≐
    ap2 (sumF rwB) (pw two K') (rwPack b' (pw n' a') (pw two (K' * b')))
  exact congrAp2 (sumF rwB) (congrAp2 powF hK (.eqRefl two))
    (Common.congrPairT hb (Common.congrPairT (congrAp2 powF ha hn)
      (congrAp2 powF (congrMul hK hb) (.eqRefl two))))

/-- **Target 2**, the reading: `rwG(n, ⟨k, ⟨a, b⟩⟩) = ⌊2^k n^(−a/b)⌋`. -/
theorem rwG_at (K a b n : PTm d) :
    Γ ⊢[PRAAx] inst2 rwG n (pairT K (pairT a b)) ≐ rootWeight K a b n := by
  rw [inst2_rwG]
  have hK : Γ ⊢[PRAAx] fstT (pairT K (pairT a b)) ≐ K := fst_pair _ _
  have ha : Γ ⊢[PRAAx] fstT (sndT (pairT K (pairT a b))) ≐ a :=
    (congrFst (snd_pair K (pairT a b))).eqTrans (fst_pair a b)
  have hb : Γ ⊢[PRAAx] sndT (sndT (pairT K (pairT a b))) ≐ b :=
    (congrSnd (snd_pair K (pairT a b))).eqTrans (snd_pair a b)
  exact etl_rw_congr hK ha hb (.eqRefl n)

/-- **Target 2**, the antitonicity in the shape of `window_tail`: `∀ n, rwG(n + 1, z) ≤ rwG(n, z)`. -/
theorem rwG_anti (z : PTm d) :
    Γ ⊢[PRAAx] Fm.all (le (inst2 rwG (succ (var 0)) (Syn.shift z)) (inst2 rwG (var 0) (Syn.shift z))) := by
  refine .allI ?_
  simp only [inst2_rwG]
  exact rw_anti _ _ _ (le_succ_self (var 0))

/-! ## Readings of the packed window -/

/-- The summand of a weighted window, `χ((s + i) mod q, t) · G(s + i, z)`: variable `0 = i`, variable
`1 = ⟨⟨s, ⟨q, t⟩⟩, ⟨s, z⟩⟩`. -/
abbrev tailB (χ G : PTm 2) : PTm 2 := AbelParts.agB (rccFstB (offB (perB χ))) (rccSndB (offB G))

theorem etl_inst2_tailB (χ G : PTm 2) (i w : PTm d) :
    inst2 (tailB χ G) i w = inst2 (rccFstB (offB (perB χ))) i w * inst2 (rccSndB (offB G)) i w := by
  first
  | exact AbelParts.inst2_agB _ _ i w
  | (simp [inst2]; done)

/-- The coefficient: `rccFstB (offB (perB χ)) (i, ⟨⟨s, ⟨q, t⟩⟩, B⟩) = χ((s + i) mod q, t)`. -/
theorem etl_a_at (χ : PTm 2) (i s q t B : PTm d) :
    Γ ⊢[PRAAx] inst2 (rccFstB (offB (perB χ))) i (pairT (pairT s (pairT q t)) B) ≐ inst2 χ (rem (s + i) q) t := by
  rw [inst2_rccFstB]
  exact (congrInst2 (offB (perB χ)) (.eqRefl i) (fst_pair (pairT s (pairT q t)) B)).eqTrans
    (offPer_at χ i s q t)

/-- The weight: `rccSndB (offB G) (i, ⟨A, ⟨s, z⟩⟩) = G(s + i, z)`. -/
theorem etl_g_at (G : PTm 2) (i A s z : PTm d) :
    Γ ⊢[PRAAx] inst2 (rccSndB (offB G)) i (pairT A (pairT s z)) ≐ inst2 G (s + i) z := by
  rw [inst2_rccSndB]
  have e1 : Γ ⊢[PRAAx] inst2 (offB G) i (sndT (pairT A (pairT s z))) ≐ inst2 (offB G) i (pairT s z) :=
    congrInst2 (offB G) (.eqRefl i) (snd_pair A (pairT s z))
  have e2 : Γ ⊢[PRAAx] inst2 (offB G) i (pairT s z) ≐ inst2 G (s + i) z := by
    rw [inst2_offB]
    exact congrInst2 G (congrAdd (fst_pair s z) (.eqRefl i)) (snd_pair s z)
  exact e1.eqTrans e2

/-- The summand: `tailB χ G (i, ⟨⟨s, ⟨q, t⟩⟩, ⟨s, z⟩⟩) = χ((s + i) mod q, t) · G(s + i, z)`. -/
theorem tailB_at (χ G : PTm 2) (i s q t z : PTm d) :
    Γ ⊢[PRAAx] inst2 (tailB χ G) i (pairT (pairT s (pairT q t)) (pairT s z)) ≐
      inst2 χ (rem (s + i) q) t * inst2 G (s + i) z := by
  rw [etl_inst2_tailB]
  exact congrMul (etl_a_at χ i s q t (pairT s z)) (etl_g_at G i (pairT s (pairT q t)) s z)

/-- The coefficient sums are the window sums of step 66. -/
theorem etl_sumA (χ : PTm 2) (N s q t B : PTm d) :
    Γ ⊢[PRAAx] ap2 (sumF (rccFstB (offB (perB χ)))) N (pairT (pairT s (pairT q t)) B) ≐
      ap2 (sumF (offB (perB χ))) N (pairT s (pairT q t)) := by
  refine sum_congr_bounded _ _ _ _ N (.allI (.impI ?_))
  simp only [shift_pairT]
  rw [inst2_rccFstB]
  exact congrInst2 (offB (perB χ)) (.eqRefl _) (fst_pair _ _)

/-! ## Shifting the hypotheses into a binder -/

theorem etl_sh_two_mul (q : PTm d) : Syn.shift (two * q : PTm d) = two * Syn.shift q := by
  first
  | (simp only [Syn.shift, PTm.subst_mul, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]; done)
  | (simp [Syn.shift]; done)

/-- The bound hypothesis of a real character, shifted under one binder. -/
theorem etl_shift_bound (χp χm : PTm 2) {q t : PTm d}
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (Syn.shift q)) ⟶
      le (inst2 χp (var 0) (Syn.shift (Syn.shift t)) + inst2 χm (var 0) (Syn.shift (Syn.shift t)))
        (succ zero)) := by
  have a := hb.shift
  first
  | (simp only [Fm.shift, Fm.subst_all, Fm.subst_imp, subst_le, subst_lt, subst_inst2, PTm.subst_add,
      PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.up_zero,
      subst_up_shift_pal] at a
     exact a)
  | (simpa [Fm.shift, Syn.shift] using a)
  | (simp [Fm.shift, subst_up_shift_pal] at a
     exact a)

/-- The mean-zero hypothesis, shifted under one binder. -/
theorem etl_shift_sums (χp χm : PTm 2) {q t : PTm d} (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) :
    Γ.map Fm.shift ⊢[PRAAx] ap2 (sumF χp) (Syn.shift q) (Syn.shift t) ≐ ap2 (sumF χm) (Syn.shift q) (Syn.shift t) := by
  have s0 := Order.shift_eq hm
  first
  | (simpa only [cps_sh_ap2] using s0)
  | (rw [cps_sh_ap2, cps_sh_ap2] at s0; exact s0)
  | (simpa [Syn.shift] using s0)

/-- An antitone weight, opened at a term `x` of the shifted context: `G(x + 1, z) ≤ G(x, z)`. -/
theorem etl_anti_at (G : PTm 2) {z : PTm d}
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (x : PTm (d + 1)) :
    Γ.map Fm.shift ⊢[PRAAx] le (inst2 G (succ x) (Syn.shift z)) (inst2 G x (Syn.shift z)) := by
  have h := rcc_allE1 hG x
  first
  | (simpa only [subst_le, subst_inst2, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift] using h)
  | (simpa using h)

/-! ## Target 1: the window tail -/

/-- **Target 1**: for a mean-zero real character modulo `q ≥ 1` and a weight body `G` antitone in its first
argument, every weighted window is bounded by `2q` times its first weight:
`|Σ_{i≤L} χ⁺((s + i) mod q, t) G(s + i, z) − Σ_{i≤L} χ⁻((s + i) mod q, t) G(s + i, z)| ≤ 2q · G(s, z)`
(summands read by `tailB_at`). -/
theorem window_tail (χp χm G : PTm 2) {q t z : PTm d} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (hG : Γ ⊢[PRAAx] Fm.all (le (inst2 G (succ (var 0)) (Syn.shift z)) (inst2 G (var 0) (Syn.shift z))))
    (s L : PTm d) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (tailB χp G)) (succ L) (pairT (pairT s (pairT q t)) (pairT s z)))
      (ap2 (sumF (tailB χm G)) (succ L) (pairT (pairT s (pairT q t)) (pairT s z)))) (two * q * inst2 G s z) := by
  have hq' : Γ.map Fm.shift ⊢[PRAAx] Syn.shift q ≐ succ (pred (Syn.shift q)) := Common.pos_shift hq
  have hb' := etl_shift_bound χp χm hb
  have hm' := etl_shift_sums χp χm hm
  -- the weights decrease along the window
  have hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ L)) ⟶
      le (inst2 (rccSndB (offB G)) (succ (var 0)) (Syn.shift (pairT (pairT s (pairT q t)) (pairT s z))))
        (inst2 (rccSndB (offB G)) (var 0) (Syn.shift (pairT (pairT s (pairT q t)) (pairT s z))))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT]
    let Δ : List (Fm PTm (d + 1)) := lt (var 0) (Syn.shift (succ L)) :: Γ.map Fm.shift
    have a : Γ.map Fm.shift ⊢[PRAAx] le (inst2 G (succ (Syn.shift s + var 0)) (Syn.shift z))
        (inst2 G (Syn.shift s + var 0) (Syn.shift z)) :=
      etl_anti_at G hG (Syn.shift s + var 0)
    have e1 : Δ ⊢[PRAAx] inst2 (rccSndB (offB G)) (succ (var 0))
        (pairT (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) (pairT (Syn.shift s) (Syn.shift z))) ≐
        inst2 G (succ (Syn.shift s + var 0)) (Syn.shift z) :=
      (etl_g_at G (succ (var 0)) (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) (Syn.shift s)
        (Syn.shift z)).eqTrans (congrInst2 G (add_succ (Syn.shift s) (var 0)) (.eqRefl _))
    have e2 : Δ ⊢[PRAAx] inst2 (rccSndB (offB G)) (var 0)
        (pairT (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) (pairT (Syn.shift s) (Syn.shift z))) ≐
        inst2 G (Syn.shift s + var 0) (Syn.shift z) :=
      etl_g_at G (var 0) (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) (Syn.shift s) (Syn.shift z)
    exact le_congr e1.eqSymm e2.eqSymm a.wk
  -- the partial sums are windows of step 66
  have hK : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ L)) ⟶
      le (absd (ap2 (sumF (rccFstB (offB (perB χp)))) (succ (var 0))
          (Syn.shift (pairT (pairT s (pairT q t)) (pairT s z))))
        (ap2 (sumF (rccFstB (offB (perB χm)))) (succ (var 0))
          (Syn.shift (pairT (pairT s (pairT q t)) (pairT s z)))))
        (Syn.shift (two * q))) := by
    refine .allI (.impI ?_)
    simp only [shift_pairT]
    rw [etl_sh_two_mul]
    let Δ : List (Fm PTm (d + 1)) := lt (var 0) (Syn.shift (succ L)) :: Γ.map Fm.shift
    have w : Δ ⊢[PRAAx] le
        (absd (ap2 (sumF (offB (perB χp))) (succ (var 0)) (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))))
          (ap2 (sumF (offB (perB χm))) (succ (var 0)) (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t)))))
        (two * Syn.shift q) :=
      char_window_le χp χm hq'.wk hb'.wk hm'.wk (Syn.shift s) (succ (var 0))
    have eP : Δ ⊢[PRAAx] ap2 (sumF (rccFstB (offB (perB χp)))) (succ (var 0))
        (pairT (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) (pairT (Syn.shift s) (Syn.shift z))) ≐
        ap2 (sumF (offB (perB χp))) (succ (var 0)) (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) :=
      etl_sumA χp (succ (var 0)) (Syn.shift s) (Syn.shift q) (Syn.shift t) (pairT (Syn.shift s) (Syn.shift z))
    have eM : Δ ⊢[PRAAx] ap2 (sumF (rccFstB (offB (perB χm)))) (succ (var 0))
        (pairT (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) (pairT (Syn.shift s) (Syn.shift z))) ≐
        ap2 (sumF (offB (perB χm))) (succ (var 0)) (pairT (Syn.shift s) (pairT (Syn.shift q) (Syn.shift t))) :=
      etl_sumA χm (succ (var 0)) (Syn.shift s) (Syn.shift q) (Syn.shift t) (pairT (Syn.shift s) (Syn.shift z))
    exact le_congr (cps_absd_congr eP eM).eqSymm (.eqRefl _) w
  -- Abel's inequality with `K = 2q`, and the first weight
  have main := abel_bound (rccFstB (offB (perB χp))) (rccFstB (offB (perB χm))) (rccSndB (offB G)) L
    (pairT (pairT s (pairT q t)) (pairT s z)) (two * q) hg hK
  have e0 : Γ ⊢[PRAAx] inst2 (rccSndB (offB G)) zero (pairT (pairT s (pairT q t)) (pairT s z)) ≐ inst2 G s z :=
    (etl_g_at G zero (pairT s (pairT q t)) s z).eqTrans (congrInst2 G (add_zero s) (.eqRefl z))
  exact le_congr (.eqRefl _) (congrMul (.eqRefl (two * q)) e0) main

/-! ## Target 3: the quadratic character with the evaluator weights -/

/-- The summand of the quadratic window: `χp((s + i) mod p, p) · ⌊2^k (s + i)^(−a/b)⌋`. -/
theorem quad_tail_at (χ : PTm 2) (i s p K a b : PTm d) :
    Γ ⊢[PRAAx] inst2 (tailB χ rwG) i (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b)))) ≐
      inst2 χ (rem (s + i) p) p * rootWeight K a b (s + i) :=
  (tailB_at χ rwG i s p p (pairT K (pairT a b))).eqTrans (congrMul (.eqRefl _) (rwG_at K a b (s + i)))

/-- **Target 3**: for the quadratic character modulo an odd prime `p` and the weights `w_n = ⌊2^k n^(−a/b)⌋`,
`|Σ_{i≤L} χ(s + i) w_{s+i}| ≤ 2p · w_s`, as the distance of the two parts. -/
theorem quad_tail {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b s L : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tailB quadP rwG)) (succ L) (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b)))))
        (ap2 (sumF (tailB quadM rwG)) (succ L) (pairT (pairT s (pairT p p)) (pairT s (pairT K (pairT a b))))))
      (two * p * rootWeight K a b s) := by
  have h := window_tail quadP quadM rwG (prime_eq_succ_pred hp) (quad_bound p) (quad_orth hp hodd)
    (rwG_anti (pairT K (pairT a b))) s L
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (rwG_at K a b s)) h

/-! ## Target 4: the evaluator form -/

theorem etl_ring_uwx (u W X : PTm d) : Γ ⊢[PRAAx] (u * W) * X ≐ W * (u * X) := by ipra_ring

theorem etl_ring_a (A T B : PTm d) : Γ ⊢[PRAAx] (A + T) + B ≐ T + (A + B) := by ipra_ring

theorem etl_ring_b (B T A : PTm d) : Γ ⊢[PRAAx] (B + T) + A ≐ T + (A + B) := by ipra_ring

theorem etl_ring_c (B X c : PTm d) : Γ ⊢[PRAAx] (B + X) + c ≐ (B + c) + X := by ipra_ring

/-- `quadP` carries its unit factor: `χp(n mod p) = [gcd(n, p) = 1] · χp(n mod p)` (`p ≥ 1`). -/
theorem etl_quadP_unit (n p : PTm d) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 quadP (rem n p) p ≐ eqb (gcd n p) (succ zero) * inst2 quadP (rem n p) p := by
  have e : Γ ⊢[PRAAx] inst2 quadP (rem n p) p ≐ eqb (gcd (rem n p) p) (succ zero) * rb p (rem n p) := by
    first
    | (rw [inst2_quadP]; exact .eqRefl _)
    | (rw [inst2_quadP])
  have g : Γ ⊢[PRAAx] eqb (gcd (rem n p) p) (succ zero) ≐ eqb (gcd n p) (succ zero) :=
    Common.congrEqb (Multiplicative.gcd_rem hp1 n) (.eqRefl _)
  exact e.eqTrans ((et_bit_idem (gcd (rem n p) p) (succ zero) (rb p (rem n p))).eqTrans (congrMul g e.eqSymm))

/-- `quadM` carries its unit factor: `χm(n mod p) = [gcd(n, p) = 1] · χm(n mod p)` (`p ≥ 1`). -/
theorem etl_quadM_unit (n p : PTm d) (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] inst2 quadM (rem n p) p ≐ eqb (gcd n p) (succ zero) * inst2 quadM (rem n p) p := by
  have e : Γ ⊢[PRAAx] inst2 quadM (rem n p) p ≐
      eqb (gcd (rem n p) p) (succ zero) * monus (succ zero) (rb p (rem n p)) := by
    first
    | (rw [inst2_quadM]; exact .eqRefl _)
    | (rw [inst2_quadM])
  have g : Γ ⊢[PRAAx] eqb (gcd (rem n p) p) (succ zero) ≐ eqb (gcd n p) (succ zero) :=
    Common.congrEqb (Multiplicative.gcd_rem hp1 n) (.eqRefl _)
  exact e.eqTrans ((et_bit_idem (gcd (rem n p) p) (succ zero) (monus (succ zero) (rb p (rem n p)))).eqTrans
    (congrMul g e.eqSymm))

/-- One term of the series tail is one term of the window at `s = N + 1`: for a character carrying its unit
factor at `(N + i) + 1`, `tabSerB W χ (N + i) = χ(((N + 1) + i) mod p, p) · W((N + 1) + i, y)`. -/
theorem etl_ser_tail_pt (χ W : PTm 2) (i N p y : PTm d)
    (hu : Γ ⊢[PRAAx] inst2 χ (rem (succ (N + i)) p) p ≐
      eqb (gcd (succ (N + i)) p) (succ zero) * inst2 χ (rem (succ (N + i)) p) p) :
    Γ ⊢[PRAAx] inst2 (offB (tabSerB W χ)) i (pairT N (pairT p (pairT y p))) ≐
      inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) y)) := by
  have l1 : Γ ⊢[PRAAx] inst2 (offB (tabSerB W χ)) i (pairT N (pairT p (pairT y p))) ≐
      inst2 (tabSerB W χ) (N + i) (pairT p (pairT y p)) := by
    rw [inst2_offB]
    exact congrInst2 (tabSerB W χ) (congrAdd (fst_pair N (pairT p (pairT y p))) (.eqRefl i))
      (snd_pair N (pairT p (pairT y p)))
  have l2 : Γ ⊢[PRAAx] inst2 (tabSerB W χ) (N + i) (pairT p (pairT y p)) ≐
      (eqb (gcd (succ (N + i)) p) (succ zero) * inst2 W (succ (N + i)) y) * inst2 χ (rem (succ (N + i)) p) p :=
    et_ser_at W χ (N + i) p y p
  have l3 : Γ ⊢[PRAAx]
      (eqb (gcd (succ (N + i)) p) (succ zero) * inst2 W (succ (N + i)) y) * inst2 χ (rem (succ (N + i)) p) p ≐
        inst2 χ (rem (succ (N + i)) p) p * inst2 W (succ (N + i)) y :=
    (etl_ring_uwx _ _ _).eqTrans ((congrMul (.eqRefl _) hu.eqSymm).eqTrans (mul_comm _ _))
  have es : Γ ⊢[PRAAx] succ N + i ≐ succ (N + i) := by ipra_ring
  have r1 : Γ ⊢[PRAAx] inst2 (tailB χ W) i (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) y)) ≐
      inst2 χ (rem (succ N + i) p) p * inst2 W (succ N + i) y :=
    tailB_at χ W i (succ N) p p y
  have r2 : Γ ⊢[PRAAx] inst2 χ (rem (succ N + i) p) p * inst2 W (succ N + i) y ≐
      inst2 χ (rem (succ (N + i)) p) p * inst2 W (succ (N + i)) y :=
    congrMul (congrInst2 χ (congrAp2 remF es (.eqRefl p)) (.eqRefl p)) (congrInst2 W es (.eqRefl y))
  exact l1.eqTrans (l2.eqTrans (l3.eqTrans (r1.eqTrans r2).eqSymm))

/-- The series tail `Σ_{i<R} tabSerB W χ (N + i)` is the window sum at `s = N + 1`. -/
theorem etl_ser_tail_sum (χ W : PTm 2) {p : PTm d} (hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (hu : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (n' p' : PTm m), (Δ ⊢[PRAAx] p' ≐ succ (pred p')) →
      (Δ ⊢[PRAAx] inst2 χ (rem n' p') p' ≐ eqb (gcd n' p') (succ zero) * inst2 χ (rem n' p') p'))
    (R N y : PTm d) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (tabSerB W χ))) R (pairT N (pairT p (pairT y p))) ≐
      ap2 (sumF (tailB χ W)) R (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) y)) := by
  refine sum_congr_bounded _ _ _ _ R (.allI (.impI ?_))
  simp only [shift_pairT, shift_succ'']
  exact etl_ser_tail_pt χ W (var 0) (Syn.shift N) (Syn.shift p) (Syn.shift y)
    (hu (succ (Syn.shift N + var 0)) (Syn.shift p) (Common.pos_shift hp1).wk)

/-- The tail bound of the series: `|Σ_{N≤n<N+R} χp-terms − Σ_{N≤n<N+R} χm-terms| ≤ 2p · w_{N+1}`. -/
theorem etl_quad_tail_le {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b N R : PTm d) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (offB (tabSerB rwG quadP))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))))
        (ap2 (sumF (offB (tabSerB rwG quadM))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p)))))
      (two * p * rootWeight K a b (succ N)) := by
  have hp1 : Γ ⊢[PRAAx] p ≐ succ (pred p) := prime_eq_succ_pred hp
  have cP : Γ ⊢[PRAAx] ap2 (sumF (offB (tabSerB rwG quadP))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) ≐
      ap2 (sumF (tailB quadP rwG)) R (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b)))) :=
    etl_ser_tail_sum quadP rwG hp1 (fun n' p' h => etl_quadP_unit n' p' h) R N (pairT K (pairT a b))
  have cM : Γ ⊢[PRAAx] ap2 (sumF (offB (tabSerB rwG quadM))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) ≐
      ap2 (sumF (tailB quadM rwG)) R (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b)))) :=
    etl_ser_tail_sum quadM rwG hp1 (fun n' p' h => etl_quadM_unit n' p' h) R N (pairT K (pairT a b))
  refine .orE (zero_or_succ R) ?_ ?_
  · -- an empty tail
    let Δ : List (Fm PTm d) := (R ≐ zero) :: Γ
    have hR : Δ ⊢[PRAAx] R ≐ zero := Prf.hyp0
    have zP : Δ ⊢[PRAAx] ap2 (sumF (tailB quadP rwG)) R
        (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b)))) ≐ zero :=
      (congrAp2 (sumF (tailB quadP rwG)) hR (.eqRefl _)).eqTrans (sum_zero _ _)
    have zM : Δ ⊢[PRAAx] ap2 (sumF (tailB quadM rwG)) R
        (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b)))) ≐ zero :=
      (congrAp2 (sumF (tailB quadM rwG)) hR (.eqRefl _)).eqTrans (sum_zero _ _)
    have e0 : Δ ⊢[PRAAx]
        absd (ap2 (sumF (offB (tabSerB rwG quadP))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))))
          (ap2 (sumF (offB (tabSerB rwG quadM))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p)))) ≐ zero :=
      (cps_absd_congr (cP.wk.eqTrans zP) (cM.wk.eqTrans zM)).eqTrans
        ((congrAdd (zero_monus zero) (zero_monus zero)).eqTrans (add_zero zero))
    exact Common.le_of_eq_zero e0
  · -- a nonempty tail: target 3 at `s = N + 1`
    let Δ : List (Fm PTm d) := (R ≐ succ (pred R)) :: Γ
    have hR : Δ ⊢[PRAAx] R ≐ succ (pred R) := Prf.hyp0
    have qt : Δ ⊢[PRAAx] le
        (absd (ap2 (sumF (tailB quadP rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b)))))
          (ap2 (sumF (tailB quadM rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b))))))
        (two * p * rootWeight K a b (succ N)) :=
      quad_tail hp.wk hodd.wk K a b (succ N) (pred R)
    have fP : Δ ⊢[PRAAx]
        ap2 (sumF (offB (tabSerB rwG quadP))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) ≐
          ap2 (sumF (tailB quadP rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b)))) :=
      cP.wk.eqTrans (congrAp2 (sumF (tailB quadP rwG)) hR (.eqRefl _))
    have fM : Δ ⊢[PRAAx]
        ap2 (sumF (offB (tabSerB rwG quadM))) R (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) ≐
          ap2 (sumF (tailB quadM rwG)) (succ (pred R))
            (pairT (pairT (succ N) (pairT p p)) (pairT (succ N) (pairT K (pairT a b)))) :=
      cM.wk.eqTrans (congrAp2 (sumF (tailB quadM rwG)) hR (.eqRefl _))
    exact le_congr (cps_absd_congr fP fM).eqSymm (.eqRefl _) qt

/-- Adding the same term to both sides keeps a distance bound: `U = A + X`, `V = B + X`, `|A − B| ≤ c` give
`|U − V| ≤ c`. -/
theorem etl_absd_cancel {U V A B X c : PTm d} (eU : Γ ⊢[PRAAx] U ≐ A + X) (eV : Γ ⊢[PRAAx] V ≐ B + X)
    (h : Γ ⊢[PRAAx] le (absd A B) c) : Γ ⊢[PRAAx] le (absd U V) c := by
  have hA : Γ ⊢[PRAAx] le A (B + c) := le_trans (le_absd_l A B) (add_le_add₂ (le_refl B) h)
  have hB : Γ ⊢[PRAAx] le B (A + c) := le_trans (le_absd_r A B) (add_le_add₂ (le_refl A) h)
  have eV' : Γ ⊢[PRAAx] (B + c) + X ≐ V + c := ((congrAdd eV (.eqRefl c)).eqTrans (etl_ring_c B X c)).eqSymm
  have eU' : Γ ⊢[PRAAx] (A + c) + X ≐ U + c := ((congrAdd eU (.eqRefl c)).eqTrans (etl_ring_c A X c)).eqSymm
  have h₁ : Γ ⊢[PRAAx] le U (V + c) := le_congr eU.eqSymm eV' (add_le_add₂ hA (le_refl X))
  have h₂ : Γ ⊢[PRAAx] le V (U + c) := le_congr eV.eqSymm eU' (add_le_add₂ hB (le_refl X))
  exact absd_le h₁ h₂

/-- **Target 4**: the truncations of the weighted quadratic series of the evaluator table at `N ≤ M` differ by at
most `2p · w_{N+1}`: with `S±(N) = Σ_{n<N} [gcd(n+1, p) = 1] w_{n+1} χ±((n+1) mod p)` (`tabSerB rwG quadP/quadM`)
and `w_n = ⌊2^k n^(−a/b)⌋`, `|(S⁺(M) − S⁻(M)) − (S⁺(N) − S⁻(N))| ≤ 2p · w_{N+1}`, in natural numbers
`|(S⁺(M) + S⁻(N)) − (S⁻(M) + S⁺(N))| ≤ 2p · w_{N+1}`. -/
theorem quad_series_cauchy {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)))
        (ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p))))
      (two * p * rootWeight K a b (succ N)) := by
  have eM : Γ ⊢[PRAAx] M ≐ N + monus M N := eq_add_of_le hNM
  have sP : Γ ⊢[PRAAx] ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) ≐
      ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p)) +
        ap2 (sumF (offB (tabSerB rwG quadP))) (monus M N) (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) :=
    (congrAp2 (sumF (tabSerB rwG quadP)) eM (.eqRefl _)).eqTrans
      (sum_split (tabSerB rwG quadP) N (monus M N) (pairT p (pairT (pairT K (pairT a b)) p)))
  have sM : Γ ⊢[PRAAx] ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) ≐
      ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)) +
        ap2 (sumF (offB (tabSerB rwG quadM))) (monus M N) (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) :=
    (congrAp2 (sumF (tabSerB rwG quadM)) eM (.eqRefl _)).eqTrans
      (sum_split (tabSerB rwG quadM) N (monus M N) (pairT p (pairT (pairT K (pairT a b)) p)))
  have hT := etl_quad_tail_le hp hodd K a b N (monus M N)
  have eU : Γ ⊢[PRAAx] ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
        ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)) ≐
      ap2 (sumF (offB (tabSerB rwG quadP))) (monus M N) (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) +
        (ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p))) :=
    (congrAdd sP (.eqRefl _)).eqTrans (etl_ring_a _ _ _)
  have eV : Γ ⊢[PRAAx] ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) +
        ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p)) ≐
      ap2 (sumF (offB (tabSerB rwG quadM))) (monus M N) (pairT N (pairT p (pairT (pairT K (pairT a b)) p))) +
        (ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p)) +
          ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p))) :=
    (congrAdd sM (.eqRefl _)).eqTrans (etl_ring_b _ _ _)
  exact etl_absd_cancel eU eV hT

/-- **Target 4**, through the evaluations of the table (`tab_eval_pos`, `tab_eval_neg`): the signed values
`evP − evM` of the table `A_N` at the quadratic character, for `N ≤ M`, differ by at most `2p · w_{N+1}`. -/
theorem quad_eval_cauchy {p : PTm d} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (K a b : PTm d) {N M : PTm d} (hNM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] le
      (absd (evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p)
        (evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p +
          evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p))
      (two * p * rootWeight K a b (succ N)) := by
  have hq1 : Γ ⊢[PRAAx] le (succ zero) p := rcc_prime_one_le hp
  have pM : Γ ⊢[PRAAx] evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p ≐
      ap2 (sumF (tabSerB rwG quadP)) M (pairT p (pairT (pairT K (pairT a b)) p)) :=
    tab_eval_pos rwG quadP quadM hq1
  have pN : Γ ⊢[PRAAx] evP (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p ≐
      ap2 (sumF (tabSerB rwG quadP)) N (pairT p (pairT (pairT K (pairT a b)) p)) :=
    tab_eval_pos rwG quadP quadM hq1
  have mM : Γ ⊢[PRAAx] evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar M p (pairT K (pairT a b))) p ≐
      ap2 (sumF (tabSerB rwG quadM)) M (pairT p (pairT (pairT K (pairT a b)) p)) :=
    tab_eval_neg rwG quadP quadM hq1
  have mN : Γ ⊢[PRAAx] evM (tabB rwG) (zero : PTm 2) quadP quadM p (tabPar N p (pairT K (pairT a b))) p ≐
      ap2 (sumF (tabSerB rwG quadM)) N (pairT p (pairT (pairT K (pairT a b)) p)) :=
    tab_eval_neg rwG quadP quadM hq1
  exact le_congr (cps_absd_congr (congrAdd pM mN) (congrAdd mM pN)).eqSymm (.eqRefl _)
    (quad_series_cauchy hp hodd K a b hNM)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
