import IPRADerivations.AnalyticNumberTheory.Multiplicative
import IPRADerivations.Core.BlockSum
import IPRADerivations.AnalyticNumberTheory.AbsDiff
import IPRADerivations.AnalyticNumberTheory.GRH.QuadraticOrthogonality

/-!
# GRH in iPRA, step 66: partial sums of a mean-zero real character are bounded by the modulus

The evaluator's tail bound (`chapters/disks.tex`, `dsk:group-evaluator`) uses that the periodic remainder of a
nonprincipal character is bounded. Here a real character modulo `q ≥ 1` is a pair of bodies `χp χm : PTm 2`
(variable `0` = residue `c`, variable `1` = a parameter `t`), read periodically: `χ(n) := χ(n mod q, t)`. The
hypotheses are the bound `χp(c, t) + χm(c, t) ≤ 1` for `c < q` (the `hb` shape of step 56/57,
`QuadraticCharacter.quad_bound`) and the mean-zero equation `Σ_{c<q} χp(c, t) = Σ_{c<q} χm(c, t)`.

**Packing.** `perB χ` reads `(n, ⟨q, t⟩)` as `χ(n mod q, t)` (`perB_at`): the parameter is the pair `⟨q, t⟩`, the
modulus first. A window starting at `s` is the `Core/SumSplit` tail `offB (perB χ)` read at
`(n, ⟨s, ⟨q, t⟩⟩)` as `χ((s + n) mod q, t)` (`offPer_at`).

1. **`per_block`**: `Σ_{n<qM} χ(n mod q, t) = M · Σ_{c<q} χ(c, t)`. The block sum groups the terms into
   `M` consecutive windows of length `q`. Each window starts at a multiple of `q` and reads the same rows
   (`per_aligned_sum`), so the outer sum is `M` times their sum (`cps_sum_const`).
2. **`per_rest_le`**: when `r ≤ q`, the two windows of length `r` starting at `qM` read the initial `r`
   rows by the same equality. The pointwise bound on their sum gives a total of at most `r`
   (`Core/SumOrder.sum_le_uniform_bound`).
3. **`char_partial_le`** (main): `|Σ_{n<x} χp(n mod q) − Σ_{n<x} χm(n mod q)| ≤ q` for every `x`. Division gives
   `x = q · (x div q) + x mod q`; `sum_split` cuts the sum there (`cps_split`); the block parts are equal by 1 and
   the mean-zero hypothesis, and the rest parts `u`, `v` satisfy `u + v ≤ x mod q < q` by 2, so the distance of
   `B + u` and `B + v` is at most `q` (`cps_absd_rest`, `AbsDiff.absd_le`).
4. **`quad_partial_le`**: the corollary for the quadratic character modulo an odd prime `p` (`q = t = p`), from
   `quad_bound` and `quad_orth`; `quad_per_at` is the reading `perB quadP (n, ⟨p, p⟩) = quadP(n mod p, p)`.
5. **`char_window_le`**: every window has `|Σ_{n<x} χp((s + n) mod q) − Σ_{n<x} χm((s + n) mod q)| ≤ 2q`. A window
   is the difference of the prefixes at `s + x` and `s` (`sum_split`), and two prefix bounds give the window
   bound in natural equations (`cps_absd_window`). The evaluator table reads `n + 1` (`s = 1`).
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

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Shifts and small readings -/

theorem cps_sh_ap2 (F : PR 2) (a b : PTm k) :
    Syn.shift (ap2 F a b) = ap2 F (Syn.shift a) (Syn.shift b) := by
  simp only [Syn.shift, subst_ap2]

theorem cps_sh_one : Syn.shift (succ zero : PTm k) = succ zero := by
  simp only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The body that reads its parameter: `inst2 (var 1) i x = x`. -/
theorem cps_inst2_var1 (i x : PTm k) : inst2 (var 1 : PTm 2) i x = x := by simp [inst2]

/-- `|a − b|` respects equations in both arguments. -/
theorem cps_absd_congr {a a' b b' : PTm k} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] absd a b ≐ absd a' b' :=
  AbsDiff.absd_congr ha hb

/-- A sum of `N` terms each equal to `L` is `N · L`. -/
theorem cps_sum_const (f : PTm 2) {N L x : PTm k}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 f (var 0) (Syn.shift x) ≐ Syn.shift L))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ N * L := by
  refine (sum_congr_bounded f (var 1) x L N ?_).eqTrans (sum_const_param N L)
  rw [cps_inst2_var1]
  exact h

/-! ## The periodic reading -/

/-- `χ(n mod q, t)`, over `0 = n`, `1 = ⟨q, t⟩`. -/
def perB (χ : PTm 2) : PTm 2 := Syn.subst ![rem (var 0) (fstT (var 1)), sndT (var 1)] χ

theorem inst2_perB (χ : PTm 2) (i w : PTm k) :
    inst2 (perB χ) i w = inst2 χ (rem i (fstT w)) (sndT w) := by
  simp only [inst2, perB, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> simp

/-- The reading of the periodic body: `perB χ (n, ⟨q, t⟩) = χ(n mod q, t)`. -/
theorem perB_at (χ : PTm 2) (i q t : PTm k) :
    Γ ⊢[PRAAx] inst2 (perB χ) i (pairT q t) ≐ inst2 χ (rem i q) t := by
  rw [inst2_perB]
  exact congrInst2 χ (congrAp2 remF (.eqRefl i) (fst_pair q t)) (snd_pair q t)

/-- Reading a body on a window with offset `s`. -/
theorem offB_at (f : PTm 2) (i s t : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB f) i (pairT s t) ≐ inst2 f (s + i) t :=
  inst2_offB_pair f i s t

/-- The tail reading: `offB (perB χ) (n, ⟨A, ⟨q, t⟩⟩) = χ((A + n) mod q, t)`. -/
theorem offPer_at (χ : PTm 2) (i A q t : PTm k) :
    Γ ⊢[PRAAx] inst2 (offB (perB χ)) i (pairT A (pairT q t)) ≐ inst2 χ (rem (A + i) q) t :=
  (offB_at (perB χ) i A (pairT q t)).eqTrans (perB_at χ (A + i) q t)

/-- A window through one period, starting at a multiple of `q`, reads the initial character rows. -/
theorem per_aligned_sum (χ : PTm 2) {q r A : PTm k} (M t : PTm k) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hA : Γ ⊢[PRAAx] A ≐ q * M) (hr : Γ ⊢[PRAAx] le r q) :
    Γ ⊢[PRAAx] ap2 (sumF (offB (perB χ))) r (pairT A (pairT q t)) ≐ ap2 (sumF χ) r t := by
  refine sum_congr_bounded _ _ _ _ r (.allI (.impI ?_))
  simp only [shift_pairT]
  let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift r) :: Γ.map Fm.shift
  have hn : Δ ⊢[PRAAx] lt (var 0) (Syn.shift q) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hr).wk
  have hAs := Order.shift_eq hA
  rw [SumPhi.shift_mul'] at hAs
  exact (offPer_at χ _ _ _ _).eqTrans (congrInst2 χ
    (Multiplicative.rem_eq' (Common.pos_shift hq).wk (congrAdd hAs.wk (.eqRefl _)) hn) (.eqRefl _))

/-! ## Target 1: whole periods -/

/-- `χ(j, x)`, a body over `(i, j, x)` that ignores `i`. -/
def perA (χ : PTm 2) : PTm 3 := Syn.subst ![var 1, var 2] χ

theorem inst3_perA (χ : PTm 2) (i j x : PTm k) : inst3 (perA χ) i j x = inst2 χ j x := by
  simp only [inst3, inst2, perA, Syn.subst_subst]; congr 1; funext l; fin_cases l <;> rfl

theorem perA_at (χ : PTm 2) (i j x : PTm k) : Γ ⊢[PRAAx] inst3 (perA χ) i j x ≐ inst2 χ j x := by
  rw [inst3_perA]
  exact .eqRefl _

/-- A row of the flattened sum is a full period: `Σ_{j<q} perA χ (i, j, t) = Σ_{j<q} χ(j, t)`. -/
theorem cps_row (χ : PTm 2) (i q t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (perA χ))) q (pairT i t) ≐ ap2 (sumF χ) q t := by
  refine sum_congr_bounded (rowB (perA χ)) χ (pairT i t) t q (.allI (.impI ?_))
  simp only [shift_pairT]
  rw [inst2_rowB, inst3_perA]
  exact congrInst2 χ (.eqRefl _) (snd_pair _ _)

/-- **Target 1**: `Σ_{n<qM} χ(n mod q, t) = M · Σ_{c<q} χ(c, t)` for `q ≥ 1`. -/
theorem per_block (χ : PTm 2) {q : PTm k} (M t : PTm k) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) :
    Γ ⊢[PRAAx] ap2 (sumF (perB χ)) (q * M) (pairT q t) ≐ M * ap2 (sumF χ) q t := by
  refine (congrAp2 (sumF (perB χ)) (mul_comm q M) (.eqRefl _)).eqTrans
    ((BlockSum.block_sum (perB χ) M q (pairT q t)).eqTrans ?_)
  refine cps_sum_const (BlockSum.blkB (perB χ)) (.allI (.impI ?_))
  simp only [shift_pairT, cps_sh_ap2]
  exact (BlockSum.blk_at (perB χ) _ _ _).eqTrans
    (per_aligned_sum χ (var 0) (Syn.shift t) (Common.pos_shift hq).wk (mul_comm _ _) (le_refl _))

/-! ## Target 2: the incomplete period -/

/-- **Target 2**: for `r ≤ q`, `Σ_{n<r} χp((qM + n) mod q, t) + Σ_{n<r} χm((qM + n) mod q, t) ≤ r`. -/
theorem per_rest_le (χp χm : PTm 2) {q t r : PTm k} (M : PTm k) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hr : Γ ⊢[PRAAx] le r q) :
    Γ ⊢[PRAAx] le (ap2 (sumF (offB (perB χp))) r (pairT (q * M) (pairT q t)) +
      ap2 (sumF (offB (perB χm))) r (pairT (q * M) (pairT q t))) r := by
  have e := congrAdd (per_aligned_sum χp M t hq (.eqRefl _) hr) (per_aligned_sum χm M t hq (.eqRefl _) hr)
  refine le_congr (e.eqTrans (sum_add χp χm r t).eqSymm).eqSymm (Common.mul_one_right r) ?_
  refine sum_le_uniform_bound (addBody χp χm) (.allI (.impI ?_))
  rw [cps_sh_one, inst2_addBody]
  exact .impE hb.allOpen.wk (lt_of_lt_of_le Prf.hyp0 (Order.shift_le hr).wk)

/-! ## Target 3: every prefix -/

/-- The cut at `q · (x div q)`: `Σ_{n<x} χ(n mod q) = (x div q) Σ_{c<q} χ(c) + Σ_{n < x mod q} χ((q (x div q) + n) mod q)`. -/
theorem cps_split (χ : PTm 2) {q : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (x t : PTm k) :
    Γ ⊢[PRAAx] ap2 (sumF (perB χ)) x (pairT q t) ≐
      quo x q * ap2 (sumF χ) q t + ap2 (sumF (offB (perB χ))) (rem x q) (pairT (q * quo x q) (pairT q t)) := by
  refine (congrAp2 (sumF (perB χ)) (div_mod_at (x := x) hq).andE₁ (.eqRefl _)).eqTrans ?_
  exact (sum_split (perB χ) _ _ _).eqTrans (congrAdd (per_block χ (quo x q) t hq) (.eqRefl _))

private theorem cps_absd_shift_eq (a b x : PTm k) : Γ ⊢[PRAAx] absd (a + x) (b + x) ≐ absd a b :=
  congrAdd (monus_add_add a b x) (monus_add_add b a x)

/-- Dropping a common additive term preserves a bound on the distance. -/
theorem cps_absd_cancel {U V A B X c : PTm k} (eU : Γ ⊢[PRAAx] U ≐ A + X) (eV : Γ ⊢[PRAAx] V ≐ B + X)
    (h : Γ ⊢[PRAAx] le (absd A B) c) : Γ ⊢[PRAAx] le (absd U V) c :=
  le_congr ((cps_absd_congr eU eV).eqTrans (cps_absd_shift_eq A B X)).eqSymm (.eqRefl _) h

/-- `P = B + u`, `M = B + v`, `u + v ≤ r ≤ c` give `|P − M| ≤ c`. -/
theorem cps_absd_rest {P M B u v r c : PTm k} (eP : Γ ⊢[PRAAx] P ≐ B + u) (eM : Γ ⊢[PRAAx] M ≐ B + v)
    (huv : Γ ⊢[PRAAx] le (u + v) r) (hr : Γ ⊢[PRAAx] le r c) : Γ ⊢[PRAAx] le (absd P M) c :=
  cps_absd_cancel (eP.eqTrans (add_comm B u)) (eM.eqTrans (add_comm B v))
    (le_trans (Common.add_le_add (Common.monus_le_self u v) (Common.monus_le_self v u)) (le_trans huv hr))

/-- **Target 3**: for a real character modulo `q ≥ 1` with parts of equal period sums,
`|Σ_{n<x} χp(n mod q, t) − Σ_{n<x} χm(n mod q, t)| ≤ q` for every `x`. -/
theorem char_partial_le (χp χm : PTm 2) {q t : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) (x : PTm k) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB χp)) x (pairT q t)) (ap2 (sumF (perB χm)) x (pairT q t))) q := by
  have hR := le_of_lt (Multiplicative.rem_lt' hq x)
  exact cps_absd_rest (cps_split χp hq x t)
    ((cps_split χm hq x t).eqTrans (congrAdd (congrMul (.eqRefl _) hm.eqSymm) (.eqRefl _)))
    (per_rest_le χp χm (quo x q) hq hb hR) hR

/-! ## Target 5 (the corollary): the quadratic character -/

/-- The periodic reading of the quadratic character: `perB quadP (n, ⟨p, p⟩) = quadP(n mod p, p)`. -/
theorem quad_per_at (n p : PTm k) : Γ ⊢[PRAAx] inst2 (perB quadP) n (pairT p p) ≐ inst2 quadP (rem n p) p :=
  perB_at quadP n p p

/-- **Corollary**: for an odd prime `p`, the partial sums of the quadratic character modulo `p` satisfy
`|Σ_{n<x} χp(n mod p) − Σ_{n<x} χm(n mod p)| ≤ p`. -/
theorem quad_partial_le {p : PTm k} (hp : Γ ⊢[PRAAx] Primes.prime p) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (x : PTm k) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (perB quadP)) x (pairT p p)) (ap2 (sumF (perB quadM)) x (pairT p p))) p :=
  char_partial_le quadP quadM (prime_eq_succ_pred hp) (quad_bound p) (quad_orth hp hodd) x

/-! ## Target 4: windows -/

theorem cps_add_rotate (a w b : PTm k) : Γ ⊢[PRAAx] (a + w) + b ≐ w + (a + b) :=
  (congrAdd (add_comm a w) (.eqRefl b)).eqTrans (add_assoc w a b)

/-- The signed distance of two suffixes is the distance of the crossed prefix sums. -/
theorem cps_absd_cut {a b w v A B : PTm k} (eA : Γ ⊢[PRAAx] A ≐ a + w) (eB : Γ ⊢[PRAAx] B ≐ b + v) :
    Γ ⊢[PRAAx] absd (A + b) (B + a) ≐ absd w v := by
  have e₁ := (congrAdd eA (.eqRefl b)).eqTrans (cps_add_rotate a w b)
  have e₂ := (congrAdd eB (.eqRefl a)).eqTrans
    ((cps_add_rotate b v a).eqTrans (congrAdd (.eqRefl v) (add_comm b a)))
  exact (cps_absd_congr e₁ e₂).eqTrans (cps_absd_shift_eq w v (a + b))

/-- `A = a + w`, `B = b + v`, `|A − B| ≤ c` and `|a − b| ≤ c` give `|w − v| ≤ 2c`. -/
theorem cps_absd_window {a b w v A B c : PTm k} (eA : Γ ⊢[PRAAx] A ≐ a + w) (eB : Γ ⊢[PRAAx] B ≐ b + v)
    (hA : Γ ⊢[PRAAx] le (absd A B) c) (ha : Γ ⊢[PRAAx] le (absd a b) c) :
    Γ ⊢[PRAAx] le (absd w v) (two * c) := by
  have h := Common.add_le_add hA (le_congr (AbsDiff.absd_symm a b) (.eqRefl _) ha)
  have hc : Γ ⊢[PRAAx] c + c ≐ two * c :=
    ((mul_comm two c).eqTrans ((mul_succ c (succ zero)).eqTrans
      (congrAdd (Common.mul_one_right c) (.eqRefl c)))).eqSymm
  exact le_congr (cps_absd_cut eA eB) hc (le_trans (AbsDiff.absd_add A b B a) h)

/-- **Target 4**: every window of a mean-zero real character modulo `q ≥ 1` is bounded by `2q`:
`|Σ_{n<x} χp((s + n) mod q, t) − Σ_{n<x} χm((s + n) mod q, t)| ≤ 2q` (the window read through `offPer_at`). -/
theorem char_window_le (χp χm : PTm 2) {q t : PTm k} (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) (succ zero)))
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t) (s x : PTm k) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (offB (perB χp))) x (pairT s (pairT q t)))
      (ap2 (sumF (offB (perB χm))) x (pairT s (pairT q t)))) (two * q) :=
  cps_absd_window (sum_split (perB χp) s x (pairT q t)) (sum_split (perB χm) s x (pairT q t))
    (char_partial_le χp χm hq hb hm (s + x)) (char_partial_le χp χm hq hb hm s)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
