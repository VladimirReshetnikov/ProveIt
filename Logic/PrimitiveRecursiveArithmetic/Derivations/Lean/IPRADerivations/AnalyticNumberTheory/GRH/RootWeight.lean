import IPRADerivations.Core.Powers
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.CommonLemmas

/-!
# GRH in iPRA, step 62: the evaluator weights `w = ⌊2^k n^(−a/b)⌋`

The rational evaluator of the report (`chapters/disks.tex`, `dsk:group-evaluator`) replaces
`n^(−u)`, `u = a/b`, by `w_n = 2^(−k) ⌊2^k n^(−u)⌋`, computed by the integer-root comparison: the
largest `j ≤ 2^k` with `j^b n^a ≤ 2^(kb)`. This module defines the integer numerator by counting,
as `Core/Pairing` defines `isqrt`:

    rootWeight k a b n = Σ_{j < 2^k} [(j + 1)^b · n^a ≤ 2^(kb)].

The body `rwB` reads its parameter from one nested pair `⟨b, ⟨A, T⟩⟩` (`rwPack`), with
`A = n^a` and `T = 2^(kb)`; the comparison bit is `rwLe x y = 1 ∸ (x ∸ y)`.

* `sum_threshold`: the sum `t = Σ_{j<M} P(j)` of a 0/1 body that is antitone in `j`
  (`AntitoneBits`) satisfies `t ≤ M`, `P(j) = 1` for `j < t`, and `t < M → P(t) = 0`
  (one quantifier-free induction on `M`);
* `rw_spec_le`: `w^b n^a ≤ 2^(kb)` for `1 ≤ b`;
* `rw_le`: `w ≤ 2^k`; `rw_spec_gt`: `w < 2^k → 2^(kb) < (w + 1)^b n^a`;
* `rw_one`: `rootWeight k a b 1 = 2^k`;
* `rw_anti`: `n ≤ n' → rootWeight k a b n' ≤ rootWeight k a b n`;
* `rw_unique`: the two inequalities characterize the weight among `j ≤ 2^k`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-! ## Counting an antitone 0/1 body -/

/-- A body whose values are bits and decrease in the index, in rule form (every context, every
parameter). -/
structure AntitoneBits (f : PTm 2) : Prop where
  bit : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (j y : PTm m),
    (Δ ⊢[PRAAx] (inst2 f j y ≐ zero) ⋎ (inst2 f j y ≐ one))
  anti : ∀ {m : ℕ} {Δ : List (Fm PTm m)} {i j : PTm m} (y : PTm m),
    (Δ ⊢[PRAAx] le i j) → (Δ ⊢[PRAAx] le (inst2 f j y) (inst2 f i y))

/-- Variables: `0 = M` (induction), `1 = j`, `2 = x`; `S = Σ_{i<M} f(i, x)`. -/
private abbrev thrF (f : PTm 2) : Fm PTm 3 :=
  le (ap2 (sumF f) (var 0) (var 2)) (var 0) ⋏
    ((lt (var 1) (ap2 (sumF f) (var 0) (var 2)) ⟶ (inst2 f (var 1) (var 2) ≐ one)) ⋏
      (lt (ap2 (sumF f) (var 0) (var 2)) (var 0) ⟶
        (inst2 f (ap2 (sumF f) (var 0) (var 2)) (var 2) ≐ zero)))

private theorem thr₀ (f : PTm 2) (hf : AntitoneBits f) : ([] : List (Fm PTm 3)) ⊢[PRAAx] thrF f := by
  ipra_ind (⟨le_QF _ _, ⟨⟨lt_QF _ _, trivial⟩, ⟨lt_QF _ _, trivial⟩⟩⟩)
    [subst_le, subst_lt, subst_ap2, subst_inst2]
  · have e0 : ([] : List (Fm PTm 2)) ⊢[PRAAx] ap2 (sumF f) zero (var 1) ≐ zero := sum_zero f (var 1)
    refine .andI (le_congr e0.eqSymm (.eqRefl _) (le_refl _)) (.andI (.impI ?_) (.impI ?_))
    · exact lt_zero_absurd _ (lt_congr (.eqRefl _) e0.wk Prf.hyp0)
    · exact lt_zero_absurd _ Prf.hyp0
  · let M : PTm 3 := var 0
    let j : PTm 3 := var 1
    let x : PTm 3 := var 2
    let S := ap2 (sumF f) M x
    let S' := ap2 (sumF f) (succ M) x
    let bit := inst2 f M x
    have ih : [thrF f] ⊢[PRAAx] thrF f := Prf.hyp0
    have hbound : [thrF f] ⊢[PRAAx] le S M := ih.andE₁
    have hbelow : [thrF f] ⊢[PRAAx] lt j S ⟶ (inst2 f j x ≐ one) := ih.andE₂.andE₁
    have hzero : [thrF f] ⊢[PRAAx] lt S M ⟶ (inst2 f S x ≐ zero) := ih.andE₂.andE₂
    have hstep : [thrF f] ⊢[PRAAx] S' ≐ S + bit := sum_succ' f M x
    refine .orE (hf.bit M x) ?_ ?_
    · -- A zero extends the stationary part of the count.
      let Δ := (bit ≐ zero) :: [thrF f]
      have bit0 : Δ ⊢[PRAAx] bit ≐ zero := Prf.hyp0
      have stay : Δ ⊢[PRAAx] S' ≐ S := hstep.wk.eqTrans (add_eq_of_right_zero bit0)
      have atS : Δ ⊢[PRAAx] inst2 f S x ≐ zero := by
        refine .orE (lt_or_eq_of_le hbound.wk) (.impE hzero.wk.wk Prf.hyp0) ?_
        exact (congrInst2 f Prf.hyp0 (.eqRefl _)).eqTrans bit0.wk
      refine .andI (le_congr stay.eqSymm (.eqRefl _) (le_trans hbound.wk (le_succ_self _)))
        (.andI (.impI ?_) (.impI ?_))
      · exact .impE hbelow.wk.wk (lt_congr (.eqRefl _) stay.wk Prf.hyp0)
      · exact (congrInst2 f stay.wk (.eqRefl _)).eqTrans atS.wk
    · -- A one forces every previous term to count and extends the initial block.
      let Δ := (bit ≐ one) :: [thrF f]
      have bit1 : Δ ⊢[PRAAx] bit ≐ one := Prf.hyp0
      have full : Δ ⊢[PRAAx] S ≐ M := by
        refine .orE (lt_or_eq_of_le hbound.wk) ?_ Prf.hyp0
        have hlt : lt S M :: Δ ⊢[PRAAx] lt S M := Prf.hyp0
        have atS := Prf.impE hzero.wk.wk hlt
        have mono := hf.anti x (le_of_lt hlt)
        exact lt_zero_absurd _ (le_congr bit1.wk atS mono)
      have grow : Δ ⊢[PRAAx] S' ≐ succ M :=
        hstep.wk.eqTrans ((congrAdd full bit1).eqTrans (succ_eq_add_one _).eqSymm)
      refine .andI (le_congr grow.eqSymm (.eqRefl _) (le_refl _)) (.andI (.impI ?_) (.impI ?_))
      · refine .orE (Order.lt_succ_cases (lt_congr (.eqRefl _) grow.wk Prf.hyp0)) ?_ ?_
        · exact .impE hbelow.wk.wk.wk (lt_congr (.eqRefl _) full.wk.wk.eqSymm Prf.hyp0)
        · exact (congrInst2 f Prf.hyp0 (.eqRefl _)).eqTrans bit1.wk.wk
      · exact lt_irrefl _ _ (lt_congr grow.wk (.eqRefl _) Prf.hyp0)

/-- The threshold count: for `t = Σ_{j<M} f(j, x)` with an antitone 0/1 body, `t ≤ M`, every term
below `t` is `1`, and the term at `t` is `0` when `t < M`. -/
theorem sum_threshold (f : PTm 2) (hf : AntitoneBits f) (M j x : PTm d) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) M x) M ⋏
      ((lt j (ap2 (sumF f) M x) ⟶ (inst2 f j x ≐ one)) ⋏
        (lt (ap2 (sumF f) M x) M ⟶ (inst2 f (ap2 (sumF f) M x) x ≐ zero))) := by
  have t := inst (Γ := Γ) (thr₀ f hf) (![M, j, x] : Fin 3 → PTm d)
  simp only [thrF, Fm.subst_and, Fm.subst_imp, Fm.subst_eq, subst_le, subst_lt, subst_ap2, subst_inst2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] at t
  exact t

theorem sum_threshold_le (f : PTm 2) (hf : AntitoneBits f) (M x : PTm d) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) M x) M :=
  .andE₁ (sum_threshold f hf M M x)

theorem sum_threshold_below (f : PTm 2) (hf : AntitoneBits f) (M x : PTm d) {j : PTm d}
    (hj : Γ ⊢[PRAAx] lt j (ap2 (sumF f) M x)) : Γ ⊢[PRAAx] inst2 f j x ≐ one :=
  .impE (.andE₁ (.andE₂ (sum_threshold f hf M j x))) hj

theorem sum_threshold_at (f : PTm 2) (hf : AntitoneBits f) (M x : PTm d)
    (h : Γ ⊢[PRAAx] lt (ap2 (sumF f) M x) M) :
    Γ ⊢[PRAAx] inst2 f (ap2 (sumF f) M x) x ≐ zero :=
  .impE (.andE₂ (.andE₂ (sum_threshold f hf M M x))) h

/-! ## The comparison bit -/

/-- The comparison bit `[x ≤ y] = 1 ∸ (x ∸ y)`. -/
abbrev rwLe (x y : PTm d) : PTm d := monus (succ zero) (monus x y)

theorem rwLe_of_le {x y : PTm d} (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] rwLe x y ≐ one :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

theorem rwLe_of_lt {x y : PTm d} (h : Γ ⊢[PRAAx] lt y x) : Γ ⊢[PRAAx] rwLe x y ≐ zero :=
  Common.one_le_monus_of_lt y x h

theorem rwLe_cases (x y : PTm d) : Γ ⊢[PRAAx] (rwLe x y ≐ zero) ⋎ (rwLe x y ≐ one) :=
  .orE (lt_or_le y x) (.orI₁ (rwLe_of_lt Prf.hyp0)) (.orI₂ (rwLe_of_le Prf.hyp0))

theorem rwLe_le_of_one {x y : PTm d} (h : Γ ⊢[PRAAx] rwLe x y ≐ one) : Γ ⊢[PRAAx] le x y :=
  .orE (lt_or_le y x) (succ_ne_zero' _ (h.wk.eqSymm.eqTrans (rwLe_of_lt Prf.hyp0))) Prf.hyp0

theorem rwLe_lt_of_zero {x y : PTm d} (h : Γ ⊢[PRAAx] rwLe x y ≐ zero) : Γ ⊢[PRAAx] lt y x :=
  .orE (lt_or_le y x) Prf.hyp0 (succ_ne_zero' _ ((rwLe_of_le Prf.hyp0).eqSymm.eqTrans h.wk))

/-- The bit is antitone in its left argument. -/
theorem rwLe_anti {x x' y : PTm d} (h : Γ ⊢[PRAAx] le x x') :
    Γ ⊢[PRAAx] le (rwLe x' y) (rwLe x y) := by
  refine .orE (lt_or_le y x') ?_ ?_
  · exact le_congr (rwLe_of_lt Prf.hyp0).eqSymm (.eqRefl _) (zero_le _)
  · have hx' : (le x' y :: Γ) ⊢[PRAAx] le x' y := Prf.hyp0
    exact le_congr (rwLe_of_le hx').eqSymm (rwLe_of_le (le_trans h.wk hx')).eqSymm (le_refl _)

/-! ## The weight -/

/-- `[(j + 1)^b · A ≤ T]`, with `j` in variable `0` and `⟨b, ⟨A, T⟩⟩` in variable `1`. -/
def rwB : PTm 2 :=
  rwLe (pw (succ (var 0)) (fstT (var 1)) * fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- The packed parameter `⟨b, ⟨A, T⟩⟩`. -/
abbrev rwPack (b A T : PTm d) : PTm d := pairT b (pairT A T)

/-- `⌊2^k n^(−a/b)⌋ = Σ_{j < 2^k} [(j + 1)^b n^a ≤ 2^(kb)]`. -/
def rootWeight (k a b n : PTm d) : PTm d :=
  ap2 (sumF rwB) (pw two k) (rwPack b (pw n a) (pw two (k * b)))

ipra_subst rootWeight [subst_ap2, subst_pairT, pw, rwPack, two, one, PTm.subst_mul,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem rootWeight_eq_sum (k a b n : PTm d) :
    rootWeight k a b n = ap2 (sumF rwB) (pw two k) (rwPack b (pw n a) (pw two (k * b))) := rfl

theorem inst2_rwB (j y : PTm d) :
    inst2 rwB j y = rwLe (pw (succ j) (fstT y) * fstT (sndT y)) (sndT (sndT y)) := by
  simp only [inst2, rwB, rwLe, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

theorem shift_rwPack (b A T : PTm d) :
    Syn.shift (rwPack b A T) = rwPack (Syn.shift b) (Syn.shift A) (Syn.shift T) := by
  simp only [rwPack, Syn.shift, subst_pairT]

/-- The term `j` of the count, read off the packed parameter. -/
theorem rw_term (j b A T : PTm d) :
    Γ ⊢[PRAAx] inst2 rwB j (rwPack b A T) ≐ rwLe (pw (succ j) b * A) T := by
  rw [inst2_rwB]
  have hb : Γ ⊢[PRAAx] fstT (rwPack b A T) ≐ b := fst_pair _ _
  have hA : Γ ⊢[PRAAx] fstT (sndT (rwPack b A T)) ≐ A :=
    (congrFst (snd_pair b (pairT A T))).eqTrans (fst_pair A T)
  have hT : Γ ⊢[PRAAx] sndT (sndT (rwPack b A T)) ≐ T :=
    (congrSnd (snd_pair b (pairT A T))).eqTrans (snd_pair A T)
  exact congrMonus (.eqRefl _) (congrMonus (congrMul (congrAp2 powF hb (.eqRefl _)) hA) hT)

theorem rwB_bit {m : ℕ} {Δ : List (Fm PTm m)} (j y : PTm m) :
    Δ ⊢[PRAAx] (inst2 rwB j y ≐ zero) ⋎ (inst2 rwB j y ≐ one) := by
  rw [inst2_rwB]
  exact rwLe_cases _ _

theorem rwB_anti {m : ℕ} {Δ : List (Fm PTm m)} {i j : PTm m} (y : PTm m)
    (h : Δ ⊢[PRAAx] le i j) : Δ ⊢[PRAAx] le (inst2 rwB j y) (inst2 rwB i y) := by
  simp only [inst2_rwB]
  exact rwLe_anti (mul_le_mul_right (fstT (sndT y)) (pw_le_pw (fstT y) (Order.succ_le_succ h)))

/-- The body of the weight is an antitone 0/1 body. -/
theorem rwB_bits : AntitoneBits rwB :=
  ⟨fun j y => rwB_bit j y, fun y h => rwB_anti y h⟩

/-- `0^b = 0` for `b ≥ 1`. -/
theorem rw_pw_zero_base {b : PTm d} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pw (zero : PTm d) b ≐ zero :=
  (congrAp2 powF (Common.pos_of_one_le hb) (.eqRefl zero)).eqTrans
    ((pw_succ zero (pred b)).eqTrans (mul_zero _))

/-! ## The characterization -/

private theorem rw_succ_admissible (k a b n : PTm d) {j : PTm d}
    (hj : Γ ⊢[PRAAx] lt j (rootWeight k a b n)) :
    Γ ⊢[PRAAx] le (pw (succ j) b * pw n a) (pw two (k * b)) :=
  rwLe_le_of_one ((rw_term j b (pw n a) (pw two (k * b))).eqSymm.eqTrans
    (sum_threshold_below rwB rwB_bits (pw two k) (rwPack b (pw n a) (pw two (k * b))) hj))

/-- The weight is admissible: `w^b n^a ≤ 2^(kb)` (for `b ≥ 1`). -/
theorem rw_spec_le (k a b n : PTm d) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (pw (rootWeight k a b n) b * pw n a) (pw two (k * b)) := by
  let w := rootWeight k a b n
  refine .orE (zero_or_succ w) ?_ ?_
  · have e := (congrAp2 powF (.eqRefl b) (Prf.hyp0 (Γ := Γ) (φ := w ≐ zero))).eqTrans
      (rw_pw_zero_base hb.wk)
    exact le_congr (mul_eq_zero_of_left e).eqSymm (.eqRefl _) (zero_le _)
  · have hw : ((w ≐ succ (pred w)) :: Γ) ⊢[PRAAx] w ≐ succ (pred w) := Prf.hyp0
    have hlt : ((w ≐ succ (pred w)) :: Γ) ⊢[PRAAx] lt (pred w) w :=
      le_congr (.eqRefl _) hw.eqSymm (le_refl _)
    exact le_congr (congrMul (congrAp2 powF (.eqRefl b) hw.eqSymm) (.eqRefl _)) (.eqRefl _)
      (rw_succ_admissible k a b n hlt)

/-- The weight is at most `2^k`. -/
theorem rw_le (k a b n : PTm d) : Γ ⊢[PRAAx] le (rootWeight k a b n) (pw two k) :=
  sum_threshold_le rwB rwB_bits (pw two k) (rwPack b (pw n a) (pw two (k * b)))

/-- The weight is maximal: below `2^k`, the next candidate is not admissible. -/
theorem rw_spec_gt (k a b n : PTm d) (h : Γ ⊢[PRAAx] lt (rootWeight k a b n) (pw two k)) :
    Γ ⊢[PRAAx] lt (pw two (k * b)) (pw (succ (rootWeight k a b n)) b * pw n a) := by
  have h0 : Γ ⊢[PRAAx] inst2 rwB (rootWeight k a b n) (rwPack b (pw n a) (pw two (k * b))) ≐ zero :=
    sum_threshold_at rwB rwB_bits (pw two k) (rwPack b (pw n a) (pw two (k * b))) h
  have h1 : Γ ⊢[PRAAx] rwLe (pw (succ (rootWeight k a b n)) b * pw n a) (pw two (k * b)) ≐ zero :=
    (rw_term (rootWeight k a b n) b (pw n a) (pw two (k * b))).eqSymm.eqTrans h0
  exact rwLe_lt_of_zero h1

/-- A larger term below the root has a smaller weight. -/
theorem rw_term_anti {j b A A' T : PTm d} (h : Γ ⊢[PRAAx] le A A') :
    Γ ⊢[PRAAx] le (inst2 rwB j (rwPack b A' T)) (inst2 rwB j (rwPack b A T)) :=
  le_congr (rw_term j b A' T).eqSymm (rw_term j b A T).eqSymm
    (rwLe_anti (mul_le_mul_left (pw (succ j) b) h))

/-- The weights decrease along `n`. -/
theorem rw_anti (k a b : PTm d) {n n' : PTm d} (h : Γ ⊢[PRAAx] le n n') :
    Γ ⊢[PRAAx] le (rootWeight k a b n') (rootWeight k a b n) := by
  have hA : Γ ⊢[PRAAx] le (pw n a) (pw n' a) := pw_le_pw a h
  have hs : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift (pw n a)) (Syn.shift (pw n' a)) :=
    Order.shift_le hA
  have hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (pw two k)) ⟶
      le (inst2 rwB (var 0) (Syn.shift (rwPack b (pw n' a) (pw two (k * b)))))
        (inst2 rwB (var 0) (Syn.shift (rwPack b (pw n a) (pw two (k * b)))))) := by
    simp only [shift_rwPack]
    exact .allI (.impI (rw_term_anti hs.wk))
  exact sum_le_params rwB rwB (rwPack b (pw n' a) (pw two (k * b)))
    (rwPack b (pw n a) (pw two (k * b))) (pw two k) hpt

/-- Uniqueness: an admissible `j ≤ 2^k` whose successor is not admissible (when `j < 2^k`) is the
weight. -/
theorem rw_unique (k a b n : PTm d) {j : PTm d} (hj : Γ ⊢[PRAAx] le j (pw two k))
    (h1 : Γ ⊢[PRAAx] le (pw j b * pw n a) (pw two (k * b)))
    (h2 : Γ ⊢[PRAAx] (lt j (pw two k) ⟶ lt (pw two (k * b)) (pw (succ j) b * pw n a))) :
    Γ ⊢[PRAAx] rootWeight k a b n ≐ j := by
  refine le_antisymm ?_ ?_
  · refine .orE (lt_or_le j (rootWeight k a b n)) ?_ Prf.hyp0
    have hlt : (lt j (rootWeight k a b n) :: Γ) ⊢[PRAAx] lt j (rootWeight k a b n) := Prf.hyp0
    have hle := rw_succ_admissible k a b n hlt
    have hjM : (lt j (rootWeight k a b n) :: Γ) ⊢[PRAAx] lt j (pw two k) :=
      lt_of_lt_of_le hlt (rw_le k a b n)
    exact le_lt_absurd _ hle (.impE h2.wk hjM)
  · refine .orE (lt_or_le (rootWeight k a b n) j) ?_ Prf.hyp0
    have hlt : (lt (rootWeight k a b n) j :: Γ) ⊢[PRAAx] lt (rootWeight k a b n) j := Prf.hyp0
    have hwM : (lt (rootWeight k a b n) j :: Γ) ⊢[PRAAx] lt (rootWeight k a b n) (pw two k) :=
      lt_of_lt_of_le hlt hj.wk
    have hgt : (lt (rootWeight k a b n) j :: Γ) ⊢[PRAAx]
        lt (pw two (k * b)) (pw (succ (rootWeight k a b n)) b * pw n a) :=
      rw_spec_gt k a b n hwM
    have hle : (lt (rootWeight k a b n) j :: Γ) ⊢[PRAAx]
        le (pw (succ (rootWeight k a b n)) b * pw n a) (pw two (k * b)) :=
      le_trans (mul_le_mul_right (pw n a) (pw_le_pw b hlt)) h1.wk
    exact le_lt_absurd _ hle hgt

/-- At `n = 1` every candidate is admissible: the weight is `2^k`. -/
theorem rw_one (k a b : PTm d) : Γ ⊢[PRAAx] rootWeight k a b one ≐ pw two k := by
  refine rw_unique k a b one (le_refl _) ?_ (.impI (lt_irrefl _ _ Prf.hyp0))
  have e : Γ ⊢[PRAAx] pw (pw two k) b * pw one a ≐ pw two (k * b) :=
    (congrMul (.eqRefl _) (pw_base_one a)).eqTrans ((Common.mul_one_right _).eqTrans (pw_pow two k b))
  exact le_congr e.eqSymm (.eqRefl _) (le_refl _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
