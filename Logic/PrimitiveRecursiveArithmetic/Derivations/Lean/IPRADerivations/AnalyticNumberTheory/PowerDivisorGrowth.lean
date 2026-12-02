import IPRADerivations.AnalyticNumberTheory.PowerDivisorInversion

/-!
# The growth transfer `A ⇒ B_h` (`riemann_ipra_prime_criteria_2026-11-20`, `thm:powerdivisor`)

Packet: `analytic-number-theory/riemann_ipra_prime_criteria_2026-11-20`, `new-growth.tex`, proof of Theorem
`thm:powerdivisor`: "Write its `d`th term as `t_d`, set `m_d = ⌊N/d^h⌋` … the bound at `2r` gives
`|t_d|^{4r} ≤ c m_d^{2r+1}` … As `d²m_d ≤ N` …" — here for the forward sum `B_h(N) = Σ_{d≤N} A(m_d)`.

For signed coefficients `a = a⁺ − a⁻` (two bodies), `h ≥ 2`, `r ≥ 1`:

* `mqB`, `mq_at`: `m_d = ⌊N/d^h⌋` as a body; `arg_bound`: `d² m_d ≤ N` (`d² ≤ d^h`, `d^h⌊N/d^h⌋ ≤ N`);
* `forward_core`: if `|A(M)|^{4r} ≤ c M^{2r+1}` for every `M`, then `|B_h(N)|^{2r} ≤ (c+1)(8r)^{2r} N^{r+1}`:
  `PowerTransfer.transfer` with `t_d = A(m_d)` and `PowerDivisorPrefix.prefix_identity` for `a⁺` and `a⁻`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorGrowth

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorPrefix
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorRow (pw_pos1)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorInversion (Zp)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerAbstractInversion (rBg RSg inst2_rBg)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerTransfer (transfer ArgBound TermBound k4 r8)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorInversion (RS rB bR bR_at rB_at wP wN inversion)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN congrEqb' om sq)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedBound (absd_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd_add absd_scale absd_symm)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem shift_Zp (N h y : PTm n) :
    Syn.shift (Zp N h y) = Zp (Syn.shift N) (Syn.shift h) (Syn.shift y) := by
  simp [Syn.shift]

/-- `m_d = ⌊N/(i+1)^h⌋` over `0 = i`, `1 = ⟨⟨N, h⟩, y⟩`. -/
def mqB : PTm 2 := quo (fstT (fstT (var 1))) (pw (succ (var 0)) (sndT (fstT (var 1))))

theorem inst2_mqB (i P : PTm n) : inst2 mqB i P = quo (fstT (fstT P)) (pw (succ i) (sndT (fstT P))) := by
  simp [inst2, mqB]

theorem mq_at (i N h y : PTm n) : Γ ⊢[PRAAx] inst2 mqB i (Zp N h y) ≐ quo N (pw (succ i) h) := by
  rw [inst2_mqB]
  have e1 : Γ ⊢[PRAAx] fstT (fstT (pairT (pairT N h) y)) ≐ N := Prf.fstE (fst_pair _ _)
  have e2 : Γ ⊢[PRAAx] sndT (fstT (pairT (pairT N h) y)) ≐ h := Prf.sndE (fst_pair _ _)
  exact congrAp2 quoF e1 (congrAp2 powF e2 (.eqRefl _))

/-- `(i+1)² ⌊N/(i+1)^h⌋ ≤ N` for `h ≥ 2`. -/
theorem arg_bound_pt {h : PTm n} (hh : Γ ⊢[PRAAx] le two h) (i N : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ i) two * quo N (pw (succ i) h)) N := by
  exact le_trans (mul_le_mul_right _ (pw_le_exp (Common.succ_pos i) hh))
    (Division.mul_quo_le (pw_pos1 i))

theorem two_le_shift {h : PTm n} (hh : Γ ⊢[PRAAx] le two h) : (Γ.map Fm.shift) ⊢[PRAAx] le two (Syn.shift h) := by
  simpa [Fm.shift, Syn.shift] using hh.shift

theorem arg_bound {h : PTm n} (hh : Γ ⊢[PRAAx] le two h) (N y : PTm n) :
    Γ ⊢[PRAAx] ArgBound mqB N (Zp N h y) := by
  refine .allI (.impI ?_)
  rw [shift_Zp]
  exact le_congr (congrMul (.eqRefl _) (mq_at _ _ _ _)).eqSymm (.eqRefl _)
    (arg_bound_pt (two_le_shift hh).wk (var 0) (Syn.shift N))

/-- Lift a pointwise power bound at the explicit quotient to the signed sum. -/
theorem transfer_quotient (tP tN : PTm 2) {h r c : PTm n} (hh : Γ ⊢[PRAAx] le two h)
    (hr : Γ ⊢[PRAAx] le one r) (N y : PTm n)
    (hterm :
      let P := Zp (Syn.shift N) (Syn.shift h) (Syn.shift y)
      let M := quo (Syn.shift N) (pw (succ (var 0)) (Syn.shift h))
      Γ.map Fm.shift ⊢[PRAAx]
        le (pw (absd (inst2 tP (var 0) P) (inst2 tN (var 0) P)) (k4 (Syn.shift r)))
          (Syn.shift c * pw M (succ (two * Syn.shift r)))) :
    Γ ⊢[PRAAx] le (pw (absd (ap2 (sumF tP) N (Zp N h y)) (ap2 (sumF tN) N (Zp N h y))) (two * r))
      (succ c * pw (r8 r) (two * r) * pw N (succ r)) := by
  refine transfer tP tN mqB hr (arg_bound hh N y) (.allI (.impI ?_))
  rw [shift_Zp]
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (congrPw (mq_at _ _ _ _) (.eqRefl _))).eqSymm hterm.wk

/-! ## Instantiating a shifted universal at a term -/

/-- The substitution `0 ↦ t`, `j + 1 ↦ j + 1` fixes shifted terms. -/
theorem subst_cons_shift (t : PTm (n + 1)) (s : PTm n) :
    Syn.subst (Fin.cases t (fun j => var j.succ) : Fin (n + 1) → PTm (n + 1)) (Syn.shift s) = Syn.shift s :=
  subst_repl_shift t s

/-- `∀x φ` gives `φ[0 := t]` in the shifted context, for any term `t` (which may mention `var 0`). -/
theorem allE_shift {φ : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] Fm.all φ) (t : PTm (n + 1)) :
    (Γ.map Fm.shift) ⊢[PRAAx] φ.subst (Fin.cases t (fun j => var j.succ)) := by
  have b := Prf.allE t h.shift
  have e : (φ.subst (up (fun i => var i.succ))).subst (Syn.inst t) = φ.subst (Fin.cases t (fun j => var j.succ)) := by
    rw [Fm.subst_subst]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [e] at b
  exact b

/-- The prefix `A(M, y)` as a body. -/
def AB (a : PTm 2) : PTm 2 := ap2 (sumF (shiftBody a)) (var 0) (var 1)
/-- The prefix `B_h(M)` as a body over `⟨h, y⟩`. -/
def BB (a : PTm 2) : PTm 2 := ap2 (sumF (bpB a)) (var 0) (var 1)

theorem inst2_AB (a : PTm 2) (M y : PTm n) : inst2 (AB a) M y = Apre a M y := by simp [inst2, AB]
theorem inst2_BB (a : PTm 2) (M P : PTm n) : inst2 (BB a) M P = ap2 (sumF (bpB a)) M P := by simp [inst2, BB]

private abbrev PowerBound (sP sN : PTm 2) (y r c M : PTm n) : Fm PTm n :=
  le (pw (absd (inst2 sP M y) (inst2 sN M y)) (k4 r)) (c * pw M (succ (two * r)))

private theorem input_at (sP sN : PTm 2) (y r c : PTm n)
    (H : Γ ⊢[PRAAx] Fm.all (PowerBound sP sN (Syn.shift y) (Syn.shift r) (Syn.shift c) (var 0)))
    (M : PTm (n + 1)) :
    Γ.map Fm.shift ⊢[PRAAx] PowerBound sP sN (Syn.shift y) (Syn.shift r) (Syn.shift c) M := by
  have b := allE_shift H M
  simp only [PowerBound, subst_le, subst_ap2, subst_inst2, PTm.subst_add, PTm.subst_monus, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Fin.cases_zero, subst_cons_shift] at b
  exact b

variable (aP aN : PTm 2)

/-- The input bound `|A(M)|^{4r} ≤ c M^{2r+1}` for every `M`. -/
abbrev InA (y r c : PTm n) : Fm PTm n :=
  Fm.all (le (pw (absd (Apre aP (var 0) (Syn.shift y)) (Apre aN (var 0) (Syn.shift y))) (k4 (Syn.shift r)))
    (Syn.shift c * pw (var 0) (succ (two * Syn.shift r))))

/-- `|B_h(N)|^{2r} ≤ (c+1)(8r)^{2r} N^{r+1}` from `|A(M)|^{4r} ≤ c M^{2r+1}` (`h ≥ 2`, `r ≥ 1`). -/
theorem forward_core {h r c : PTm n} (hh : Γ ⊢[PRAAx] le two h) (hr : Γ ⊢[PRAAx] le one r)
    (y : PTm n) (hA : Γ ⊢[PRAAx] InA aP aN y r c) (N : PTm n) :
    Γ ⊢[PRAAx] le (pw (absd (Bpre aP N h y) (Bpre aN N h y)) (two * r))
      (succ c * pw (r8 r) (two * r) * pw N (succ r)) := by
  have hh1 : Γ ⊢[PRAAx] le one h := le_trans (le_succ_self one) hh
  have tr := transfer_quotient (btB aP) (btB aN) (c := c) hh hr N y (by
    let M := quo (Syn.shift N) (pw (succ (var 0)) (Syn.shift h))
    have hA' := input_at (AB aP) (AB aN) y r c (by simpa only [PowerBound, inst2_AB] using hA) M
    have atPrefix (a : PTm 2) := btB_at (Γ := Γ.map Fm.shift) a (var 0) (Syn.shift N) (Syn.shift h) (Syn.shift y)
    have e := absd_congr (atPrefix aP) (atPrefix aN)
    exact le_congr (congrPw e (.eqRefl _)).eqSymm (.eqRefl _)
      (by simpa only [PowerBound, inst2_AB] using hA'))
  have s1 := prefix_identity aP hh1 N y
  have s2 := prefix_identity aN hh1 N y
  exact le_congr (congrPw (absd_congr s1 s2) (.eqRefl _)) (.eqRefl _) tr

/-! ## The backward transfer `B_h ⇒ A` -/

/-- `μ⁺ + μ⁻ ≤ 1`. -/
theorem mu_sum_le (N d : PTm n) : Γ ⊢[PRAAx] le (muP N d + muN N d) one := by
  let E := eqb (sq N d) zero
  let j := rem (om N d) two
  have h : Γ ⊢[PRAAx] le (eqb j zero + eqb j one) one := by
    refine .orE (eq_or_ne j zero) ?_ ?_
    · have h0 : (j ≐ zero) :: Γ ⊢[PRAAx] j ≐ zero := Prf.hyp0
      have h1 := (congrEqb' h0 (.eqRefl one)).eqTrans (eqb_zero_of_lt (le_refl _))
      ipra_le 0 with -natEq (eqb_of_eq h0) - natEq h1
    · have hn : neg (j ≐ zero) :: Γ ⊢[PRAAx] neg (j ≐ zero) := Prf.hyp0
      ipra_le sl (eqb_le_one j one) with -natEq (eqb_of_ne hn)
  refine le_congr ?_ (one_mul one) (le_mul_mono (eqb_le_one (sq N d) zero) h)
  show Γ ⊢[PRAAx] E * (eqb j zero + eqb j one) ≐ E * eqb j zero + E * eqb j one
  ipra_ring

/-- `|(pb + qc) − (pc + qb)| ≤ |b − c|` for `p + q ≤ 1`. -/
theorem mu_mix {p q b c : PTm n} (hpq : Γ ⊢[PRAAx] le (p + q) one) :
    Γ ⊢[PRAAx] le (absd (p * b + q * c) (p * c + q * b)) (absd b c) := by
  have hq := le_congr (.eqRefl _) (congrMul (.eqRefl q) (absd_symm c b)) (absd_scale (Γ := Γ) q c b)
  refine le_trans (absd_add (p * b) (q * c) (p * c) (q * b)) ?_
  ipra_le sl (absd_scale p b c) + sl hq + sl (mul_le_mul_right (absd b c) hpq)

/-- `B(⌊N/(i+1)^h⌋)` over `0 = i`, `1 = ⟨⟨N, h⟩, y⟩`. -/
def BqB (a : PTm 2) : PTm 2 :=
  ap2 (sumF (bpB a)) (quo (fstT (fstT (var 1))) (pw (succ (var 0)) (sndT (fstT (var 1)))))
    (pairT (sndT (fstT (var 1))) (sndT (var 1)))

/-- `μ⁺(i+1)`, `μ⁻(i+1)` at the prime bound `N + 1`. -/
abbrev mPB : PTm 2 := muP (succ (fstT (fstT (var 1)))) (succ (var 0))
abbrev mNB : PTm 2 := muN (succ (fstT (fstT (var 1)))) (succ (var 0))

/-- The Möbius mixture of two row bodies. -/
abbrev mobiusMix (f g : PTm 2) : PTm 2 := mPB * f + mNB * g

/-- `t⁺ = μ⁺ B⁺ + μ⁻ B⁻` and `t⁻ = μ⁺ B⁻ + μ⁻ B⁺`. -/
def tPB : PTm 2 := mobiusMix (BqB aP) (BqB aN)
def tNB : PTm 2 := mobiusMix (BqB aN) (BqB aP)

theorem BqB_at (a : PTm 2) (i N h y : PTm n) :
    Γ ⊢[PRAAx] inst2 (BqB a) i (Zp N h y) ≐ Bpre a (quo N (pw (succ i) h)) h y := by
  simpa [inst2, BqB, bR] using bR_at (Γ := Γ) a (succ i) N h y

theorem mu_at (i N h y : PTm n) :
    Γ ⊢[PRAAx] (inst2 (mPB : PTm 2) i (Zp N h y) ≐ muP (succ N) (succ i)) ⋏
      (inst2 (mNB : PTm 2) i (Zp N h y) ≐ muN (succ N) (succ i)) := by
  have hP : inst2 (mPB : PTm 2) i (Zp N h y) = muP (succ (fstT (fstT (Zp N h y)))) (succ i) := by simp [inst2]
  have hN : inst2 (mNB : PTm 2) i (Zp N h y) = muN (succ (fstT (fstT (Zp N h y)))) (succ i) := by simp [inst2]
  rw [hP, hN]
  have e1 : Γ ⊢[PRAAx] succ (fstT (fstT (pairT (pairT N h) y))) ≐ succ N :=
    congrSucc (Prf.fstE (fst_pair _ _))
  exact congrMu e1

theorem mobius_row_at {f g : PTm 2} {i N h y X Y : PTm n}
    (hf : Γ ⊢[PRAAx] inst2 f i (Zp N h y) ≐ X) (hg : Γ ⊢[PRAAx] inst2 g i (Zp N h y) ≐ Y) :
    Γ ⊢[PRAAx] inst2 (mobiusMix f g) i (Zp N h y) ≐
      muP (succ N) (succ i) * X + muN (succ N) (succ i) * Y := by
  have mu := mu_at (Γ := Γ) i N h y
  simpa only [mobiusMix, inst2, PTm.subst_add, PTm.subst_mul] using
    congrAdd (congrMul mu.andE₁ hf) (congrMul mu.andE₂ hg)

private theorem mixed_at (i N h y : PTm n) :
    Γ ⊢[PRAAx] inst2 (tPB aP aN) i (Zp N h y) ≐
      muP (succ N) (succ i) * Bpre aP (quo N (pw (succ i) h)) h y +
        muN (succ N) (succ i) * Bpre aN (quo N (pw (succ i) h)) h y :=
  mobius_row_at (BqB_at aP i N h y) (BqB_at aN i N h y)

/-- The input bound `|B_h(M)|^{4r} ≤ c M^{2r+1}` for every `M`. -/
abbrev InB (h y r c : PTm n) : Fm PTm n :=
  Fm.all (le (pw (absd (Bpre aP (var 0) (Syn.shift h) (Syn.shift y)) (Bpre aN (var 0) (Syn.shift h) (Syn.shift y)))
    (k4 (Syn.shift r))) (Syn.shift c * pw (var 0) (succ (two * Syn.shift r))))

/-- Remove the zero-index term of an arbitrary weighted row. -/
theorem weighted_row_shift (R w : PTm 2) (N h y : PTm n) :
    Γ ⊢[PRAAx] RSg R w N h y ≐ ap2 (sumF (shiftBody (rBg R w))) N (Zp N h y) := by
  refine (sum_shift _ _ _).eqTrans ((congrAdd ?_ (.eqRefl _)).eqTrans (zero_add _))
  rw [inst2_rBg]
  exact mul_eq_zero_of_left (mul_eq_zero_of_left sg_zero)

theorem weighted_row_succ (R w : PTm 2) (i P : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftBody (rBg R w)) i P ≐ inst2 w (succ i) P * inst2 R (succ i) P := by
  rw [inst2_shiftBody, inst2_rBg]
  exact congrMul ((congrMul (sg_succ _) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)

/-- `R_w(N) = Σ_{i<N} sg(i+1) w(i+1) B_h(⌊N/(i+1)^h⌋)` (the term `d = 0` vanishes). -/
theorem rs_shift (a w : PTm 2) (N h y : PTm n) :
    Γ ⊢[PRAAx] RS a w N h y ≐ ap2 (sumF (shiftBody (rB a w))) N (Zp N h y) :=
  weighted_row_shift (bR a) w N h y

theorem rB_succ (a w : PTm 2) (i N h y : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftBody (rB a w)) i (Zp N h y) ≐ inst2 w (succ i) (Zp N h y) * Bpre a (quo N (pw (succ i) h)) h y :=
  (weighted_row_succ (bR a) w i _).eqTrans (congrMul (.eqRefl _) (bR_at a (succ i) N h y))

theorem inst2_wP_succ (i N h y : PTm n) :
    Γ ⊢[PRAAx] (inst2 (wP : PTm 2) (succ i) (Zp N h y) ≐ muP (succ N) (succ i)) ⋏
      (inst2 (wN : PTm 2) (succ i) (Zp N h y) ≐ muN (succ N) (succ i)) := by
  simpa [inst2] using mu_at (Γ := Γ) i N h y

/-- Sum the Möbius mixture of two rows using the weighted row sums. -/
theorem mobius_row_sum (f g : PTm 2) (N h y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (mobiusMix (shiftBody f) (shiftBody g))) N (Zp N h y) ≐
      RSg f wP N h y + RSg g wN N h y := by
  refine (sum_add2 (shiftBody (rBg f wP)) (shiftBody (rBg g wN)) _ (.allI (.impI ?_))).eqTrans
    (congrAdd (weighted_row_shift f wP N h y).eqSymm (weighted_row_shift g wN N h y).eqSymm)
  rw [shift_Zp]
  have w := inst2_wP_succ (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift)
    (var 0) (Syn.shift N) (Syn.shift h) (Syn.shift y)
  refine (mobius_row_at (.eqRefl _) (.eqRefl _)).eqTrans (congrAdd ?_ ?_).eqSymm
  · simpa only [inst2_shiftBody] using
      (weighted_row_succ f wP _ _).eqTrans (congrMul w.andE₁ (.eqRefl _))
  · simpa only [inst2_shiftBody] using
      (weighted_row_succ g wN _ _).eqTrans (congrMul w.andE₂ (.eqRefl _))

private theorem BqB_shift (a : PTm 2) : BqB a = shiftBody (bR a) := by
  simp [BqB, shiftBody, bR]

/-- `Σ_{i<N} t⁺ = R_{μ⁺}(a⁺) + R_{μ⁻}(a⁻)` and `Σ_{i<N} t⁻ = R_{μ⁺}(a⁻) + R_{μ⁻}(a⁺)`. -/
theorem t_sums (N h y : PTm n) :
    Γ ⊢[PRAAx] (ap2 (sumF (tPB aP aN)) N (Zp N h y) ≐ RS aP wP N h y + RS aN wN N h y) ⋏
      (ap2 (sumF (tNB aP aN)) N (Zp N h y) ≐ RS aN wP N h y + RS aP wN N h y) := by
  rw [tPB, tNB, BqB_shift, BqB_shift]
  exact .andI (mobius_row_sum (bR aP) (bR aN) N h y) (mobius_row_sum (bR aN) (bR aP) N h y)

/-- The two mixed rows contain the same contribution from the negative weights. -/
theorem inversion_absd {X Y pP pN nP nN A B : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ pP + nN) (hY : Γ ⊢[PRAAx] Y ≐ pN + nP)
    (hP : Γ ⊢[PRAAx] pP ≐ nP + A) (hN : Γ ⊢[PRAAx] pN ≐ nN + B) :
    Γ ⊢[PRAAx] absd X Y ≐ absd A B := by
  have eP : Γ ⊢[PRAAx] X ≐ A + (nP + nN) :=
    hX.eqTrans ((congrAdd hP (.eqRefl _)).eqTrans (by ipra_ring))
  have eN : Γ ⊢[PRAAx] Y ≐ B + (nP + nN) :=
    hY.eqTrans ((congrAdd hN (.eqRefl _)).eqTrans (by ipra_ring))
  exact (absd_congr eP eN).eqTrans (congrAdd (monus_add_add _ _ _) (monus_add_add _ _ _))

/-- `|A(N)|^{2r} ≤ (c+1)(8r)^{2r} N^{r+1}` from `|B_h(M)|^{4r} ≤ c M^{2r+1}` (`h ≥ 2`, `r ≥ 1`). -/
theorem backward_core {h r c : PTm n} (hh : Γ ⊢[PRAAx] le two h) (hr : Γ ⊢[PRAAx] le one r)
    (y : PTm n) (hB : Γ ⊢[PRAAx] InB aP aN h y r c) (N : PTm n) :
    Γ ⊢[PRAAx] le (pw (absd (Apre aP N y) (Apre aN N y)) (two * r))
      (succ c * pw (r8 r) (two * r) * pw N (succ r)) := by
  have hh1 : Γ ⊢[PRAAx] le one h := le_trans (le_succ_self one) hh
  have tr := transfer_quotient (tPB aP aN) (tNB aP aN) (c := c) hh hr N y (by
    let M := quo (Syn.shift N) (pw (succ (var 0)) (Syn.shift h))
    have hB' := input_at (BB aP) (BB aN) (pairT h y) r c
      (by simpa only [PowerBound, inst2_BB, shift_pairT] using hB) M
    have ep := mixed_at (Γ := Γ.map Fm.shift) aP aN (var 0) (Syn.shift N) (Syn.shift h) (Syn.shift y)
    have en := mixed_at (Γ := Γ.map Fm.shift) aN aP (var 0) (Syn.shift N) (Syn.shift h) (Syn.shift y)
    have mix := mu_mix (Γ := Γ.map Fm.shift) (b := Bpre aP M (Syn.shift h) (Syn.shift y))
      (c := Bpre aN M (Syn.shift h) (Syn.shift y)) (mu_sum_le (succ (Syn.shift N)) (succ (var 0)))
    refine le_congr (congrPw (absd_congr ep en) (.eqRefl _)).eqSymm (.eqRefl _) (le_trans (pw_le_pw _ mix) ?_)
    simpa only [PowerBound, inst2_BB, shift_pairT] using hB')
  have ts := t_sums aP aN (Γ := Γ) N h y
  have e := inversion_absd ts.andE₁ ts.andE₂ (inversion aP hh1 N y) (inversion aN hh1 N y)
  exact le_congr (congrPw e (.eqRefl _)) (.eqRefl _) tr

/-! ## The growth sentences and their equivalence -/

/-- `|S(N)|^{2(k+1)} ≤ c N^{k+2}` for the signed sequence `S = s⁺ − s⁻` with parameter `x`. -/
abbrev Mat (sP sN : PTm 2) (x k c N : PTm n) : Fm PTm n :=
  le (pw (absd (inst2 sP N x) (inst2 sN N x)) (two * succ k)) (c * pw N (succ (succ k)))

theorem subst_Mat {m : ℕ} (σ : Fin n → PTm m) (sP sN : PTm 2) (x k c N : PTm n) :
    (Mat sP sN x k c N).subst σ = Mat sP sN (Syn.subst σ x) (Syn.subst σ k) (Syn.subst σ c) (Syn.subst σ N) := by
  simp [Mat, subst_le, subst_ap2, subst_inst2]

/-- The growth statement `∀k ∃c ∀N |S(N)|^{2(k+1)} ≤ c N^{k+2}`. -/
abbrev GrowthS (sP sN : PTm 2) (x : PTm n) : Fm PTm n :=
  Fm.all (Fm.ex (Fm.all (Mat sP sN (Syn.shift (Syn.shift (Syn.shift x))) (var 2) (var 1) (var 0))))

/-! Substitution at the three bound variables. -/

theorem up3_v0 {a b : ℕ} (σ : Fin a → PTm b) : Syn.subst (up (up (up σ))) (var 0 : PTm (a + 3)) = var 0 := rfl
theorem up3_v1 {a b : ℕ} (σ : Fin a → PTm b) : Syn.subst (up (up (up σ))) (var 1 : PTm (a + 3)) = var 1 := rfl
theorem up3_v2 {a b : ℕ} (σ : Fin a → PTm b) : Syn.subst (up (up (up σ))) (var 2 : PTm (a + 3)) = var 2 := rfl
theorem up2_v0 {a b : ℕ} (σ : Fin (a + 1) → PTm b) : Syn.subst (up (up σ)) (var 0 : PTm (a + 3)) = var 0 := rfl
theorem up2_v1 {a b : ℕ} (σ : Fin (a + 1) → PTm b) : Syn.subst (up (up σ)) (var 1 : PTm (a + 3)) = var 1 := rfl
theorem up2_v2 {a b : ℕ} (σ : Fin (a + 1) → PTm b) :
    Syn.subst (up (up σ)) (var 2 : PTm (a + 3)) = Syn.shift (Syn.shift (σ 0)) := rfl
theorem up1_v0 {a b : ℕ} (σ : Fin (a + 2) → PTm b) : Syn.subst (up σ) (var 0 : PTm (a + 3)) = var 0 := rfl
theorem up1_v1 {a b : ℕ} (σ : Fin (a + 2) → PTm b) : Syn.subst (up σ) (var 1 : PTm (a + 3)) = Syn.shift (σ 0) := rfl
theorem up1_v2 {a b : ℕ} (σ : Fin (a + 2) → PTm b) : Syn.subst (up σ) (var 2 : PTm (a + 3)) = Syn.shift (σ 1) := rfl
theorem inst_v0 {a : ℕ} (t : PTm a) : (Syn.inst t : Fin (a + 1) → PTm a) 0 = t := rfl
theorem inst_v1 {a : ℕ} (t : PTm (a + 1)) : (Syn.inst t : Fin (a + 2) → PTm (a + 1)) 1 = var 0 := rfl

/-- The output constant `(c+1)(8r)^{2r}` at `r = k+1`. -/
abbrev Cout (k c : PTm n) : PTm n := succ c * pw (r8 (succ k)) (two * succ k)

/-- The exponents of the input at `k' = 2k+1` are those of `r = k+1` at `4r`, `2r+1`. -/
theorem exps (k : PTm n) :
    (Γ ⊢[PRAAx] two * succ (succ (two * k)) ≐ k4 (succ k)) ∧
      (Γ ⊢[PRAAx] succ (succ (succ (two * k))) ≐ succ (two * succ k)) :=
  ⟨by ipra_ring, by ipra_ring⟩

theorem upf_one {a b : ℕ} (σ : Fin (a + 1) → PTm b) : (up σ : Fin (a + 2) → PTm (b + 1)) 1 = Syn.shift (σ 0) := rfl
theorem upf_two {a b : ℕ} (σ : Fin (a + 2) → PTm b) : (up σ : Fin (a + 3) → PTm (b + 1)) 2 = Syn.shift (σ 1) := rfl
theorem subst_sh {a : ℕ} (u : PTm a) : Syn.subst (fun i => var i.succ) u = Syn.shift u := rfl

private theorem shift_doubled_index (k : PTm n) :
    Syn.shift (succ (two * k)) = succ (two * Syn.shift k) := by simp [Syn.shift]

private theorem input_matrix {sP sN : PTm 2} (x k c : PTm n)
    (H : Γ ⊢[PRAAx] Fm.all (Mat sP sN (Syn.shift x) (Syn.shift (succ (two * k))) (Syn.shift c) (var 0))) :
    Γ ⊢[PRAAx] Fm.all (PowerBound sP sN (Syn.shift x) (Syn.shift (succ k)) (Syn.shift c) (var 0)) := by
  refine .allI ?_
  have b := H.allOpen
  rw [shift_doubled_index] at b
  rw [shift_succ'']
  have e := exps (Γ := Γ.map Fm.shift) (Syn.shift k)
  exact le_congr (congrPw (.eqRefl _) e.1) (congrMul (.eqRefl _) (congrPw (.eqRefl _) e.2)) b

/-- Read the growth matrix at `2k + 1` as a power-transfer input at `r = k + 1`. -/
theorem inA_of_matrix (aP aN : PTm 2) {y k c : PTm n}
    (H : Γ ⊢[PRAAx] Fm.all (Mat (AB aP) (AB aN) (Syn.shift y) (Syn.shift (succ (two * k)))
      (Syn.shift c) (var 0))) :
    Γ ⊢[PRAAx] InA aP aN y (succ k) c := by
  simpa only [PowerBound, inst2_AB] using input_matrix y k c H

/-- The forward core in the matrix form of the sentences. -/
theorem forward_mat (aP aN : PTm 2) {h k c : PTm n} (hh : Γ ⊢[PRAAx] le two h) (y : PTm n)
    (hA : Γ ⊢[PRAAx] Fm.all (Mat (AB aP) (AB aN) (Syn.shift y) (Syn.shift (succ (two * k))) (Syn.shift c) (var 0)))
    (N : PTm n) : Γ ⊢[PRAAx] Mat (BB aP) (BB aN) (pairT h y) k (Cout k c) N := by
  have hr : Γ ⊢[PRAAx] le one (succ k) := Common.one_le_succ k
  simpa only [Mat, inst2_BB] using forward_core aP aN hh hr y (inA_of_matrix aP aN hA) N

/-- `∀k ∃c φ(k, c) ⟶ ∀k ∃c ψ(k, c)`: for a fresh `k` the hypothesis is used at `E(k)`, and its witness `c` gives
the witness `C(k, c)`. -/
theorem all_ex_imp_at {φ ψ : Fm PTm (n + 2)} (E : PTm (n + 1)) (C : PTm (n + 2))
    (H : ((φ.subst (up (up fun i => var i.succ))).subst (up (Syn.inst E)) :: (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx]
      (ψ.subst (up fun i => var i.succ)).subst (Syn.inst C)) :
    Γ ⊢[PRAAx] Fm.all (Fm.ex φ) ⟶ Fm.all (Fm.ex ψ) :=
  .impI (.allI (.exE (Prf.allE E (Prf.hyp0 (Γ := Γ) (φ := Fm.all (Fm.ex φ))).shift)
    (.exI C (H.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))))))

/-- `all_ex_imp_at` with the hypothesis used at the same `k`. -/
theorem all_ex_imp {φ ψ : Fm PTm (n + 2)} (C : PTm (n + 2))
    (H : (φ :: (Γ.map Fm.shift).map Fm.shift) ⊢[PRAAx] (ψ.subst (up fun i => var i.succ)).subst (Syn.inst C)) :
    Γ ⊢[PRAAx] Fm.all (Fm.ex φ) ⟶ Fm.all (Fm.ex ψ) :=
  .impI (.allI (.exE (Prf.hyp0 (Γ := Γ) (φ := Fm.all (Fm.ex φ))).allOpen
    (.exI C (H.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))))))

/-- Shift a universally quantified growth bound into an extended context. -/
theorem shift_mat_all {sP sN : PTm 2} {x k c : PTm n}
    (H : Γ ⊢[PRAAx] Fm.all (Mat sP sN (Syn.shift x) (Syn.shift k) (Syn.shift c) (var 0))) :
    Γ.map Fm.shift ⊢[PRAAx] Fm.all (Mat sP sN (Syn.shift (Syn.shift x)) (Syn.shift (Syn.shift k))
      (Syn.shift (Syn.shift c)) (var 0)) := by
  have H' := H.shift
  simp only [Fm.shift, Fm.subst_all, subst_Mat, subst_up_shift_pal, Syn.up_zero, Syn.subst_var, subst_sh] at H'
  exact H'

private theorem shift_Cout (k c : PTm n) :
    Syn.shift (Cout k c) = Cout (Syn.shift k) (Syn.shift c) := by simp [Syn.shift]

/-- One `∀N` of the forward direction, with the binder forms as equations. -/
theorem forward_all (aP aN : PTm 2) {y h k c : PTm n} {K C X K' C' : PTm (n + 1)}
    (hK : K = Syn.shift (succ (two * k))) (hC : C = Syn.shift c) (hX : X = Syn.shift (pairT h y))
    (hK' : K' = Syn.shift k) (hC' : C' = Syn.shift (Cout k c)) (hh : Γ ⊢[PRAAx] le two h)
    (H : Γ ⊢[PRAAx] Fm.all (Mat (AB aP) (AB aN) (Syn.shift y) K C (var 0))) :
    Γ ⊢[PRAAx] Fm.all (Mat (BB aP) (BB aN) X K' C' (var 0)) := by
  subst hK hC hX hK' hC'
  refine .allI ?_
  have H1 := shift_mat_all H
  rw [shift_doubled_index k] at H1
  rw [shift_pairT, shift_Cout]
  exact forward_mat aP aN (two_le_shift hh) (Syn.shift y) H1 (var 0)

/-- `thm:powerdivisor`, `A ⇒ B_h`: the growth statement of `A` gives that of `B_h` (`h ≥ 2`). -/
theorem growth_forward (aP aN : PTm 2) {h : PTm n} (hh : Γ ⊢[PRAAx] le two h) (y : PTm n) :
    Γ ⊢[PRAAx] GrowthS (AB aP) (AB aN) y ⟶ GrowthS (BB aP) (BB aN) (pairT h y) := by
  refine all_ex_imp_at (succ (two * var 0)) (Cout (var 1) (var 0)) ?_
  simp only [Fm.subst_all, subst_Mat, inst_v0, subst_up_shift_pal, Syn.subst_inst_shift, Syn.up_zero, upf_one, upf_two,
    Syn.subst_var, subst_sh, Fin.succ_zero_eq_one, Syn.shift_var, Syn.up_succ, Syn.inst_succ]
  exact forward_all aP aN (y := Syn.shift (Syn.shift y)) (h := Syn.shift (Syn.shift h)) (k := var 1) (c := var 0)
    (by simp [Syn.shift]) (by simp [Syn.shift]) (by simp [Syn.shift]) (by simp [Syn.shift]) (by simp [Syn.shift])
    (two_le_shift (two_le_shift hh)).wk Prf.hyp0

/-- The backward core in the matrix form of the sentences. -/
theorem backward_mat (aP aN : PTm 2) {h k c : PTm n} (hh : Γ ⊢[PRAAx] le two h) (y : PTm n)
    (hB : Γ ⊢[PRAAx] Fm.all (Mat (BB aP) (BB aN) (pairT (Syn.shift h) (Syn.shift y)) (Syn.shift (succ (two * k)))
      (Syn.shift c) (var 0)))
    (N : PTm n) : Γ ⊢[PRAAx] Mat (AB aP) (AB aN) y k (Cout k c) N := by
  have hr : Γ ⊢[PRAAx] le one (succ k) := Common.one_le_succ k
  have hB' := input_matrix (pairT h y) k c (sP := BB aP) (sN := BB aN) (by simpa only [shift_pairT] using hB)
  simp only [PowerBound, inst2_BB, shift_pairT] at hB'
  simpa only [Mat, inst2_AB] using backward_core aP aN hh hr y hB' N

/-- One `∀N` of the backward direction, with the binder forms as equations. -/
theorem backward_all (aP aN : PTm 2) {y h k c : PTm n} {X K C X' K' C' : PTm (n + 1)}
    (hX : X = Syn.shift (pairT h y)) (hK : K = Syn.shift (succ (two * k))) (hC : C = Syn.shift c)
    (hX' : X' = Syn.shift y) (hK' : K' = Syn.shift k) (hC' : C' = Syn.shift (Cout k c)) (hh : Γ ⊢[PRAAx] le two h)
    (H : Γ ⊢[PRAAx] Fm.all (Mat (BB aP) (BB aN) X K C (var 0))) :
    Γ ⊢[PRAAx] Fm.all (Mat (AB aP) (AB aN) X' K' C' (var 0)) := by
  subst hX hK hC hX' hK' hC'
  refine .allI ?_
  have H1 := shift_mat_all H
  rw [shift_doubled_index k, shift_pairT, shift_pairT] at H1
  rw [shift_Cout]
  exact backward_mat aP aN (two_le_shift hh) (Syn.shift y) H1 (var 0)

/-- `thm:powerdivisor`, `B_h ⇒ A`: the growth statement of `B_h` gives that of `A` (`h ≥ 2`). -/
theorem growth_backward (aP aN : PTm 2) {h : PTm n} (hh : Γ ⊢[PRAAx] le two h) (y : PTm n) :
    Γ ⊢[PRAAx] GrowthS (BB aP) (BB aN) (pairT h y) ⟶ GrowthS (AB aP) (AB aN) y := by
  refine all_ex_imp_at (succ (two * var 0)) (Cout (var 1) (var 0)) ?_
  simp only [Fm.subst_all, subst_Mat, inst_v0, subst_up_shift_pal, Syn.subst_inst_shift, Syn.up_zero, upf_one, upf_two,
    Syn.subst_var, subst_sh, Fin.succ_zero_eq_one, Syn.shift_var, Syn.up_succ, Syn.inst_succ]
  exact backward_all aP aN (y := Syn.shift (Syn.shift y)) (h := Syn.shift (Syn.shift h)) (k := var 1) (c := var 0)
    (by simp [Syn.shift]) (by simp [Syn.shift]) (by simp [Syn.shift]) (by simp [Syn.shift]) (by simp [Syn.shift])
    (by simp [Syn.shift]) (two_le_shift (two_le_shift hh)).wk Prf.hyp0

/-- `thm:powerdivisor` (one exponent `h ≥ 2`, arbitrary signed coefficients `a = a⁺ − a⁻`): in iPRA,
`(∀k ∃c ∀N |A(N)|^{2(k+1)} ≤ c N^{k+2}) ↔ (∀k ∃c ∀N |B_h(N)|^{2(k+1)} ≤ c N^{k+2})`, with the explicit witness
`C_r(c) = (c+1)(8r)^{2r}` from the input witness at `2r`, `r = k + 1`, in both directions. -/
theorem growth_iff (aP aN : PTm 2) {h : PTm n} (hh : Γ ⊢[PRAAx] le two h) (y : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (GrowthS (AB aP) (AB aN) y) (GrowthS (BB aP) (BB aN) (pairT h y)) :=
  .andI (growth_forward aP aN hh y) (growth_backward aP aN hh y)

end LeanProofs.IPRA.AnalyticNumberTheory.PowerDivisorGrowth

export_ipra AnalyticNumberTheory.PowerDivisorGrowth (InA)
