import IPRADerivations.AnalyticNumberTheory.PhiEvenPow
import IPRADerivations.Foundations.StrongInduction

/-!
# The Euler product for `φ`

Packet: `analytic-number-theory/von_mangoldt_totient_ipra_2026-11-15`, Theorem `thm:phi-product`
(second part), in its denominator-cleared form:
`φ(n) · ∏_{p ∣ n} p = n · ∏_{p ∣ n} (p − 1)`.

With `e(q, n) = [q prime][q ∣ n]` and `∏_F(n) = ∏_{q ≤ n} F(q)^{e(q, n)}`:

* `peelE`: for a prime `p`, `n = p^a m`, `a ≥ 1`, `p ∤ m`: `e(q, n) = e(q, m) + [q = p]`;
* `pp_peel`: `∏_F(p^a m) = ∏_F(m) · F(p)` (a delta product, `MultiSums.prod2_delta`);
* the theorem by strong induction on `n`, peeling `p = lpf(n)` with `Valuation`:
  `φ(p^a) · p = p^a (p − 1)` and `φ(p^a m) = φ(p^a) φ(m)`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg sg_zero sg_succ)
open LeanProofs.IPRA.Combinatorics.Binomial (pos_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody inst2_tot coprime_pow totient_prime_power_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (congrEqb rem_one)
open LeanProofs.IPRA.AnalyticNumberTheory.GcdFiber (eqb_iff shift_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (shift_eq' shift_mul')
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation
open LeanProofs.IPRA.AnalyticNumberTheory.PhiEvenPow (isP_congr p_dvd_n shift_pw' shift_rpos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The prime-divisor indicator -/

/-- `e(q, n) = [q prime][q ∣ n]`, over `0 = q`, `1 = n`. -/
abbrev eB : PTm 2 := isP (var 0) * eqb (rem (var 1) (var 0)) zero

theorem inst2_e (q N : PTm n) : inst2 eB q N = isP q * eqb (rem N q) zero := by simp [inst2]

theorem eqb_comm' (a b : PTm n) : Γ ⊢[PRAAx] eqb a b ≐ eqb b a := by
  unfold eqb; exact congrMonus (.eqRefl _) (add_comm _ _)

section Peel

variable {p a m : PTm n} (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
  (hrm : Γ ⊢[PRAAx] rem m p ≐ succ (pred (rem m p)))
include hp ha hrm

theorem peelE (q : PTm n) : Γ ⊢[PRAAx] inst2 eB q (pw p a * m) ≐ inst2 eB q m + eqb q p := by
  rw [inst2_e, inst2_e]
  refine .orE (isP_01 q) ?_ ?_
  · have hI : ((isP q ≐ zero) :: Γ) ⊢[PRAAx] isP q ≐ zero := Prf.hyp0
    have hE : ((isP q ≐ zero) :: Γ) ⊢[PRAAx] eqb q p ≐ zero := by
      refine eqb_of_ne (.impI (succ_ne_zero' _ (a := zero) ?_))
      exact (isP_of_prime hp.wk.wk).eqSymm.eqTrans ((isP_congr Prf.hyp0).eqSymm.eqTrans hI.wk)
    refine (congrMul hI (.eqRefl _)).eqTrans ((zero_mul _).eqTrans ?_)
    refine .eqTrans ?_ (congrAdd (mul_eq_zero_of_left hI) hE).eqSymm
    exact (add_zero _).eqSymm
  · have hI : ((isP q ≐ one) :: Γ) ⊢[PRAAx] isP q ≐ one := Prf.hyp0
    refine .orE (eq_or_ne q p) ?_ ?_
    · have hqp : ((q ≐ p) :: (isP q ≐ one) :: Γ) ⊢[PRAAx] q ≐ p := Prf.hyp0
      have hDn := eqb_of_eq ((congrAp2 remF (.eqRefl _) hqp).eqTrans (p_dvd_n (m := m) hp.wk.wk ha.wk.wk))
      have hDm : ((q ≐ p) :: (isP q ≐ one) :: Γ) ⊢[PRAAx] eqb (rem m q) zero ≐ zero :=
        eqb_of_ne (.impI (succ_ne_zero' _ (hrm.wk.wk.wk.eqSymm.eqTrans
          ((congrAp2 remF (.eqRefl _) hqp.wk).eqSymm.eqTrans Prf.hyp0))))
      refine (congrMul hI.wk hDn).eqTrans ((one_mul _).eqTrans ?_)
      refine .eqTrans ?_ (congrAdd ((congrMul hI.wk hDm).eqTrans (mul_zero _)) (eqb_of_eq hqp)).eqSymm
      exact (zero_add _).eqSymm
    · have hq := (prime_of_isP hI).wk (ψ := neg (q ≐ p))
      have hq1 := prime_eq_succ_pred hq
      have gq := coprime_pow hq1 (gcd_distinct_primes hq hp.wk.wk Prf.hyp0) a
      have hD : ((neg (q ≐ p)) :: (isP q ≐ one) :: Γ) ⊢[PRAAx] eqb (rem (pw p a * m) q) zero ≐ eqb (rem m q) zero := by
        refine eqb_iff (.impI (gauss hq1.wk gq.wk Prf.hyp0)) (.impI ?_)
        exact dvd_congr (mul_comm _ _) (dvd_mul' hq1.wk (pw p a) Prf.hyp0)
      exact (congrMul (.eqRefl _) hD).eqTrans ((add_zero _).eqSymm.eqTrans
        (congrAdd (.eqRefl _) (eqb_of_ne Prf.hyp0).eqSymm))

end Peel

/-! ## Prime-indexed products -/

alias mul_one' := Common.mul_one_right

/-- `F(q)^{e(q, n)}`, over `0 = q`, `1 = n`. -/
abbrev pB (F : PTm 2) : PTm 2 := pw F eB

/-- `∏_{q ≤ n} F(q)^{e(q, n)}`. -/
abbrev PP (F : PTm 2) (N : PTm n) : PTm n := ap2 (prodF (pB F)) (succ N) N

theorem inst2_pB (F : PTm 2) (q N : PTm n) : inst2 (pB F) q N = pw (inst2 F q N) (inst2 eB q N) := by
  simp [inst2]

theorem e_far {m : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (k : PTm n) :
    Γ ⊢[PRAAx] inst2 eB (succ m + k) m ≐ zero := by
  rw [inst2_e]
  have hlt : Γ ⊢[PRAAx] lt m (succ m + k) := le_add_right _ _
  have hQ := Common.pos_of_one_le (le_trans (Common.one_le_succ m) hlt)
  have hr := Prf.andE₂ (Division.div_mod_of_lt hQ hlt)
  exact mul_eq_zero_of_right ((congrEqb hr (.eqRefl _)).eqTrans (eqb_zero_of_gt (Common.one_le_of_pos hm)))

theorem prod_extend (F : PTm 2) {m : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (k : PTm n) :
    Γ ⊢[PRAAx] ap2 (prodF (pB F)) (succ m + k) m ≐ ap2 (prodF (pB F)) (succ m) m := by
  have hall : Γ ⊢[PRAAx] Fm.all (ap2 (prodF (pB F)) (succ (Syn.shift m) + var 0) (Syn.shift m) ≐
      ap2 (prodF (pB F)) (succ (Syn.shift m)) (Syn.shift m)) := by
    ipra_qfind (trivial) [subst_ap2, Syn.subst_shift, Syn.repl_succ]
    · exact congrAp2 (prodF (pB F)) (add_zero _) (.eqRefl _)
    · refine (congrAp2 (prodF (pB F)) (add_succ _ _) (.eqRefl _)).eqTrans ((prod_succ _ _ _).eqTrans ?_)
      refine (congrMul Prf.hyp0 ?_).eqTrans (mul_one' _)
      change _ ⊢[PRAAx] inst2 (pB F) (succ (Syn.shift m) + var 0) (Syn.shift m) ≐ one
      rw [inst2_pB]
      exact (congrAp2 powF (e_far (shift_pos hm).wk _) (.eqRefl _)).eqTrans (pw_zero _)
  have h := Prf.allE k hall
  simp only [Fm.subst_eq, subst_ap2, PTm.subst_add, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift,
    ConciseIPRA.PTm.subst_succ] at h
  exact h

theorem inst3_sub2 (G : PTm 2) (j c x : PTm n) : inst3 (Syn.subst ![var 0, var 2] G) j c x = inst2 G j x :=
  inst3_ignore_parameter G j c x

theorem inst3_mul' (A B : PTm 3) (j c x : PTm n) : inst3 (A * B) j c x = inst3 A j c x * inst3 B j c x := by
  simp only [inst3, PTm.subst_mul]

private abbrev peelPrefix (F : PTm 2) : PTm 3 :=
  Syn.subst ![var 0, fstT (var 2)] (pB F)

private abbrev peelFactor (F : PTm 2) : PTm 3 :=
  Syn.subst ![var 0, var 1, sndT (var 2)] (deltaBody F)

private theorem inst3_peelPrefix (F : PTm 2) (j c x : PTm n) :
    inst3 (peelPrefix F) j c x = inst2 (pB F) j (fstT x) := by
  simp only [inst3, inst2, peelPrefix, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp

private theorem inst3_peelFactor (F : PTm 2) (j c x : PTm n) :
    inst3 (peelFactor F) j c x = inst3 (deltaBody F) j c (sndT x) := by
  simp only [inst3, peelFactor, Syn.subst_subst]; congr 1; funext k; fin_cases k <;> simp

/-- A pointwise split into the old factors and a delta factor at `p` gives the corresponding product split. -/
theorem pp_peel_of_split (F : PTm 2) {p a m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
    (h : (lt (var 0) (Syn.shift (succ (pw p a * m))) :: Γ.map Fm.shift) ⊢[PRAAx]
      inst2 (pB F) (var 0) (Syn.shift (pw p a * m)) ≐
        inst2 (pB F) (var 0) (Syn.shift m) *
          inst3 (deltaBody F) (var 0) (Syn.shift p) (Syn.shift (pw p a * m))) :
    Γ ⊢[PRAAx] PP F (pw p a * m) ≐ PP F m * inst2 F p (pw p a * m) := by
  let N := pw p a * m
  have hP := pw_pos' (prime_eq_succ_pred hp) a
  have hlt := Order.lt_succ_of_le (dvd_le' (prime_eq_succ_pred hp) (p_dvd_n (m := m) hp ha) (pos_mul hP hm))
  have e : Γ ⊢[PRAAx] succ N ≐ succ m + pred (pw p a) * m := by
    dsimp only [N]
    ipra_lc 𝔞 m * natEq hP
  have hs : Syn.shift (pairT m N) = pairT (Syn.shift m) (Syn.shift N) := by simp [Syn.shift]
  refine (Permutation.prod2_eq_prod (pB F) (succ N) p N).eqSymm.eqTrans ?_
  refine (prod2_congr_bounded _ (peelPrefix F * peelFactor F) p N p (pairT m N) _
    (.allI (.impI ?_))).eqTrans ?_
  · rw [inst3_sub2, inst3_mul', inst3_peelPrefix, inst3_peelFactor, hs]
    exact h.eqTrans (congrMul (congrInst2 (pB F) (.eqRefl _) (fst_pair _ _).eqSymm)
      (congrInst3 (deltaBody F) (.eqRefl _) (.eqRefl _) (snd_pair _ _).eqSymm))
  refine (prod2_mul _ _ (succ N) p (pairT m N)).eqTrans (congrMul ?_ ?_)
  · refine (prod2_congr_bounded _ (Syn.subst ![var 0, var 2] (pB F)) p (pairT m N) p m _
      (.allI (.impI ?_))).eqTrans ?_
    · rw [inst3_peelPrefix, inst3_sub2, hs]
      exact congrInst2 (pB F) (.eqRefl _) (fst_pair _ _)
    · exact (Permutation.prod2_eq_prod (pB F) (succ N) p m).eqTrans
        ((congrAp2 (prodF (pB F)) e (.eqRefl _)).eqTrans (prod_extend F hm _))
  · refine (prod2_congr_bounded _ (deltaBody F) p (pairT m N) p N _ (.allI (.impI ?_))).eqTrans
      (prod2_delta F hlt)
    rw [inst3_peelFactor, hs]
    exact congrInst3 (deltaBody F) (.eqRefl _) (.eqRefl _) (snd_pair _ _)

section PP

variable {p a m : PTm n} (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
  (hrm : Γ ⊢[PRAAx] rem m p ≐ succ (pred (rem m p))) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
include hp ha hrm hm

/-- `∏_F(p^a m) = ∏_F(m) · F(p)` for a base `F` not depending on the parameter. -/
theorem pp_peel (F : PTm 2) (hF : ∀ {k : ℕ} (q x y : PTm k), inst2 F q x = inst2 F q y) :
    Γ ⊢[PRAAx] PP F (pw p a * m) ≐ PP F m * inst2 F p m := by
  refine (pp_peel_of_split F hp ha hm ?_).eqTrans ?_
  · rw [inst3_delta, inst2_pB, inst2_pB, hF _ (Syn.shift (pw p a * m)) (Syn.shift m), shift_mul', shift_pw']
    exact (congrAp2 powF ((peelE (prime_shift hp).wk (shift_pos ha).wk (shift_rpos hrm).wk (var 0)).eqTrans
      (congrAdd (.eqRefl _) (eqb_comm' _ _))) (.eqRefl _)).eqTrans (pw_add _ _ _)
  · rw [hF p (pw p a * m) m]
    exact .eqRefl _

end PP

/-- The bases `q` and `q − 1`. -/
abbrev F₁ : PTm 2 := var 0
abbrev F₂ : PTm 2 := monus (var 0) one

theorem hF₁ {k : ℕ} (q x y : PTm k) : inst2 F₁ q x = inst2 F₁ q y := by simp [inst2]
theorem hF₂ {k : ℕ} (q x y : PTm k) : inst2 F₂ q x = inst2 F₂ q y := by simp [inst2]
theorem inst2_F₁ (q x : PTm n) : inst2 F₁ q x = q := by simp [inst2]
theorem inst2_F₂ (q x : PTm n) : inst2 F₂ q x = monus q one := by simp [inst2]

/-! ## Small cases -/

theorem isP_zero : Γ ⊢[PRAAx] isP (zero : PTm n) ≐ zero :=
  mul_eq_zero_of_left ((Common.congrSg (zero_monus _)).eqTrans sg_zero)

theorem isP_one : Γ ⊢[PRAAx] isP (one : PTm n) ≐ zero :=
  mul_eq_zero_of_left ((Common.congrSg (Order.succ_le_succ (monus_zero _))).eqTrans sg_zero)

theorem pp_one (F : PTm 2) : Γ ⊢[PRAAx] PP F (one : PTm n) ≐ one := by
  refine (prod_succ _ _ _).eqTrans ?_
  refine (congrMul ((prod_succ _ _ _).eqTrans (congrMul (prod_zero _ _) (.eqRefl _))) (.eqRefl _)).eqTrans ?_
  have t₀ : Γ ⊢[PRAAx] inst2 (pB F) zero one ≐ one := by
    rw [inst2_pB, inst2_e]
    exact (congrAp2 powF (mul_eq_zero_of_left isP_zero) (.eqRefl _)).eqTrans (pw_zero _)
  have t₁ : Γ ⊢[PRAAx] inst2 (pB F) one one ≐ one := by
    rw [inst2_pB, inst2_e]
    exact (congrAp2 powF (mul_eq_zero_of_left isP_one) (.eqRefl _)).eqTrans (pw_zero _)
  refine (congrMul (congrMul (.eqRefl _) t₀) t₁).eqTrans ?_
  ipra_ring

theorem phi_one : Γ ⊢[PRAAx] phi (one : PTm n) ≐ one := by
  have h1 : Γ ⊢[PRAAx] (one : PTm n) ≐ succ (pred one) := Common.succ_pos _
  have g := LeanProofs.IPRA.AnalyticNumberTheory.Order.gcd_pos_right (a := zero) h1
  have hg := eq_one_of_dvd_one g (Prf.andE₂ (gcd_dvd_at g))
  refine (sum_succ' _ _ _).eqTrans ((congrAdd (sum_zero _ _) ?_).eqTrans (zero_add _))
  rw [inst2_tot]; exact eqb_of_eq hg

/-! ## Strong induction -/

/-- The claim `φ(n) ∏_{p∣n} p = n ∏_{p∣n} (p − 1)` at `N`, as two terms. -/
abbrev LHS (N : PTm n) : PTm n := phi N * PP F₁ N
abbrev RHS (N : PTm n) : PTm n := N * PP F₂ N

/-- `1 ∸ [LHS(N) = RHS(N)]`, over `0 = N`, `1 = x` (unused). -/
abbrev euB : PTm 2 := monus one (eqb (LHS (var 0)) (RHS (var 0)))

theorem inst2_eu (N x : PTm n) : inst2 euB N x = monus one (eqb (LHS N) (RHS N)) := by simp [inst2]

theorem eq_of_viol {A B : PTm n} (h : Γ ⊢[PRAAx] monus one (eqb A B) ≐ zero) : Γ ⊢[PRAAx] A ≐ B :=
  Common.eq_of_eqb_compl_zero h

theorem viol_of_eq {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] monus one (eqb A B) ≐ zero :=
  Common.eqb_compl_zero_of_eq h

/-- The step when the prime `p` divides `n`. -/
theorem eu_found {N p x : PTm n} (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) (hp : Γ ⊢[PRAAx] prime p)
    (hpN : Γ ⊢[PRAAx] dvd p N) (hV : Γ ⊢[PRAAx] ap2 (sumF euB) N x ≐ zero) :
    Γ ⊢[PRAAx] LHS N ≐ RHS N := by
  have hp2 : Γ ⊢[PRAAx] le two p := by have h := hp; unfold prime at h; exact Prf.andE₁ h
  have ha := val_eq_succ_pred_of_dvd hp2 hN hpN
  have hNe := cof_eq (m := N) hp2
  have hrm := cof_rem_eq_succ_pred hp2 hN
  have hm := cof_eq_succ_pred hp2 hN
  have hlt := cof_lt_of_dvd hp2 hN hpN
  -- The induction hypothesis at `m`.
  have h₀ := sum_zero_elim euB hV hlt
  rw [inst2_eu] at h₀
  have ih := eq_of_viol h₀
  -- Multiplicativity and the peeled products.
  have h₁ := pp_peel hp ha hrm hm F₁ hF₁
  have h₂ := pp_peel hp ha hrm hm F₂ hF₂
  rw [inst2_F₁] at h₁
  rw [inst2_F₂] at h₂
  -- The local factor: `φ(p^a) p = p^a (p − 1)`.
  have t := totient_prime_power_at (k := pred (val p N)) hp
  have e₂ : Γ ⊢[PRAAx] pw p (succ (pred (val p N))) ≐ pw p (val p N) := congrAp2 powF ha.eqSymm (.eqRefl _)
  have t' := (congrAdd (congrAp2 (sumF totBody) e₂ e₂) (.eqRefl _)).eqSymm.eqTrans (t.eqTrans e₂)
  have ps := (congrAp2 powF ha (.eqRefl p)).eqTrans (pw_succ p (pred (val p N)))
  have pq := eq_add_of_le (le_trans (le_succ_self _) hp2)
  -- Transport to `N = p^a m`.
  have hφ := Valuation.phi_prime_power_product hp hN
  have k₁ := (congrAp2 (prodF (pB F₁)) (congrSucc hNe) hNe).eqTrans h₁
  have k₂ := (congrAp2 (prodF (pB F₂)) (congrSucc hNe) hNe).eqTrans h₂
  ipra_lc Groth.ι (Q.mk _ (PP F₁ N)) * natEq hφ +
    Groth.ι (Q.mk _ (phi (pw p (val p N)))) * Groth.ι (Q.mk _ (phi (quo N (pw p (val p N))))) * natEq k₁ +
    Groth.ι (Q.mk _ (phi (pw p (val p N)))) * Groth.ι (Q.mk _ p) * natEq ih +
    Groth.ι (Q.mk _ (quo N (pw p (val p N)))) * Groth.ι (Q.mk _ (PP F₂ (quo N (pw p (val p N))))) * Groth.ι (Q.mk _ p) * natEq t' -
    Groth.ι (Q.mk _ N) * natEq k₂ -
    Groth.ι (Q.mk _ (PP F₂ (quo N (pw p (val p N))))) * Groth.ι (Q.mk _ (monus p one)) * natEq hNe +
    Groth.ι (Q.mk _ (quo N (pw p (val p N)))) * Groth.ι (Q.mk _ (PP F₂ (quo N (pw p (val p N))))) * natEq ps +
    Groth.ι (Q.mk _ (quo N (pw p (val p N)))) * Groth.ι (Q.mk _ (PP F₂ (quo N (pw p (val p N))))) * Groth.ι (Q.mk _ (pw p (val p N))) * natEq pq

theorem eu_step {N x : PTm n} (hV : Γ ⊢[PRAAx] ap2 (sumF euB) N x ≐ zero) : Γ ⊢[PRAAx] LHS N ≐ RHS N := by
  refine .orE (zero_or_succ N) ?_ ?_
  · have hz : ((N ≐ zero) :: Γ) ⊢[PRAAx] N ≐ zero := Prf.hyp0
    have h0 : ((N ≐ zero) :: Γ) ⊢[PRAAx] phi N ≐ zero := (congrAp2 (sumF totBody) hz hz).eqTrans (sum_zero _ _)
    exact (mul_eq_zero_of_left h0).eqTrans
      (mul_eq_zero_of_left hz).eqSymm
  · refine .orE (zero_or_succ (pred N)) ?_ ?_
    · have e : ((pred N ≐ zero) :: (N ≐ succ (pred N)) :: Γ) ⊢[PRAAx] N ≐ one :=
        Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      refine (congrMul (congrAp2 (sumF totBody) e e) (congrAp2 (prodF (pB F₁)) (congrSucc e) e)).eqTrans ?_
      refine .eqTrans ?_ (congrMul e (congrAp2 (prodF (pB F₂)) (congrSucc e) e)).eqSymm
      exact (congrMul phi_one (pp_one F₁)).eqTrans (congrMul (.eqRefl _) (pp_one F₂)).eqSymm
    · have e : ((pred N ≐ succ (pred (pred N))) :: (N ≐ succ (pred N)) :: Γ) ⊢[PRAAx]
          N ≐ succ (succ (pred (pred N))) := Prf.hyp1.eqTrans (congrSucc Prf.hyp0)
      have hpN := dvd_congr e.eqSymm (Prf.andE₁ (lpf_dvd (pred (pred N))))
      exact eu_found Prf.hyp1 (lpf_prime _) hpN hV.wk.wk

/-- `thm:phi-product` (Euler product, denominator-cleared) at an arbitrary `n`:
`φ(n) ∏_{p ∣ n} p = n ∏_{p ∣ n} (p − 1)`, the products over primes `p ≤ n`. -/
theorem euler_product_at (N : PTm n) : Γ ⊢[PRAAx] LHS N ≐ RHS N := by
  have z := strong_ind (Γ := Γ) euB (fun _ _ hV => by rw [inst2_eu]; exact viol_of_eq (eu_step hV)) N zero
  rw [inst2_eu] at z
  exact eq_of_viol z

/-- `thm:phi-product` (Euler product): `φ(n) ∏_{p∣n} p = n ∏_{p∣n} (p − 1)`. -/
abbrev eulerProductFormula : Fm PTm 1 := LHS (var 0) ≐ RHS (var 0)

theorem euler_product : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1 eulerProductFormula :=
  closeUniv 1 (euler_product_at (var 0))

end LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct

export_ipra AnalyticNumberTheory.EulerProduct (eq_of_viol eqb_comm' phi_one viol_of_eq)
