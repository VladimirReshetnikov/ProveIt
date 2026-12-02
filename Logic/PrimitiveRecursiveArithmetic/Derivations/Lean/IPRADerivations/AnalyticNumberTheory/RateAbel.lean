import IPRADerivations.AnalyticNumberTheory.PowerDivisorUniform
import IPRADerivations.DiophantineNumberTheory.Dirichlet

/-!
# Dyadic shell weights and the recovery of growth from bounded weighted sums
(`riemann_ipra_equivalences_2026-11-20`, `thm:rate`, direction (2) ⇒ (1))

Packet: `analytic-number-theory/riemann_ipra_equivalences_2026-11-20`, `series.tex`, Theorem `thm:rate`: with
`B = 2^{2r}`, `j(n) = ⌊⌊log₂ n⌋/(2r)⌋`, `u_n = 2^{(r+1)j(n)}` and `S_r(N) = Σ_{n≤N} a_n/u_n`, "For (2) to (1),
finite summation by parts gives `M(N) = u_N S_r(N) − Σ_{i<N} (u_{i+1} − u_i) S_r(i)` … the absolute value is at most
`2^{K+1} u_N`. Now `u_N^{2r} = (B^{j(N)})^{r+1} ≤ N^{r+1}`. Hence the output witness is `c = 2^{2r(K+1)}`."

Denominators are cleared exactly: `W(N) = u_N S_r(N)` is the primitive recursion `W(0) = 0`,
`W(N+1) = ρ_N W(N) + a(N+1)` with `ρ_N = u_{N+1}/u_N = 2^{(r+1)(j(N+1) − j(N))}`. Signed coefficients are pairs of
bodies `a = a⁺ − a⁻`, and `M(N) = Σ_{m<N} a(m+1)`.

* `lg` (`⌊log₂ x⌋ = ell(x+1)`), `lg_bracket`, `lg_mono`; `jj`, `uu`, `rho`, `uu_succ` (`u_{N+1} = ρ_N u_N` for
  `N ≥ 1`), `uu_pow` (`u_N^{2r} ≤ N^{r+1}`);
* `Wv`, `W_zero`, `W_succ`;
* `diff_bound`: if `|W(i)| ≤ 2^K u_i` for every `i`, then `|M(N) − W(N)| ≤ 2^K u_N`, by induction — the difference
  `D = M − W` satisfies `D(N+1) = D(N) − (ρ_N − 1) W(N)` (the summation by parts, telescoped);
* `recover`: then `|M(N)|^{2r} ≤ 2^{2r(K+1)} N^{r+1}`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.RateAbel

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.StepParams (ell clog_bracket)
open LeanProofs.IPRA.AnalyticNumberTheory.PNTStageStep (pos_of_one_le)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd_add absd_scale absd_symm)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedBound (absd_congr)
export LeanProofs.IPRA.Common (two_pos)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Shells -/

/-- `⌊log₂ x⌋` for `x ≥ 1`. -/
abbrev lg (x : PTm n) : PTm n := ell (succ x)

theorem lg_bracket {x : PTm n} (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw two (lg x)) x ⋏ lt x (pw two (succ (lg x))) := by
  have b := clog_bracket (x := succ x) (Order.succ_le_succ hx)
  exact .andI (Order.le_of_lt_succ b.andE₁) b.andE₂

/-- A power-of-two lower bound on a positive input bounds its floor logarithm from below. -/
theorem exp_le_lg {x e : PTm n} (h : Γ ⊢[PRAAx] le (pw two e) x) :
    Γ ⊢[PRAAx] le e (lg x) := by
  have hx := le_trans (one_le_pw' (Common.one_le_succ one) e) h
  have upper := (lg_bracket hx).andE₂
  refine .orE (lt_or_le (lg x) e) ?_ Prf.hyp0
  have bound := pw_le_exp two_pos (Prf.hyp0 : (lt (lg x) e :: Γ) ⊢[PRAAx] lt (lg x) e)
  exact le_lt_absurd _ h.wk (le_trans upper.wk bound)

theorem lg_mono {x : PTm n} (hx : Γ ⊢[PRAAx] le one x) : Γ ⊢[PRAAx] le (lg x) (lg (succ x)) :=
  exp_le_lg (le_trans (lg_bracket hx).andE₁ (le_succ_self _))

/-- `j(x) = ⌊⌊log₂ x⌋/(2r)⌋`. -/
abbrev jj (r x : PTm n) : PTm n := quo (lg x) (two * r)
/-- `u_x = 2^{(r+1) j(x)}`. -/
abbrev uu (r x : PTm n) : PTm n := pw two (succ r * jj r x)
/-- `ρ_x = 2^{(r+1)(j(x+1) − j(x))}`. -/
abbrev rho (r x : PTm n) : PTm n := pw two (succ r * monus (jj r (succ x)) (jj r x))

theorem two_r_pos {r : PTm n} (hr : Γ ⊢[PRAAx] le one r) : Γ ⊢[PRAAx] two * r ≐ succ (pred (two * r)) :=
  pos_mul' two_pos (pos_of_one_le hr)

theorem jj_mono {r x : PTm n} (hr : Γ ⊢[PRAAx] le one r) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (jj r x) (jj r (succ x)) := quo_mono (two_r_pos hr) (lg_mono hx)

/-- `u_{x+1} = ρ_x u_x` for `x ≥ 1`. -/
theorem uu_succ {r x : PTm n} (hr : Γ ⊢[PRAAx] le one r) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] uu r (succ x) ≐ rho r x * uu r x := by
  have e := eq_add_of_le (jj_mono hr hx)
  refine Prf.eqTrans ?_ (pw_add two _ _)
  refine congrPw (.eqRefl _) ?_
  ipra_lc (𝔞 r + 1) * natEq e

theorem rho_pos (r x : PTm n) : Γ ⊢[PRAAx] le one (rho r x) := one_le_pw' (Common.one_le_succ one) _

theorem uu_pos (r x : PTm n) : Γ ⊢[PRAAx] le one (uu r x) := one_le_pw' (Common.one_le_succ one) _

/-- `u_N^{2r} ≤ N^{r+1}` for `N ≥ 1`. -/
theorem uu_pow {r N : PTm n} (hr : Γ ⊢[PRAAx] le one r) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (pw (uu r N) (two * r)) (pw N (succ r)) := by
  have hle : Γ ⊢[PRAAx] le (two * r * jj r N) (lg N) :=
    le_congr (mul_comm _ _) (.eqRefl _) (Division.quo_mul_le (two_r_pos hr))
  have p1 := le_trans (pw_le_exp two_pos hle) (Prf.andE₁ (lg_bracket hN))
  have p2 := pw_le_pw (succ r) p1
  have e2 : Γ ⊢[PRAAx] pw (uu r N) (two * r) ≐ pw (pw two (two * r * jj r N)) (succ r) :=
    (pw_mul _ _ _).eqTrans ((congrPw (.eqRefl _) (by ipra_ring)).eqTrans (pw_mul _ _ _).eqSymm)
  exact le_congr e2.eqSymm (.eqRefl _) p2

/-! ## The cleared weighted sums -/

variable (a : PTm 2)

/-- `W(N+1) = ρ_N W(N) + a(N+1)` over `0 = N`, `1 = W(N)`, `2 = ⟨r, y⟩`. -/
def wStep : PTm 3 :=
  rho (fstT (var 2)) (var 0) * var 1 + Syn.subst ![succ (var 0), sndT (var 2)] a

def Wf : PR 2 := rec2 zero (wStep a)

/-- `W(N) = u_N S_r(N)`. -/
abbrev Wv (r y N : PTm n) : PTm n := ap2 (Wf a) N (pairT r y)

/-- `M(N) = Σ_{m<N} a(m+1)`. -/
abbrev Mv (y N : PTm n) : PTm n := ap2 (sumF (shiftBody a)) N y

theorem W_zero (r y : PTm n) : Γ ⊢[PRAAx] Wv a r y zero ≐ zero := by
  simpa only [Wv, Wf, ConciseIPRA.PTm.subst_zero] using rec2_zero (Γ := Γ) zero (wStep a) (pairT r y)

theorem W_succ (r y N : PTm n) :
    Γ ⊢[PRAAx] Wv a r y (succ N) ≐ rho r N * Wv a r y N + inst2 a (succ N) y := by
  have h := rec2_succ (Γ := Γ) zero (wStep a) N (pairT r y)
  simp only [wStep, PTm.subst_add, PTm.subst_mul, subst_reindex2] at h
  simp at h
  have f : Γ ⊢[PRAAx] fstT (pairT r y) ≐ r := fst_pair _ _
  have j (x : PTm n) := congrAp2 quoF (.eqRefl (lg x)) (congrMul (.eqRefl two) f)
  have r' := congrPw (.eqRefl two) (congrMul (congrSucc f) (congrMonus (j (succ N)) (j N)))
  exact h.eqTrans (congrAdd (congrMul r' (.eqRefl _)) (congrInst2 a (.eqRefl _) (snd_pair _ _)))

theorem M_succ (y N : PTm n) : Γ ⊢[PRAAx] Mv a y (succ N) ≐ Mv a y N + inst2 a (succ N) y := by
  simpa only [inst2_shiftBody] using sum_succ' (Γ := Γ) (shiftBody a) N y

/-- At one, the weighted prefix and the unweighted prefix are the same summand. -/
private theorem weighted_prefix_one (r y : PTm n) : Γ ⊢[PRAAx] Wv a r y one ≐ Mv a y one := by
  have w := W_succ (Γ := Γ) a r y zero
  rw [← inst2_shiftBody a zero y] at w
  have z : Γ ⊢[PRAAx] rho r zero * Wv a r y zero ≐ zero := mul_eq_zero_of_right (W_zero a r y)
  exact w.eqTrans (((congrAdd z (.eqRefl _)).eqTrans (zero_add _)).eqTrans (sum_singleton _ _).eqSymm)

/-! ## Recovering the growth bound -/

variable (aP aN : PTm 2)

/-- `u_x` as a body over `0 = x`, `1 = r`. -/
def uBody : PTm 2 := uu (var 1) (var 0)

/-- The hypothesis `|W(i)| ≤ 2^K u_i` for every `i`. -/
abbrev WBound (r y K : PTm n) : Fm PTm n :=
  Fm.all (le (absd (Wv aP (Syn.shift r) (Syn.shift y) (var 0)) (Wv aN (Syn.shift r) (Syn.shift y) (var 0)))
    (pw two (Syn.shift K) * uu (Syn.shift r) (var 0)))

/-- `|M(N) − W(N)| ≤ 2^K u_N`, written as `|(M⁺ + W⁻) − (M⁻ + W⁺)|`. -/
abbrev DiffF (r y K N : PTm n) : Fm PTm n :=
  le (absd (Mv aP y N + Wv aN r y N) (Mv aN y N + Wv aP r y N)) (pw two K * uu r N)

private theorem absd_add_same (a b c : PTm n) : Γ ⊢[PRAAx] absd (a + c) (b + c) ≐ absd a b :=
  congrAdd (monus_add_add a b c) (monus_add_add b a c)

/-- A balanced equation for two signed components bounds their distance by the scaled input distances. -/
theorem absd_affine_bound {x y a b c d k l : PTm n}
    (h : Γ ⊢[PRAAx] x + (k * b + l * d) ≐ y + (k * a + l * c)) :
    Γ ⊢[PRAAx] le (absd x y) (k * absd a b + l * absd c d) := by
  have e := (absd_add_same x y (k * b + l * d)).eqSymm.eqTrans
    ((absd_congr h (.eqRefl _)).eqTrans
      ((absd_congr (add_comm _ _) (add_comm _ _)).eqTrans (absd_add_same _ _ _)))
  exact le_congr e.eqSymm (.eqRefl _)
    (le_trans (absd_add _ _ _ _) (add_le_add₂ (absd_scale k a b) (absd_scale l c d)))

private theorem absd_eq_zero {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] absd a b ≐ zero :=
  (absd_congr h (.eqRefl _)).eqTrans
    ((congrAdd (monus_self _) (monus_self _)).eqTrans (zero_add _))

private theorem crossed_difference_zero {mp mn wp wn : PTm n}
    (hp : Γ ⊢[PRAAx] wp ≐ mp) (hn : Γ ⊢[PRAAx] wn ≐ mn) :
    Γ ⊢[PRAAx] le (absd (mp + wn) (mn + wp)) zero :=
  le_congr (absd_eq_zero ((congrAdd (.eqRefl _) hn).eqTrans
    ((add_comm _ _).eqTrans (congrAdd (.eqRefl _) hp.eqSymm)))).eqSymm (.eqRefl _) (le_refl zero)

private theorem crossed_succ (a b : PTm 2) (r y N : PTm n)
    (hρ : Γ ⊢[PRAAx] rho r N ≐ succ (pred (rho r N))) :
    Γ ⊢[PRAAx] (Mv a y (succ N) + Wv b r y (succ N)) ≐
      (Mv a y N + Wv b r y N + pred (rho r N) * Wv b r y N) +
        (inst2 a (succ N) y + inst2 b (succ N) y) := by
  ipra_lc natEq (M_succ a y N) + natEq (W_succ b r y N) + 𝔞 (Wv b r y N) * natEq hρ

/-- One step of the difference: `D(N+1) = D(N) − (ρ_N − 1) W(N)` gives the bound at `N + 1` (`N ≥ 1`). -/
theorem diff_step {r y K N : PTm n} (hr : Γ ⊢[PRAAx] le one r) (hN : Γ ⊢[PRAAx] le one N)
    (ih : Γ ⊢[PRAAx] DiffF aP aN r y K N)
    (hW : Γ ⊢[PRAAx] le (absd (Wv aP r y N) (Wv aN r y N)) (pw two K * uu r N)) :
    Γ ⊢[PRAAx] DiffF aP aN r y K (succ N) := by
  have hρ := pos_of_one_le (rho_pos (Γ := Γ) r N)
  have eP := crossed_succ aP aN r y N hρ
  have eN := (crossed_succ aN aP r y N hρ).eqTrans (congrAdd (.eqRefl _) (add_comm _ _))
  have e := (absd_congr eP eN).eqTrans (absd_add_same _ _ _)
  refine le_congr e.eqSymm (.eqRefl _) (le_trans (absd_add _ _ _ _) ?_)
  have hd := absd_scale (Γ := Γ) (pred (rho r N)) (Wv aN r y N) (Wv aP r y N)
  have w := le_congr (absd_symm _ _) (.eqRefl _) hW
  have u := congrMul (.eqRefl (pw two K)) ((uu_succ hr hN).eqTrans (congrMul hρ (.eqRefl _)))
  ipra_le sl ih + sl hd + 𝔞 (pred (rho r N)) * sl w with natEq u

/-- The two signed prefixes agree at the first step. -/
theorem prefix_difference_one (r y : PTm n) :
    Γ ⊢[PRAAx] le (absd (Mv aP y one + Wv aN r y one) (Mv aN y one + Wv aP r y one)) zero :=
  crossed_difference_zero (weighted_prefix_one aP r y) (weighted_prefix_one aN r y)

/-- The first step `N = 0`: `M(1) = W(1) = a(1)`. -/
theorem diff_one (r y K : PTm n) : Γ ⊢[PRAAx] DiffF aP aN r y K one :=
  le_trans (prefix_difference_one aP aN r y) (zero_le _)

/-- `|M(N) − W(N)| ≤ 2^K u_N` for every `N`, from `|W(i)| ≤ 2^K u_i` for every `i`. -/
theorem diff_bound {r y K : PTm n} (hr : Γ ⊢[PRAAx] le one r) (hW : Γ ⊢[PRAAx] WBound aP aN r y K) (N : PTm n) :
    Γ ⊢[PRAAx] DiffF aP aN r y K N := by
  have hall : Γ ⊢[PRAAx] Fm.all (DiffF aP aN (Syn.shift r) (Syn.shift y) (Syn.shift K) (var 0)) := by
    ipra_qfind (le_QF _ _) [DiffF, subst_le, subst_ap2, subst_pairT]
    · have h (a : PTm 2) := (W_zero (Γ := Γ) a r y).eqTrans (sum_zero (shiftBody a) y).eqSymm
      exact le_trans (crossed_difference_zero (h aP) (h aN)) (zero_le _)
    · let φ : Fm PTm (n + 1) := DiffF aP aN (Syn.shift r) (Syn.shift y) (Syn.shift K) (var 0)
      let Δ : List (Fm PTm (n + 1)) := φ :: Γ.map Fm.shift
      refine .orE (zero_or_succ (var 0)) ?_ ?_
      · let C : List (Fm PTm (n + 1)) := (var 0 ≐ zero) :: Δ
        have e : C ⊢[PRAAx] succ (var 0) ≐ one := congrSucc Prf.hyp0
        have h (a : PTm 2) := (congrAp2 (Wf a) e (.eqRefl _)).eqTrans
          ((weighted_prefix_one a (Syn.shift r) (Syn.shift y)).eqTrans
            (congrAp2 (sumF (shiftBody a)) e.eqSymm (.eqRefl _)))
        exact le_trans (crossed_difference_zero (h aP) (h aN)) (zero_le _)
      · exact diff_step aP aN (Order.shift_one_le hr).wk.wk (Common.one_le_of_pos Prf.hyp0)
          Prf.hyp1 hW.allOpen.wk.wk
  simpa [DiffF, subst_le, LeanProofs.IPRA.PTm.subst_pred] using Prf.allE N hall

private theorem absd_unweight (p q wp wq : PTm n) :
    Γ ⊢[PRAAx] le (absd p q) (absd (p + wq) (q + wp) + absd wp wq) := by
  have eP : Γ ⊢[PRAAx] p + wq + wp ≐ p + (wp + wq) := by ipra_ring
  have eN : Γ ⊢[PRAAx] q + wp + wq ≐ q + (wp + wq) := by ipra_ring
  have e := (absd_congr eP eN).eqTrans (absd_add_same _ _ _)
  exact le_congr e (.eqRefl _) (absd_add (p + wq) wp (q + wp) wq)

/-- `thm:rate` (2) ⇒ (1), core: `|W(i)| ≤ 2^K u_i` for every `i` gives `|M(N)|^{2r} ≤ 2^{2r(K+1)} N^{r+1}`. -/
theorem recover {r y K : PTm n} (hr : Γ ⊢[PRAAx] le one r) (hW : Γ ⊢[PRAAx] WBound aP aN r y K) (N : PTm n) :
    Γ ⊢[PRAAx] le (pw (absd (Mv aP y N) (Mv aN y N)) (two * r)) (pw two (two * r * succ K) * pw N (succ r)) := by
  refine .orE (lt_or_le zero N) ?_ ?_
  · let C : List (Fm PTm n) := lt zero N :: Γ
    have hN : C ⊢[PRAAx] le one N := Prf.hyp0
    have d := diff_bound (Γ := C) aP aN hr.wk hW.wk N
    have w : C ⊢[PRAAx] le (absd (Wv aP r y N) (Wv aN r y N)) (pw two K * uu r N) := by
      simpa [WBound, subst_le, LeanProofs.IPRA.PTm.subst_pred] using Prf.allE N (hW.wk : C ⊢[PRAAx] _)
    have h := absd_unweight (Γ := C) (Mv aP y N) (Mv aN y N) (Wv aP r y N) (Wv aN r y N)
    have e := (congrMul (pw_succ (Γ := C) two K) (.eqRefl (uu r N)))
    have hM : C ⊢[PRAAx] le (absd (Mv aP y N) (Mv aN y N)) (pw two (succ K) * uu r N) := by
      ipra_le sl h + sl d + sl w with natEq e
    have p1 := pw_le_pw (two * r) hM
    have e3 : C ⊢[PRAAx] pw (pw two (succ K) * uu r N) (two * r) ≐
        pw two (two * r * succ K) * pw (uu r N) (two * r) :=
      (pw_mul_base _ _ _).eqTrans (congrMul ((pw_mul _ _ _).eqTrans (congrPw (.eqRefl _)
        (by ipra_ring))) (.eqRefl _))
    have p2 := le_mul_mono (le_refl (pw two (two * r * succ K))) (uu_pow hr.wk hN)
    exact le_trans p1 (le_congr e3.eqSymm (.eqRefl _) p2)
  · let C : List (Fm PTm n) := le N zero :: Γ
    have hz : C ⊢[PRAAx] N ≐ zero := (monus_zero N).eqSymm.eqTrans Prf.hyp0
    have s1 : C ⊢[PRAAx] Mv aP y N ≐ zero := (congrAp2 _ hz (.eqRefl _)).eqTrans (sum_zero _ _)
    have s2 : C ⊢[PRAAx] Mv aN y N ≐ zero := (congrAp2 _ hz (.eqRefl _)).eqTrans (sum_zero _ _)
    have hA := absd_eq_zero (s1.eqTrans s2.eqSymm)
    have h2 : C ⊢[PRAAx] two * r ≐ succ (pred (two * r)) := two_r_pos hr.wk
    have z : C ⊢[PRAAx] pw (absd (Mv aP y N) (Mv aN y N)) (two * r) ≐ zero :=
      (congrPw hA h2).eqTrans ((pw_succ zero _).eqTrans (mul_zero _))
    exact le_congr z.eqSymm (.eqRefl _) (by ipra_le 𝔞 (pw two (two * r * succ K) * pw N (succ r)))

end LeanProofs.IPRA.AnalyticNumberTheory.RateAbel
