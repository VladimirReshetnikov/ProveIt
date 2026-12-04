import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicMertens

/-!
# Mertens' lower bound for the harmonic logarithm (`pnt_ipra_constructive_2026-11-14`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, Lemma `sb:basic-psi`,
inequality `sb:mertens-bound` (`|∑_{n≤x} Λ(n)/n − log x| ≤ 6`), lower half; with
`HarmonicMertens.mertens_upper` this closes `sb:mertens-bound` for the packet's rational logarithm
`λ_M(a) = H_{Ma} − H_M` (common denominator `F = L!`), the input of `sb:signed-integral`/`con:signed`.

* `lw_lower`: `λ_M(m) ≤ L_w(m) + m/M` from `HarmonicChebyshev.harmonic_lw_bounds`;
* `delta_le`: `n (λ_M(n+1) − λ_M(n)) ≤ 1`, from `LogElementary.log_upper` after cancelling `M`;
* `fact_lower`: `n λ_M(n) ≤ L_w(n!) + n + n²/M`, one QF induction on `n` (`L_w((n+1)!) = L_w(n!) + L_w(n+1)`);
* `mertens_lower`: `N! S(MN) ≤ ∑_{d≤N} Λ_w(d)⌊N!/d⌋ + N! (S(M) + F + N⌊F/M⌋)`, i.e.
  `∑_{d≤N} Λ(d)/d ≥ λ_M(N) − 1 − N/M` (`≥ λ_M(N) − 2` for `M ≥ N`), from the first half of
  `HarmonicLambda.harmonic_sandwich`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicMertensLower

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.LogElementary (log_upper_scaled)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt harmonic_lw_bounds)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicMertens (le_scale)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (Sw harmonic_sandwich)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lw)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (lw_fact_succ)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## `λ_M(m) ≤ L_w(m) + m/M` along the trace -/

/-- `λ_M(m) ≤ L_w(m) + m/M`: `S(Mm) ≤ S(M) + L_w(m) + m ⌊F/M⌋` for `1 ≤ m`, `1 ≤ M`, `Mm ≤ L`. -/
theorem lw_lower {m M L : PTm n} (hm : Γ ⊢[PRAAx] le one m) (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M * m) L) :
    Γ ⊢[PRAAx] le (S (M * m) (fact L)) (S M (fact L) + Lw wt m (pairT M (fact L)) + m * quo (fact L) M) :=
  (harmonic_lw_bounds hm hM hL).andE₂

/-! ## The increments and the factorial -/

/-- `n (λ_M(n+1) − λ_M(n)) ≤ 1`: `n S(M(n+1)) ≤ n S(Mn) + F`. -/
theorem delta_le {M : PTm n} (nn F : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] le (nn * S (M * succ nn) F) (nn * S (M * nn) F + F) := by
  have next := (add_succ (Γ := Γ) nn zero).eqTrans (congrSucc (add_zero nn))
  have eq := congrAp2 (sumF hB) (congrMul (.eqRefl M) next) (.eqRefl F)
  exact le_congr (congrMul (.eqRefl nn) eq) (congrAdd (.eqRefl _) (one_mul F)) (log_upper_scaled nn one F hM)

/-- `n λ_M(n) ≤ L_w(n!) + n + n²/M`. -/
abbrev T (k M L : PTm n) : Fm PTm n :=
  le (k * S (M * k) (fact L))
    (k * S M (fact L) + Lw wt (fact k) (pairT M (fact L)) + k * fact L + k * k * quo (fact L) M)

abbrev Hf (k M L N : PTm n) : Fm PTm n := le one M ⋏ (le (M * N) L ⋏ le k N)

theorem t_zero (M L : PTm n) : Γ ⊢[PRAAx] T zero M L := by
  ipra_le 𝔞 (Lw wt (fact zero) (pairT M (fact L)))

theorem t_step {k M L N : PTm n} (h : Γ ⊢[PRAAx] Hf (succ k) M L N) (ih : Γ ⊢[PRAAx] T k M L) :
    Γ ⊢[PRAAx] T (succ k) M L := by
  have hM := Prf.andE₁ h
  have hL := Prf.andE₁ (Prf.andE₂ h)
  have hk := Prf.andE₂ (Prf.andE₂ h)
  have hMp := pos_of_lt_zero hM
  have hs : Γ ⊢[PRAAx] succ k ≐ succ (pred (succ k)) := Common.succ_pos _
  have dl := delta_le (Γ := Γ) k (fact L) hMp
  have ll := lw_lower (lt_zero_of_pos hs) hM (le_trans (le_scale M hk) hL)
  have e := natEq (lw_fact_succ (Γ := Γ) wt k (pairT M (fact L)))
  ipra_le sl ih + sl dl + sl ll + 𝔞 k * 𝔞 (quo (fact L) M) with -e

/-- `N λ_M(N) ≤ L_w(N!) + N + N²/M` for `M ≥ 1`, `MN ≤ L`. -/
theorem fact_lower {N M L : PTm n} (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M * N) L) :
    Γ ⊢[PRAAx] T N M L := by
  let I : Fm PTm (n + 1) := T (var 0) (Syn.shift M) (Syn.shift L)
  have hM' := LeanProofs.IPRA.Order.shift_one_le hM
  have hL' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift M * Syn.shift N) (Syn.shift L) := by
    simpa [Syn.shift] using LeanProofs.IPRA.Order.shift_le hL
  have h : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · simpa [I] using (t_zero _ _ : Γ ⊢[PRAAx] T zero M L)
    · simp [I, subst_repl_shift]
      exact .impI (t_step (N := Syn.shift N)
        (.andI hM'.wk.wk (.andI hL'.wk.wk Prf.hyp0)) Prf.hyp1)
  simpa [I] using h

/-! ## Mertens' lower bound -/

/-- `sb:mertens-bound`, lower half, for the harmonic logarithm:
`N! S(MN) ≤ ∑_{d≤N} Λ_w(d) ⌊N!/d⌋ + N! (S(M) + F + N ⌊F/M⌋)`, i.e.
`∑_{d≤N} Λ(d)/d ≥ λ_M(N) − 1 − N/M`, for `N, M ≥ 1`, `MN ≤ L`, `F = L!`. -/
theorem mertens_lower {N M L : PTm n} (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (hL : Γ ⊢[PRAAx] le (M * N) L) :
    Γ ⊢[PRAAx] le (fact N * S (M * N) (fact L))
      (Sw wt N (pairT M (fact L)) + fact N * (S M (fact L) + fact L + N * quo (fact L) M)) := by
  have sw := Prf.andE₁ (harmonic_sandwich (Γ := Γ) wt N (pairT M (fact L)))
  have t := le_scale (fact N) (fact_lower hM hL)
  exact Common.mul_cancel_le hN (by ipra_le sl t + sl sw)

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicMertensLower

export_ipra AnalyticNumberTheory.HarmonicMertensLower (delta_le)
