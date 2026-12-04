import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-!
# A Zsigmondy-type divisibility

Packet: `analytic-number-theory/von_mangoldt_totient_ipra_2026-11-15`, Theorem `thm:order-am1`:
for `a > 1` and `m ≥ 1`, `m ∣ φ(aᵐ − 1)`.

With `N = aᵐ − 1`: `gcd(a, N) = 1` and `aᵐ ≡ 1 (mod N)`, so the order `o = ord(a, N)` satisfies
`o ≤ m` (minimality). If `o < m`, then `2 ≤ a^o < aᵐ = N + 1`, so `a^o mod N` is `a^o ≥ 2` or `0`,
never `1`. Hence `o = m`, and `m ∣ φ(N)` by `Order.order_dvd_totient`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.OrderPower

open_ipra exports
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_small N_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Order

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Main

variable {A m : PTm n} (hA : Γ ⊢[PRAAx] le two A) (hm : Γ ⊢[PRAAx] m ≐ succ (pred m))
include hA hm

omit hm in
/-- `A ≤ A^{k+1}` read at `A ≥ 2`. -/
theorem le_pw_succ (k : PTm n) : Γ ⊢[PRAAx] le A (pw A (succ k)) := by
  have hp := N_pos hA
  exact le_congr hp.eqSymm (congrPw hp.eqSymm (.eqRefl _)) (le_self_pw (pred A) k)

/-- `Aᵐ = (Aᵐ − 1) + 1`. -/
theorem pw_eq_succ : Γ ⊢[PRAAx] pw A m ≐ succ (monus (pw A m) one) := by
  have l := le_trans (le_of_lt hA) (le_congr (.eqRefl _) (congrPw (.eqRefl _) hm.eqSymm) (le_pw_succ hA (pred m)))
  exact (eq_add_of_le l).eqTrans (by ipra_ring)

theorem N_ge_one : Γ ⊢[PRAAx] monus (pw A m) one ≐ succ (pred (monus (pw A m) one)) := by
  have l := le_congr (.eqRefl _) (congrPw (.eqRefl _) hm.eqSymm) (le_trans hA (le_pw_succ hA (pred m)))
  have w' : Γ ⊢[PRAAx] pw A m ≐ succ (succ (monus (pw A m) two)) :=
    (eq_add_of_le l).eqTrans (by ipra_ring)
  exact AnalyticNumberTheory.Primes.eq_succ_pred
    ((congrMonus w' (.eqRefl one)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))

/-- `gcd(A, Aᵐ − 1) = 1`. -/
theorem gcd_A_N : Γ ⊢[PRAAx] gcd A (monus (pw A m) one) ≐ one := by
  have hAp := N_pos hA
  have hd := gcd_pos (B := monus (pw A m) one) hAp
  have hdd := gcd_dvd' (b := monus (pw A m) one) hAp
  have e₁ : Γ ⊢[PRAAx] pw A (pred m) * A ≐ pw A m := (pw_succ _ _).eqSymm.eqTrans (congrPw (.eqRefl _) hm.eqSymm)
  have dpw := dvd_congr e₁ (dvd_congr (mul_comm _ _) (dvd_mul' hd (pw A (pred m)) (Prf.andE₁ hdd)))
  have e₂ : Γ ⊢[PRAAx] pw A m ≐ one + monus (pw A m) one :=
    (pw_eq_succ hA hm).eqTrans (by ipra_ring)
  exact eq_one_of_dvd_one hd (dvd_sub' hd (dvd_congr e₂ dpw) (Prf.andE₂ hdd))

/-- `Aᵐ ≡ 1 (mod Aᵐ − 1)`. -/
theorem cong_m : Γ ⊢[PRAAx] rem (pw A m) (monus (pw A m) one) ≐ rem one (monus (pw A m) one) := by
  refine rem_eq_of_eq (N_ge_one hA hm) (k₁ := zero) (k₂ := one) ?_
  refine withEq (pw_eq_succ hA hm) fun e => ?_
  apply deriveNat; ipra_simps; rw [e]; ring

omit hA hm in
/-- `rem one N = one` and `rem N N = zero` for `N ≥ 2`. -/
theorem rem_one_small {N : PTm n} (hN : Γ ⊢[PRAAx] le two N) : Γ ⊢[PRAAx] rem one N ≐ one :=
  rem_small hN hN

omit hA hm in
theorem rem_self_eq {N : PTm n} (hN : Γ ⊢[PRAAx] le two N) : Γ ⊢[PRAAx] rem N N ≐ zero := by
  refine (rem_eq_of_eq (N_pos hN) (k₁ := zero) (k₂ := one) ?_).eqTrans (rem_small hN ?_)
  · ipra_ring
  · exact le_trans (le_succ_self _) hN

/-- The order of `A` modulo `Aᵐ − 1` is `m`. -/
theorem ord_eq : Γ ⊢[PRAAx] ord A (monus (pw A m) one) ≐ m := by
  let N := monus (pw A m) one
  let o := ord A N
  have hNp := N_ge_one hA hm
  have hg := gcd_A_N hA hm
  have hc := cong_m hA hm
  refine le_antisymm ?_ ?_
  · refine .orE (lt_or_le m o) ?_ Prf.hyp0
    refine .botE _ (.impE (order_minimal (a := A) hNp.wk (i := pred m) ?_) ?_)
    · have l : (lt m o :: Γ) ⊢[PRAAx] le m (mu A N) := Order.le_of_lt_succ Prf.hyp0
      exact le_congr hm.wk (.eqRefl _) l
    · exact (congrAp2 remF (congrPw (.eqRefl _) hm.wk.eqSymm) (.eqRefl _)).eqTrans hc.wk
  · refine .orE (lt_or_le o m) ?_ Prf.hyp0
    refine .botE _ ?_
    let Δ := lt o m :: Γ
    let P := pw A o
    have smaller : Δ ⊢[PRAAx] lt o m := Prf.hyp0
    have congruence := (order_cong hg hNp).wk (ψ := lt o m)
    have two_le : Δ ⊢[PRAAx] le two P := le_trans hA.wk (le_pw_succ hA.wk (mu A N))
    have next : Δ ⊢[PRAAx] lt P (pw A (succ o)) :=
      lt_congr (.eqRefl _) (pw_succ A o).eqSymm (by
        have base : Δ ⊢[PRAAx] le two A := hA.wk
        refine le_of_eq_add (d := P * monus A two + monus P one) ?_
        ipra_lc Groth.ι (Q.mk _ P) * natEq (eq_add_of_le base) +
          natEq (eq_add_of_le (le_of_lt two_le)))
    have bound := lt_of_lt_of_le next (pw_le_pw_exp (le_of_lt hA.wk) smaller)
    have cut : Δ ⊢[PRAAx] le P N :=
      Order.le_of_lt_succ (lt_congr (.eqRefl _) (pw_eq_succ hA.wk hm.wk) bound)
    refine .orE (lt_or_eq_of_le cut) ?_ ?_
    · have below : (lt P N :: Δ) ⊢[PRAAx] lt P N := Prf.hyp0
      have hN2 := le_trans two_le.wk (le_of_lt below)
      have e := (rem_small hN2 below).eqSymm.eqTrans (congruence.wk.eqTrans (rem_one_small hN2))
      exact lt_irrefl one _ (le_congr (.eqRefl _) e two_le.wk)
    · have eq : ((P ≐ N) :: Δ) ⊢[PRAAx] P ≐ N := Prf.hyp0
      have hN2 := le_congr (.eqRefl _) eq two_le.wk
      have r := (congrAp2 remF eq (.eqRefl _)).eqTrans (rem_self_eq hN2)
      exact succ_ne_zero' _ (a := zero) ((rem_one_small hN2).eqSymm.eqTrans (congruence.wk.eqSymm.eqTrans r))

/-- `thm:order-am1` at arbitrary terms. -/
theorem zsigmondy_at : Γ ⊢[PRAAx] dvd m (phi (monus (pw A m) one)) :=
  dvd_congr_left (ord_eq hA hm) (order_dvd_totient (gcd_A_N hA hm) (N_ge_one hA hm))

end Main

/-- `thm:order-am1`: `a ≥ 2 → m ≥ 1 → m ∣ φ(aᵐ − 1)`; variables `0 = a − 2`, `1 = m − 1`. -/
abbrev zsigmondyFormula : Fm PTm 2 :=
  dvd (succ (var 1)) (phi (monus (pw (succ (succ (var 0))) (succ (var 1))) one))

theorem zsigmondy : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 zsigmondyFormula :=
  closeUniv 2 (zsigmondy_at (le_of_eq_add (d := var 0) (by ipra_ring))
    (Common.succ_pos _))

end LeanProofs.IPRA.AnalyticNumberTheory.OrderPower
