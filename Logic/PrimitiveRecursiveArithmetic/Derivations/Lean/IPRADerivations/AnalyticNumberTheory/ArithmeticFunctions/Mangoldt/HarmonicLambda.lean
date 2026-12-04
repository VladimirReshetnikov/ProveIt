import IPRADerivations.AnalyticNumberTheory.Primes.Counting.ChebyshevBounds
import IPRADerivations.Core.OrderCertificates

/-!
# The harmonic Mangoldt sum, integer form

Packet: `analytic-number-theory/von_mangoldt_totient_ipra_2026-11-15`, Theorem `thm:harmonic-lambda`:
`log N − 2 log 2 ≤ ∑_{n≤N} Λ(n)/n ≤ log N + 4 log 2`. With the common denominator `N!`, write
`S_w(N) = ∑_{d≤N} Λ_w(d) · (N!/d) = N! · ∑_{d≤N} Λ_w(d)/d`. For every weight `w`:

* `harmonic_sandwich`: `N! · L_w(N!) ≤ N · S_w(N) ≤ N! · (L_w(N!) + Ψ_w(N))`, i.e.
  `L_w(N!)/N ≤ ∑ Λ_w(d)/d ≤ (L_w(N!) + Ψ_w(N))/N`, from `d⌊N/d⌋ ≤ N < d(⌊N/d⌋ + 1)` and the exact
  factorial identity `L_w(N!) = ∑ Λ_w(d)⌊N/d⌋` (`factorial_lambda`);
* `fact_le_pow`, `pow_le_three_fact`: `N! ≤ N^N ≤ 3^N N!`, i.e. `N log N − N log 3 ≤ log N! ≤ N log N`
  (from `binomial_three`, stronger than the packet's `2 log 2`).

With `w = log` and `ψ(N) ≤ 4N log 2` (`ChebyshevBounds.lcmu_upper` with `thm:psi-lcm`) these give the
displayed bounds; the passage to real logarithms is not formalized.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (lamB Lam Lw)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## `N! ≤ N^N ≤ 3^N N!` -/

theorem fact_le_pow (N : PTm n) : Γ ⊢[PRAAx] le (fact N) (pw N N) := by
  have h := BinomialThree.fact_le_falling (Γ := Γ) zero N
  exact le_congr (congrAp2 factF (zero_add _) (.eqRefl _))
    ((congrMul (fact_zero zero) (congrAp2 powF (.eqRefl _) (zero_add _))).eqTrans (one_mul _)) h

theorem pow_le_three_fact (N : PTm n) : Γ ⊢[PRAAx] le (pw N N) (pw (succ two) N * fact N) := by
  have hall : Γ ⊢[PRAAx] Fm.all (le (pw (var 0) (var 0)) (pw (succ two) (var 0) * fact (var 0))) := by
    ipra_qfind (trivial) [subst_le, subst_ap2]
    · exact le_congr (pw_zero _).eqSymm ((congrMul (pw_zero _) (fact_zero zero)).eqTrans (one_mul _)).eqSymm (le_refl _)
    · let D : List (Fm PTm (n + 1)) := le (pw (var 0) (var 0)) (pw (succ two) (var 0) * fact (var 0)) :: Γ.map Fm.shift
      have ih : D ⊢[PRAAx] le (pw (var 0) (var 0)) (pw (succ two) (var 0) * fact (var 0)) := Prf.hyp0
      have b3 : D ⊢[PRAAx] le (pw (succ (var 0)) (var 0)) (succ two * pw (var 0) (var 0)) :=
        BinomialThree.binomial_three (var 0)
      have s1 := mul_le_mul_right (succ (var 0)) b3
      have s2 := mul_le_mul_right (succ (var 0)) (le_mul_mono (le_refl (succ two)) ih)
      have eL : D ⊢[PRAAx] pw (succ (var 0)) (succ (var 0)) ≐ pw (succ (var 0)) (var 0) * succ (var 0) := pw_succ _ _
      refine le_congr eL.eqSymm ?_ (le_trans s1 s2)
      ipra_lc -natEq ((congrMul (pw_succ (Γ := D) (succ two) (var 0)) (fact_succ (var 0) zero)))
  have i := Prf.allE N hall
  simp only [subst_le, subst_ap2, PTm.subst_mul, Syn.subst_var, Syn.inst_zero, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ] at i
  exact i

/-! ## Integer floor bounds -/

/-- Clearing the denominator with `B = k * c` bounds `x * c` between successive multiples of `B`. -/
theorem scaled_floor_bounds {k x c B : PTm n} (hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (hB : Γ ⊢[PRAAx] B ≐ k * c) :
    Γ ⊢[PRAAx] le (B * quo x k) (x * c) ⋏ le (x * c) (B * quo x k + B) := by
  have lo := Division.mul_quo_le (x := x) hk
  have hi := le_of_lt (Division.lt_mul_succ_quo (x := x) hk)
  have e := natEq hB
  refine .andI ?_ ?_
  · ipra_le 𝔞 c * sl lo with -𝔞 (quo x k) * e
  · ipra_le 𝔞 c * sl hi with (𝔞 (quo x k) + 1) * e

/-- The floor bounds after clearing the denominator by `N!` and multiplying by a weight. -/
theorem factorial_floor_bounds {k x N : PTm n} (c : PTm n) (hk : Γ ⊢[PRAAx] k ≐ succ (pred k))
    (hkN : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] le (fact N * (c * quo x k)) (x * (c * quo (fact N) k)) ⋏
      le (x * (c * quo (fact N) k)) (fact N * (c * quo x k) + fact N * c) := by
  have hd := Primes.dvd_fact (le_congr hk (.eqRefl _) hkN)
  have hF := eq_of_dvd' hk (dvd_congr_left hk.eqSymm hd)
  have bounds := scaled_floor_bounds (x := x) hk hF
  exact .andI (by ipra_le 𝔞 c * sl bounds.andE₁) (by ipra_le 𝔞 c * sl bounds.andE₂)

/-! ## The sandwich -/

section Sandwich

variable (w : PTm 2)

/-- `Λ_w(d) · (N!/d)`, over `0 = d`, `1 = ⟨N, y⟩`. -/
abbrev AB : PTm 2 := ap2 (sumF (lamB w)) (succ (var 0)) (pairT (var 0) (sndT (var 1))) * quo (fact (fstT (var 1))) (var 0)
/-- `Λ_w(d) · (⌊N/d⌋ + 1)`. -/
abbrev WB : PTm 2 := ap2 (sumF (lamB w)) (succ (var 0)) (pairT (var 0) (sndT (var 1))) * (quo (fstT (var 1)) (var 0) + one)
abbrev U1 : PTm 2 := fact (fstT (var 1)) * FLB w
abbrev V1 : PTm 2 := fstT (var 1) * AB w
abbrev U2 : PTm 2 := fact (fstT (var 1)) * WB w

/-- `S_w(N) = ∑_{d ≤ N} Λ_w(d) · (N!/d)`. -/
abbrev Sw (N y : PTm n) : PTm n := ap2 (sumF (AB w)) (succ N) (pairT N y)

theorem lam_at (d N y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (lamB w)) (succ d) (pairT d (sndT (pairT N y))) ≐ Lam w d y :=
  congrAp2 (sumF (lamB w)) (.eqRefl _) (congrPairT (.eqRefl _) (snd_pair _ _))

theorem fct_at (N y : PTm n) : Γ ⊢[PRAAx] fact (fstT (pairT N y)) ≐ fact N := congrAp2 factF (fst_pair _ _) (.eqRefl _)

theorem AB_at (d N y : PTm n) : Γ ⊢[PRAAx] inst2 (AB w) d (pairT N y) ≐ Lam w d y * quo (fact N) d := by
  simpa [inst2] using congrMul (lam_at (Γ := Γ) w d N y) (congrAp2 quoF (fct_at N y) (.eqRefl d))

theorem WB_at (d N y : PTm n) : Γ ⊢[PRAAx] inst2 (WB w) d (pairT N y) ≐ Lam w d y * (quo N d + one) := by
  simpa [inst2] using congrMul (lam_at (Γ := Γ) w d N y)
    (congrAdd (congrAp2 quoF (fst_pair N y) (.eqRefl d)) (.eqRefl one))

theorem U1_at (d N y : PTm n) : Γ ⊢[PRAAx] inst2 (U1 w) d (pairT N y) ≐ fact N * (Lam w d y * quo N d) := by
  simpa [inst2] using congrMul (fct_at (Γ := Γ) N y) (FL_at w d N y)

theorem V1_at (d N y : PTm n) : Γ ⊢[PRAAx] inst2 (V1 w) d (pairT N y) ≐ N * (Lam w d y * quo (fact N) d) := by
  simpa [inst2] using congrMul (fst_pair (Γ := Γ) N y) (AB_at w d N y)

theorem U2_at (d N y : PTm n) : Γ ⊢[PRAAx] inst2 (U2 w) d (pairT N y) ≐ fact N * (Lam w d y * (quo N d + one)) := by
  simpa [inst2] using congrMul (fct_at (Γ := Γ) N y) (WB_at w d N y)

/-- `Λ_w(0) = 0` makes the `d = 0` terms vanish. -/
theorem lam_d0 {d y : PTm n} (h : Γ ⊢[PRAAx] d ≐ zero) : Γ ⊢[PRAAx] Lam w d y ≐ zero :=
  (congrAp2 (sumF (lamB w)) (congrSucc h) (congrPairT h (.eqRefl _))).eqTrans (lam_zero w y)

private theorem pt_bounds {d N y : PTm n} (hd : Γ ⊢[PRAAx] lt d (succ N)) :
    Γ ⊢[PRAAx] le (fact N * (Lam w d y * quo N d)) (N * (Lam w d y * quo (fact N) d)) ⋏
      le (N * (Lam w d y * quo (fact N) d))
        (fact N * (Lam w d y * quo N d) + fact N * Lam w d y) := by
  refine .orE (zero_or_succ d) ?_ ?_
  · let Δ := (d ≐ zero) :: Γ
    have h := lam_d0 (Γ := Δ) w (y := y) Prf.hyp0
    have bound {a b r : PTm n} : Δ ⊢[PRAAx] le (a * (Lam w d y * b)) r :=
      le_congr (mul_eq_zero_of_right (Mobius.zero_mul_l h _)).eqSymm (.eqRefl _) (zero_le _)
    exact .andI bound bound
  · exact factorial_floor_bounds (Lam w d y) Prf.hyp0 (Order.le_of_lt_succ hd.wk)

/-- `N! Λ(d) ⌊N/d⌋ ≤ N Λ(d) (N!/d)` for `d ≤ N`. -/
theorem pt1 {d N y : PTm n} (hd : Γ ⊢[PRAAx] lt d (succ N)) :
    Γ ⊢[PRAAx] le (fact N * (Lam w d y * quo N d)) (N * (Lam w d y * quo (fact N) d)) :=
  (pt_bounds w hd).andE₁

/-- `N Λ(d) (N!/d) ≤ N! Λ(d) (⌊N/d⌋ + 1)` for `d ≤ N`. -/
theorem pt2 {d N y : PTm n} (hd : Γ ⊢[PRAAx] lt d (succ N)) :
    Γ ⊢[PRAAx] le (N * (Lam w d y * quo (fact N) d)) (fact N * (Lam w d y * (quo N d + one))) := by
  ipra_le sl (pt_bounds w (y := y) hd).andE₂

theorem shift_fact (N : PTm n) : Syn.shift (fact N) = fact (Syn.shift N) := by simp [Syn.shift]

/-- `thm:harmonic-lambda`, integer core: `N! L_w(N!) ≤ N S_w(N) ≤ N! (L_w(N!) + Ψ_w(N))`. -/
theorem harmonic_sandwich (N y : PTm n) :
    Γ ⊢[PRAAx] le (fact N * Lw w (fact N) y) (N * Sw w N y) ⋏
      le (N * Sw w N y) (fact N * (Lw w (fact N) y + Psi w N y)) := by
  let Δ := lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift
  have hd : Δ ⊢[PRAAx] lt (var 0) (succ (Syn.shift N)) := by
    rw [← show Syn.shift (succ N) = succ (Syn.shift N) by simp [Syn.shift]]
    exact Prf.hyp0
  have bounds := pt_bounds w (y := Syn.shift y) hd
  have lower := natEq (FL_at (Γ := Δ) w (var 0) (Syn.shift N) (Syn.shift y))
  have middle := natEq (AB_at (Γ := Δ) w (var 0) (Syn.shift N) (Syn.shift y))
  have lo := sum_scaled_le_weighted_pair (Γ := Γ) (FLB w) (AB w) (AB w) (fact N) N zero
    (pairT N y) (pairT N y) (pairT N y) (succ N) (.allI (.impI (by
      simp only [shift_pairT, shift_fact, show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]]
      ipra_le sl bounds.andE₁ with 𝔞 (Syn.shift N) * middle - 𝔞 (fact (Syn.shift N)) * lower)))
  have hi := sum_scaled_le_weighted_pair (Γ := Γ) (AB w) (FLB w) (LamB w) N (fact N) (fact N)
    (pairT N y) (pairT N y) y (succ N) (.allI (.impI (by
      rw [shift_pairT, shift_fact, inst2_LamB]
      ipra_le sl bounds.andE₂ with 𝔞 (fact (Syn.shift N)) * lower - 𝔞 (Syn.shift N) * middle)))
  have e := natEq (factorial_lambda (Γ := Γ) w N y)
  exact .andI (by ipra_le sl lo with -𝔞 (fact N) * e) (by ipra_le sl hi with 𝔞 (fact N) * e)

end Sandwich

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda
