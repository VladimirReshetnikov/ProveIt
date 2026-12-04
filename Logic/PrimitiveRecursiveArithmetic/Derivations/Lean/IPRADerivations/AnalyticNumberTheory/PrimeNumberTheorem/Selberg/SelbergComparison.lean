import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.TauLogAbel

/-!
# The comparison-function error (`pnt_ipra_constructive_2026-11-14`, `sb:comparison-error`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, Lemma `sb:divisor-approx`,
inequality `sb:comparison-error`: the comparison function `f(n) = τ(n) log n − 2cτ(n) + 4c²`
(`sb:comparison-function`) satisfies `|Σ_{n≤y} (f(n) − (log n)²)| ≤ 80√y(log y + 1)`.

With the packet's rational logarithm `λ_K`, `F = L!`, `u = F λ_K(N)`, `C = F c` (`c = H_X − λ_K(X)`),
`D = D(N)`, the Abel sum `A = A(N)` (`F T(N) = D u − A`, `TauLogAbel`) and `Q = Q(N) = F² P_2(N)`
(`HarmonicLogSquareSum`), the comparison sum in `F²`-units is

  `F² Σ_{n≤N} f(n) = F D u − F A − 2C F D + 4C² N`.

* `divisor_at`: `sb:divisor-bound` at `y = N` with `m = ⌊√N⌋` (all side conditions discharged);
* `comparison_upper`: `F² Σ f − Q ≤ 19 m F u + 22 m F C + F u + (u + 2C) S(N) + 2F S(N)`;
* `comparison_lower`: `Q − F² Σ f ≤ F u + 2u S(N) + 19 m F u + 16 m F C + 2F S(N)`;

i.e. `|Σ_{n≤N}(f(n) − λ(n)²)| ≤ 19⌊√N⌋λ + 22⌊√N⌋c + λ + (λ + 2)H_N + 2H_N + …`, inside the packet's
`80√y(log y + 1)` (`c ≤ 1`, `H_N ≤ λ + 1 + ⋯`). The certificates (the divisor bounds multiplied by `u ≥ 0`
and by `2C ≥ 0`, `TauLogAbel.tau_abel`, `HarmonicLogSquareSum.log_square_sum`) were found by exact
polynomial residuals, which vanish identically.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SelbergComparison

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U Qs log_square_sum S_le_scaled)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorBound (divisor_bounds_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.TauLogAbel (As CT Tm tau_abel c_nonneg)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `16T`, `19T`, `22T` as terms. -/
abbrev c16 (T : PTm n) : PTm n := two * (two * (two * (two * T)))
abbrev c19 (T : PTm n) : PTm n := c16 T + two * T + T
abbrev c22 (T : PTm n) : PTm n := c16 T + two * (two * T) + two * T

/-- `sb:divisor-bound` at `y = k + 1`, `m = ⌊√(k+1)⌋`, for `k + 1 ≤ min(X, K)`, `K ≥ 1`, `KX ≤ L`. -/
alias divisor_at := divisor_bounds_succ

/-- `F² Σ_{n≤N} f(n) − Q(N) ≤ 19mFu + 22mFC + Fu + (u + 2C)S(N) + 2F S(N)` at `N = k + 1 ≤ min(X, K)`. -/
theorem comparison_upper {k K L X : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * X) L)
    (hyX : Γ ⊢[PRAAx] le (succ k) X) (hyK : Γ ⊢[PRAAx] le (succ k) K) :
    Γ ⊢[PRAAx] le (fact L * (S (succ k) (succ k) * U (succ k) K (fact L)) +
          two * (two * (CT K X (fact L) * (CT K X (fact L) * succ k))))
      (Qs (succ k) K (fact L) + fact L * As (succ k) K (fact L) +
        two * (CT K X (fact L) * (fact L * S (succ k) (succ k))) +
        (c19 (isqrt (succ k) * (fact L * U (succ k) K (fact L))) +
          c22 (isqrt (succ k) * (fact L * CT K X (fact L))) + fact L * U (succ k) K (fact L) +
          (U (succ k) K (fact L) + two * CT K X (fact L)) * S (succ k) (fact L) +
          two * (fact L * S (succ k) (fact L)))) := by
  have dv := divisor_at hK hL hyX hyK
  have ta := tau_abel hK hL hyX hyK
  have J := log_square_sum (k := k) hK (le_trans (le_scale K hyX) hL)
  have hX := le_trans (Common.one_le_succ k) hyX
  have Eu := natEq (eq_add_of_le (S_le_scaled (Γ := Γ) K (fact L) (Common.one_le_succ k)))
  have EC := natEq (eq_add_of_le (c_nonneg hK hX hL))
  have s1 := le_scale (U (succ k) K (fact L)) (Prf.andE₁ dv)
  have s2 := le_scale (two * CT K X (fact L)) (Prf.andE₂ dv)
  ipra_le sl s1 + sl s2 + sl (Prf.andE₂ ta) + sl (Prf.andE₂ J) with
    (𝔞 k + 1) * (𝔞 (U (succ k) K (fact L)) - 2 * 𝔞 (CT K X (fact L)) - 𝔞 (fact L)) * (Eu + 2 * EC)

/-- `Q(N) − F² Σ_{n≤N} f(n) ≤ Fu + 2u S(N) + 19mFu + 16mFC + 2F S(N)` at `N = k + 1 ≤ min(X, K)`. -/
theorem comparison_lower {k K L X : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * X) L)
    (hyX : Γ ⊢[PRAAx] le (succ k) X) (hyK : Γ ⊢[PRAAx] le (succ k) K) :
    Γ ⊢[PRAAx] le (Qs (succ k) K (fact L) + fact L * As (succ k) K (fact L) +
          two * (CT K X (fact L) * (fact L * S (succ k) (succ k))))
      (fact L * (S (succ k) (succ k) * U (succ k) K (fact L)) +
        two * (two * (CT K X (fact L) * (CT K X (fact L) * succ k))) +
        (fact L * U (succ k) K (fact L) + two * (U (succ k) K (fact L) * S (succ k) (fact L)) +
          c19 (isqrt (succ k) * (fact L * U (succ k) K (fact L))) +
          c16 (isqrt (succ k) * (fact L * CT K X (fact L))) +
          two * (fact L * S (succ k) (fact L)))) := by
  have dv := divisor_at hK hL hyX hyK
  have ta := tau_abel hK hL hyX hyK
  have J := log_square_sum (k := k) hK (le_trans (le_scale K hyX) hL)
  have hX := le_trans (Common.one_le_succ k) hyX
  have Eu := natEq (eq_add_of_le (S_le_scaled (Γ := Γ) K (fact L) (Common.one_le_succ k)))
  have EC := natEq (eq_add_of_le (c_nonneg hK hX hL))
  have s1 := le_scale (two * CT K X (fact L)) (Prf.andE₁ dv)
  have s2 := le_scale (U (succ k) K (fact L)) (Prf.andE₂ dv)
  ipra_le sl (Prf.andE₁ J) + sl (Prf.andE₁ ta) + sl s1 + sl s2 with
    -((𝔞 k + 1) * (𝔞 (U (succ k) K (fact L)) - 2 * 𝔞 (CT K X (fact L)) - 𝔞 (fact L))) * (Eu + 2 * EC)

end LeanProofs.IPRA.AnalyticNumberTheory.SelbergComparison
