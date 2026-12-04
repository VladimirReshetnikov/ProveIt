import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.SelbergComparison
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.FourthRootSum

/-!
# The fourth-root envelope of the comparison error (`pnt_ipra_constructive_2026-11-14`, towards `sb:symmetry`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:symmetry`:
"For each `d ≤ x`, apply (sb:comparison-error) at `y = x/d` … The preceding integral bound gives
`log z + 1 ≤ 4z^{1/4}` for `z ≥ 1`." This module bounds the two error budgets of
`SelbergComparison.comparison_upper/lower` at a point `y` by the fourth-root envelope, with `r = ⌊√⌊√y⌋⌋`,
`R = r + 1`, `F = L!`:

* `harm_one`: `H_X ≤ λ_K(X) + 1`, i.e. `S(X) + S(K) ≤ S(KX) + F` (so also `c ≤ 1`);
* `lam_succ`: `λ_K(r + 1) ≤ r` (`log(1 + r) ≤ r`);
* `lam_fourth`: `λ_K(y) ≤ 4r + 3` (`log y ≤ 4 log R`, by subadditivity twice, `y < R⁴`);
* `env_upper`: `19mFu + 22mFC + Fu + (u + 2C)S(y) + 2F S(y) ≤ 142 F² R³`;
* `env_lower`: `Fu + 2u S(y) + 19mFu + 16mFC + 2F S(y) ≤ 146 F² R³`.

With `FourthRootSum.fourth_root_sum` (`Σ_d R_d³ ≤ 15x`) the summed comparison error over `d ≤ x` is at most
`146 · 15 F² x`. The final certificates were found by exact polynomial residuals.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ComparisonEnvelope

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum (U S_le_scaled)
open LeanProofs.IPRA.AnalyticNumberTheory.TauLogAbel (CT)
open LeanProofs.IPRA.AnalyticNumberTheory.SelbergComparison (c16 c19 c22)
open LeanProofs.IPRA.AnalyticNumberTheory.FourthRootSum (qr Q4 Q4_pos)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias le_mul2 := Common.mul_le_mul

/-- `H_X ≤ λ_K(X) + 1`: `S(X) + S(K) ≤ S(KX) + F` for `K, X ≥ 1`, `KX ≤ L`. -/
theorem harm_one {K X L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hX : Γ ⊢[PRAAx] le one X)
    (hL : Γ ⊢[PRAAx] le (K * X) L) :
    Γ ⊢[PRAAx] le (S X (fact L) + S K (fact L)) (S (K * X) (fact L) + fact L) :=
  (LogRefinement.harmonic_product_bounds hK hX hL).andE₂

/-- Cancel the common harmonic term in the unit-endpoint inequality. -/
theorem harm_one_gap {K X L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hX : Γ ⊢[PRAAx] le one X)
    (hL : Γ ⊢[PRAAx] le (K * X) L) : Γ ⊢[PRAAx] le (S X (fact L)) (U X K (fact L) + fact L) := by
  have anchor := eq_add_of_le (S_le_scaled K (fact L) hX)
  have endpoint := (congrAdd anchor (.eqRefl (fact L))).eqTrans
    ((add_assoc _ _ _).eqTrans (add_comm _ _))
  exact le_of_add_le_add_right (le_congr (.eqRefl _) endpoint (harm_one hK hX hL))

/-- The correction in the same endpoint inequality is at most one unit. -/
theorem harmonic_correction_le {K X L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hX : Γ ⊢[PRAAx] le one X)
    (hL : Γ ⊢[PRAAx] le (K * X) L) : Γ ⊢[PRAAx] le (CT K X (fact L)) (fact L) :=
  Order.monus_le_of_le_add (harm_one hK hX hL)

/-- `λ_K(r + 1) ≤ r`: `S(K(r+1)) ≤ S(K) + rF`. -/
theorem lam_succ {K : PTm n} (r F : PTm n) (hK : Γ ⊢[PRAAx] K ≐ succ (pred K)) :
    Γ ⊢[PRAAx] le (S (K * succ r) F) (S K F + r * F) := by
  have index := (succ_add (Γ := Γ) zero r).eqTrans (congrSucc (zero_add r))
  have step := congrAp2 (sumF hB) (congrMul (.eqRefl K) index) (.eqRefl F)
  have anchor := congrAp2 (sumF hB) (Common.mul_one_right (Γ := Γ) K) (.eqRefl F)
  exact le_congr ((one_mul _).eqTrans step) (congrAdd ((one_mul _).eqTrans anchor) (.eqRefl _))
    (LogElementary.log_upper_scaled one r F hK)

private theorem sqrt_succ_bound (y : PTm n) :
    Γ ⊢[PRAAx] le (succ y) (succ (isqrt y) * succ (isqrt y)) := by
  have step := (add_succ (Γ := Γ) (isqrt y) zero).eqTrans (congrSucc (add_zero _))
  exact le_congr (.eqRefl _) (congrMul step step) (lt_isqrt_succ_sq y)

/-- `y ≤ (qr(y) + 1)⁴`. -/
theorem y_le_Q4 (y : PTm n) : Γ ⊢[PRAAx] le y (Q4 (qr y)) :=
  le_trans (le_succ_self _) (le_trans (sqrt_succ_bound y) (sq_le_sq (sqrt_succ_bound (isqrt y))))

/-- `λ_K(y) ≤ 4r + 3` for `r = qr(y)`: `S(Ky) ≤ S(K) + 4rF + 3F`, for `K ≥ 1`, `K (r+1)⁴ ≤ L`. -/
theorem lam_fourth {y K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * Q4 (qr y)) L) :
    Γ ⊢[PRAAx] le (S (K * y) (fact L)) (S K (fact L) + two * (two * (qr y * fact L)) + succ two * fact L) := by
  have hKp := pos_of_lt_zero hK
  have hR : Γ ⊢[PRAAx] succ (qr y) ≐ succ (pred (succ (qr y))) := Common.succ_pos _
  have hRR : Γ ⊢[PRAAx] succ (qr y) * succ (qr y) ≐ succ (pred (succ (qr y) * succ (qr y))) :=
    FloorTelescope.sq_pos (qr y)
  have mono := S_mono (fact L) (le_scale K (y_le_Q4 (Γ := Γ) y))
  have s2 := subadd (M := K) hKp hRR hRR hL
  have squareLe := le_congr (one_mul _) (.eqRefl _)
    (mul_le_mul_right (succ (qr y) * succ (qr y)) (Common.one_le_of_pos hRR))
  have hL2 := le_trans (le_scale K squareLe) hL
  have s1 := subadd (M := K) hKp hR hR hL2
  have ls := lam_succ (Γ := Γ) (qr y) (fact L) hKp
  have qK := le_congr (congrAp2 quoF (.eqRefl _) hKp).eqSymm (.eqRefl _) (quo_le_self (pred K) (fact L))
  ipra_le sl mono + sl s2 + 2 * sl s1 + 4 * sl ls + 3 * sl qK

/-- The bounds shared by the two envelopes: `m ≤ R²`, `u ≤ 4FR`, `S(y) ≤ 5FR`, `C ≤ FR` (`m = ⌊√y⌋`). -/
theorem env_bounds {y K L X : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hy : Γ ⊢[PRAAx] le one y)
    (hX : Γ ⊢[PRAAx] le one X) (hLX : Γ ⊢[PRAAx] le (K * X) L) (hL4 : Γ ⊢[PRAAx] le (K * Q4 (qr y)) L) :
    (Γ ⊢[PRAAx] le (isqrt y) (succ (qr y) * succ (qr y))) ∧
    (Γ ⊢[PRAAx] le (U y K (fact L)) (two * two * (fact L * succ (qr y)))) ∧
    (Γ ⊢[PRAAx] le (S y (fact L)) (succ (two * two) * (fact L * succ (qr y)))) ∧
    (Γ ⊢[PRAAx] le (CT K X (fact L)) (fact L * succ (qr y))) := by
  have hKy : Γ ⊢[PRAAx] le (K * y) L := le_trans (le_scale K (y_le_Q4 (Γ := Γ) y)) hL4
  have hu0 := lam_fourth (y := y) hK hL4
  have anchor := eq_add_of_le (S_le_scaled K (fact L) hy)
  have hu := le_of_add_le_add_right
    (le_congr (anchor.eqTrans (add_comm _ _)) ((add_assoc _ _ _).eqTrans (add_comm _ _)) hu0)
  have hS0 := harm_one_gap hK hy hKy
  have hC := harmonic_correction_le hK hX hLX
  have hm := le_trans (le_succ_self _) (sqrt_succ_bound (Γ := Γ) (isqrt y))
  have bu : Γ ⊢[PRAAx] le (U y K (fact L)) (two * two * (fact L * succ (qr y))) := by
    ipra_le sl hu + 𝔞 (fact L)
  have bS : Γ ⊢[PRAAx] le (S y (fact L)) (succ (two * two) * (fact L * succ (qr y))) := by
    ipra_le sl hS0 + sl bu + 𝔞 (fact L) * 𝔞 (qr y)
  have bC : Γ ⊢[PRAAx] le (CT K X (fact L)) (fact L * succ (qr y)) := by
    ipra_le sl hC + 𝔞 (fact L) * 𝔞 (qr y)
  exact ⟨hm, bu, bS, bC⟩

/-- The upper comparison budget at `y` is at most `142 F² R³`. -/
theorem env_upper {y K L X : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hy : Γ ⊢[PRAAx] le one y)
    (hX : Γ ⊢[PRAAx] le one X) (hLX : Γ ⊢[PRAAx] le (K * X) L) (hL4 : Γ ⊢[PRAAx] le (K * Q4 (qr y)) L) :
    Γ ⊢[PRAAx] le (c19 (isqrt y * (fact L * U y K (fact L))) + c22 (isqrt y * (fact L * CT K X (fact L))) +
        fact L * U y K (fact L) + (U y K (fact L) + two * CT K X (fact L)) * S y (fact L) +
        two * (fact L * S y (fact L)))
      (num 142 * (fact L * fact L * (succ (qr y) * succ (qr y) * succ (qr y)))) := by
  obtain ⟨hm, bu, bS, bC⟩ := env_bounds hK hy hX hLX hL4
  have p1 := le_mul2 hm (le_scale (fact L) bu)
  have p2 := le_mul2 hm (le_scale (fact L) bC)
  have p3 := le_scale (fact L) bu
  have b6 := Common.add_le_add bu (le_scale two bC)
  have p4 := le_mul2 b6 bS
  have p5 := le_scale (fact L) bS
  ipra_le 19 * sl p1 + 22 * sl p2 + sl p3 + sl p4 + 2 * sl p5 +
    𝔞 (fact L) * 𝔞 (fact L) * (𝔞 (qr y) + 1) * (44 * 𝔞 (qr y) * 𝔞 (qr y) + 58 * 𝔞 (qr y))

/-- The lower comparison budget at `y` is at most `146 F² R³`. -/
theorem env_lower {y K L X : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hy : Γ ⊢[PRAAx] le one y)
    (hX : Γ ⊢[PRAAx] le one X) (hLX : Γ ⊢[PRAAx] le (K * X) L) (hL4 : Γ ⊢[PRAAx] le (K * Q4 (qr y)) L) :
    Γ ⊢[PRAAx] le (fact L * U y K (fact L) + two * (U y K (fact L) * S y (fact L)) +
        c19 (isqrt y * (fact L * U y K (fact L))) + c16 (isqrt y * (fact L * CT K X (fact L))) +
        two * (fact L * S y (fact L)))
      (num 146 * (fact L * fact L * (succ (qr y) * succ (qr y) * succ (qr y)))) := by
  obtain ⟨hm, bu, bS, bC⟩ := env_bounds hK hy hX hLX hL4
  have p1 := le_mul2 hm (le_scale (fact L) bu)
  have p2 := le_mul2 hm (le_scale (fact L) bC)
  have p3 := le_scale (fact L) bu
  have p4 := le_mul2 bu bS
  have p5 := le_scale (fact L) bS
  ipra_le sl p3 + 2 * sl p4 + 19 * sl p1 + 16 * sl p2 + 2 * sl p5 +
    𝔞 (fact L) * 𝔞 (fact L) * (𝔞 (qr y) + 1) * (54 * 𝔞 (qr y) * 𝔞 (qr y) + 68 * 𝔞 (qr y))

end LeanProofs.IPRA.AnalyticNumberTheory.ComparisonEnvelope

export_ipra AnalyticNumberTheory.ComparisonEnvelope (le_mul2)
